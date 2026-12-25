//! runs the Luau programs with limits on time, memory and output
use std::io::Read;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::{Duration, Instant};

const MEMORY: u64 = 2048 << 20;
const MAXOUT: u64 = 400 << 20;

pub struct Job {
    dir: PathBuf,
    end: Instant,
    n: AtomicU32,
}

#[cfg(windows)]
mod guard {
    use std::ffi::c_void;
    use std::os::windows::io::AsRawHandle;
    use std::os::windows::process::CommandExt;
    use std::process::{Child, Command};

    #[repr(C)]
    struct Basic {
        times: [i64; 2],
        flags: u32,
        sets: [usize; 2],
        count: u32,
        affinity: usize,
        class: [u32; 2],
    }
    #[repr(C)]
    struct Limits {
        basic: Basic,
        io: [u64; 6],
        process: usize,
        job: usize,
        peak: [usize; 2],
    }
    #[link(name = "kernel32")]
    extern "system" {
        fn CreateJobObjectW(a: *const c_void, n: *const u16) -> *mut c_void;
        fn SetInformationJobObject(j: *mut c_void, class: i32, info: *const c_void, len: u32) -> i32;
        fn AssignProcessToJobObject(j: *mut c_void, p: *mut c_void) -> i32;
        fn CloseHandle(h: *mut c_void) -> i32;
    }

    pub struct Guard(*mut c_void);

    pub fn before(c: &mut Command) {
        // no window, lower priority
        c.creation_flags(0x0800_0000 | 0x0000_4000);
        c.env_clear();
        if let Some(r) = std::env::var_os("SystemRoot") {
            c.env("SystemRoot", r);
        }
    }

    pub fn after(p: &Child) -> Guard {
        unsafe {
            let j = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            let mut l: Limits = std::mem::zeroed();
            l.basic.flags = 0x100 | 0x2000;
            l.process = super::MEMORY as usize;
            SetInformationJobObject(j, 9, &l as *const Limits as *const c_void, std::mem::size_of::<Limits>() as u32);
            AssignProcessToJobObject(j, p.as_raw_handle() as *mut c_void);
            Guard(j)
        }
    }

    impl Drop for Guard {
        fn drop(&mut self) {
            unsafe {
                CloseHandle(self.0);
            }
        }
    }
}

#[cfg(unix)]
mod guard {
    use std::os::unix::process::CommandExt;
    use std::process::{Child, Command};

    extern "C" {
        fn setrlimit(what: i32, l: *const [u64; 2]) -> i32;
    }

    pub struct Guard;

    pub fn before(c: &mut Command) {
        c.env_clear();
        unsafe {
            c.pre_exec(|| {
                setrlimit(9, &[super::MEMORY, super::MEMORY]);
                Ok(())
            });
        }
    }

    pub fn after(_: &Child) -> Guard {
        Guard
    }
}

pub fn tool(name: &str) -> Result<PathBuf, String> {
    let name = format!("{}{}", name, std::env::consts::EXE_SUFFIX);
    let here = std::env::current_exe().ok().and_then(|p| p.parent().map(|p| p.to_path_buf())).unwrap_or_default();
    let p = here.join(&name);
    if p.exists() {
        Ok(p)
    } else {
        Err(format!("missing program: bin/{}", name))
    }
}

impl Job {
    pub fn new(seconds: f64) -> Result<Job, String> {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        for i in 0..50 {
            let dir = std::env::temp_dir().join(format!("mv_{}_{:x}_{}", std::process::id(), t, i));
            if std::fs::create_dir(&dir).is_ok() {
                return Ok(Job { dir, end: Instant::now() + Duration::from_secs_f64(seconds.clamp(1.0, 86400.0)), n: AtomicU32::new(0) });
            }
        }
        Err("the temporary folder cannot be written".into())
    }

    /// run a program on a text, give back everything it printed
    pub fn run(&self, exe: &str, text: &[u8], limit: u64, args: &[&str]) -> Result<Vec<u8>, String> {
        let n = self.n.fetch_add(1, Ordering::Relaxed);
        let (file, out) = (self.dir.join(format!("s{}.lua", n)), self.dir.join(format!("o{}.txt", n)));
        let disk = |e: std::io::Error| format!("the temporary folder cannot be used ({})", e);
        std::fs::write(&file, text).map_err(disk)?;
        let f = std::fs::File::create(&out).map_err(disk)?;
        let mut c = Command::new(tool(exe)?);
        c.args(args).arg(&file).stdout(f.try_clone().map_err(disk)?).stderr(f).stdin(Stdio::null()).current_dir(&self.dir);
        guard::before(&mut c);
        let mut p: Child = c.spawn().map_err(|e| format!("bin/{} could not be started ({})", exe, e))?;
        let _g = guard::after(&p);
        let end = (Instant::now() + Duration::from_secs(limit)).min(self.end.max(Instant::now() + Duration::from_secs(1)));
        let mut wait = 1;
        let bad = loop {
            match p.try_wait() {
                Ok(Some(_)) => break None,
                Ok(None) => {}
                Err(e) => break Some(e.to_string()),
            }
            if Instant::now() > end {
                break Some("timed out".to_string());
            }
            if std::fs::metadata(&out).map_or(false, |m| m.len() > MAXOUT) {
                break Some("the script printed too much data".to_string());
            }
            std::thread::sleep(Duration::from_millis(wait));
            wait = (wait + 1).min(10);
        };
        if let Some(e) = bad {
            let _ = p.kill();
            let _ = p.wait();
            return Err(e);
        }
        let mut b = vec![];
        std::fs::File::open(&out).and_then(|mut f| f.read_to_end(&mut b)).map_err(disk)?;
        Ok(b)
    }
}

impl Drop for Job {
    fn drop(&mut self) {
        for _ in 0..5 {
            if std::fs::remove_dir_all(&self.dir).is_ok() {
                return;
            }
            std::thread::sleep(Duration::from_millis(30));
        }
    }
}
