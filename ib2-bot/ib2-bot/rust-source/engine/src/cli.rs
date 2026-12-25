//! command line:  ironbrew2 INPUT OUTPUT_BASE [SECONDS]
//! writes OUTPUT_BASE_deobf.txt and prints one line of JSON
use crate::ib2::deobfuscate;
use crate::STACK;

fn text(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                o.push('\\');
                o.push(c)
            }
            c if (c as u32) < 32 || c as u32 == 127 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn work(a: &[String]) -> Result<String, String> {
    let t = std::time::Instant::now();
    let disk = |e: std::io::Error| format!("a file could not be read or written ({})", e);
    let d = std::fs::read(&a[1]).map_err(disk)?;
    let r = deobfuscate(d, a.get(3).and_then(|x| x.parse().ok()).unwrap_or(150.0))?;
    std::fs::write(format!("{}_deobf.txt", a[2]), &r.source).map_err(disk)?;
    Ok(format!("{{\"ok\": true, \"functions\": {}, \"errors\": {}, \"seconds\": {:.1}}}", r.functions, r.errors, t.elapsed().as_secs_f64()))
}

pub fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 {
        eprintln!("ironbrew2 INPUT OUTPUT_BASE [SECONDS]");
        std::process::exit(2);
    }
    std::panic::set_hook(Box::new(|i| {
        eprintln!("{}", i);
        println!("{{\"ok\": false, \"error\": \"internal error\"}}");
        std::process::exit(0);
    }));
    let t = std::thread::Builder::new().stack_size(STACK).spawn(move || match work(&a) {
        Ok(s) => println!("{}", s),
        Err(e) => println!("{{\"ok\": false, \"error\": {}}}", text(&e)),
    });
    match t {
        Ok(t) => {
            let _ = t.join();
        }
        Err(e) => println!("{{\"ok\": false, \"error\": {}}}", text(&format!("not enough memory ({})", e))),
    }
}
