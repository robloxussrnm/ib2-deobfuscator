//! the parts around the engine: the simulated Roblox, reading the file, checking the result
use crate::expr::latin;
use crate::job::Job;

macro_rules! lua {
    ($f:literal) => {
        include_str!(concat!("../lua/", $f))
    };
}

pub const ENTER: &str = "local g=getfenv() for k,v in H.env do g[k]=v end\n";

pub fn world() -> String {
    [
        "local __RAPI=(function()\n",
        lua!("rbxapi.lua"),
        "\nend)()\nlocal __NFC,__NFD;(function()\n",
        lua!("uni.lua"),
        "\nend)()\nlocal H=(function(...)\n",
        lua!("mock.lua"),
        "\nend)(__RAPI)\n__H=H\nlocal rp=print ",
    ]
    .concat()
}

pub struct Done {
    pub source: String,
    pub functions: usize,
    pub errors: usize,
}

/// byte order mark, UTF-16 and code fences around the file
pub fn clean(data: Vec<u8>) -> Vec<u8> {
    let mut d = data;
    if d.starts_with(b"\xef\xbb\xbf") {
        d.drain(..3);
    }
    if d.len() % 2 == 0 && (d.starts_with(b"\xff\xfe") || d.starts_with(b"\xfe\xff")) {
        let big = d[0] == 0xfe;
        let u: Vec<u16> = d[2..].chunks(2).map(|c| if big { u16::from_be_bytes([c[0], c[1]]) } else { u16::from_le_bytes([c[0], c[1]]) }).collect();
        if let Ok(s) = String::from_utf16(&u) {
            d = s.into_bytes();
        }
    }
    let t = d.trim_ascii();
    if let Some(mut t) = t.strip_prefix(b"```") {
        if let Some(i) = t.iter().position(|c| *c == b'\n').filter(|i| *i < 12) {
            t = &t[i + 1..];
        }
        t = t.strip_suffix(b"```").unwrap_or(t);
        return t.to_vec();
    }
    d
}

/// error message of the compiler, or None when the text is fine
pub fn compiles(job: &Job, text: &[u8]) -> Result<Option<String>, String> {
    let o = latin(&job.run("luau-compile", text, 60, &["--null"])?);
    if !o.contains("Error") {
        return Ok(None);
    }
    let l = o.trim().lines().next().unwrap_or("").trim().to_string();
    Ok(Some(l.split_once("): ").map_or(l.clone(), |x| x.1.to_string()).chars().take(300).collect()))
}

pub fn lines(b: &[u8]) -> impl Iterator<Item = &[u8]> {
    b.split(|c| *c == b'\n').map(|l| l.strip_suffix(b"\r").unwrap_or(l))
}
