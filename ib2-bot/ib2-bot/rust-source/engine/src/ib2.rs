//! IronBrew 2: let the script load its own functions, then read them through its own machine
use crate::job::Job;
use crate::print::source;
use crate::syntax::Parser;
use crate::trace::*;
use crate::tools::{clean, compiles, lines, world, Done, ENTER};
use std::cell::RefCell;
use std::rc::Rc;

/// prints a table as a flat list of tokens
const DUMP: &str = r#"
local __IBprint, __IBtype, __IBfmt, __IBpairs, __IBconcat, __IBerror = print, type, string.format, pairs, table.concat, error
local __IBgsub, __IBbyte = string.gsub, string.byte
local function __IBdump(t)
	local o, n = {}, 0
	local function put(s)
		n += 1
		o[n] = s
		if n >= 4000 then
			__IBprint("\1" .. __IBconcat(o, " ", 1, n))
			n = 0
		end
	end
	local function go(v, d)
		local k = __IBtype(v)
		if k == "number" then
			put("d" .. __IBfmt("%.17g", v))
		elseif k == "string" then
			put("s" .. __IBgsub(v, ".", function(c) return __IBfmt("%02x", __IBbyte(c)) end))
		elseif k == "boolean" then
			put(v and "t" or "f")
		elseif k == "table" and d < 190 then
			put("{")
			for x, y in __IBpairs(v) do
				go(x, d + 1)
				go(y, d + 1)
			end
			put("}")
		else
			put("n")
		end
	end
	go(t, 0)
	put("!")
	__IBprint("\1" .. __IBconcat(o, " ", 1, n))
	__IBprint("\2")
	__IBerror("loaded", 0)
end
"#;

const OTHER: &str = "this does not look like a file made by the IronBrew 2 obfuscator, or it is a version that is built differently from the known ones";

fn token<'a>(t: &[u8]) -> Result<Val<'a>, String> {
    let bad = || "damaged function table".to_string();
    let s = std::str::from_utf8(t).map_err(|_| bad())?;
    Ok(match s.as_bytes().first() {
        Some(b'd') => match &s[1..] {
            "nan" | "-nan" | "-nan(ind)" | "nan(ind)" => Val::Num(f64::NAN),
            x => Val::Num(x.parse().map_err(|_| bad())?),
        },
        Some(b's') => {
            let h = &s.as_bytes()[1..];
            let d = |c: u8| (c as char).to_digit(16).unwrap_or(0) as u8;
            Val::Str(h.chunks(2).map(|c| d(c[0]) << 4 | d(*c.get(1).unwrap_or(&b'0'))).collect::<Vec<u8>>().into())
        }
        Some(b't') => Val::Bool(true),
        Some(b'f') => Val::Bool(false),
        Some(b'n') => Val::Nil,
        _ => return Err(bad()),
    })
}

/// the printed table
fn tables<'a>(out: &[u8]) -> Result<Option<T<'a>>, String> {
    let mut stack: Vec<(Tab<'a>, Option<Val<'a>>)> = vec![];
    for l in lines(out) {
        let l = match l.strip_prefix(b"\x01") {
            Some(l) => l,
            None => continue,
        };
        for t in l.split(|c| *c == b' ') {
            let v = match t {
                b"{" => {
                    stack.push((Tab::default(), None));
                    continue;
                }
                b"}" => {
                    let (t, _) = stack.pop().ok_or("damaged function table")?;
                    let t = Rc::new(RefCell::new(t));
                    if stack.is_empty() {
                        return Ok(Some(t));
                    }
                    Val::Tab(t)
                }
                b"!" | b"" => continue,
                t => token(t)?,
            };
            if let Some((t, k)) = stack.last_mut() {
                match k.take() {
                    None => *k = Some(v),
                    Some(k) => t.put(&k, v)?,
                }
            }
        }
    }
    Ok(None)
}

pub fn deobfuscate(data: Vec<u8>, seconds: f64) -> Result<Done, String> {
    let data = clean(data);
    let job = Job::new(seconds)?;
    let head = &data[..data.len().min(3000)];
    let has = |w: &[u8]| head.windows(w.len()).any(|x| x == w);
    if has(b"using MoonVeil") {
        return Err("this is a MoonVeil file, and this bot only does IronBrew 2".into());
    }
    let wrong = |job: &Job| -> Result<String, String> {
        Ok(match compiles(job, &data)? {
            Some(_) => "the file is not valid Luau, so it could not be read (was it cut off or pasted with changes?)".into(),
            None if has(b"25ms") => "this looks like a 25ms file, and this bot only does IronBrew 2".into(),
            None => OTHER.into(),
        })
    };
    let (root, locals) = match Parser::counted(&data) {
        Ok(x) => x,
        Err(_) => return Err(wrong(&job)?),
    };
    let mut found = None;
    for s in starts(&root) {
        if let Ok(m) = Machine::new(&data, &root, locals, &s) {
            found = Some((m, s));
        }
    }
    let (mut machine, start) = match found {
        Some(x) => x,
        None => return Err(wrong(&job)?),
    };
    // run the loader only: the script itself never starts
    let mut code = data[..start.call.sp.0].to_vec();
    code.extend(b"__IBdump(");
    code.extend(&data[start.load.sp.0..start.load.sp.1]);
    code.extend(b")");
    code.extend(&data[start.call.sp.1..]);
    let mut table = None;
    let mut last = String::new();
    for full in [false, true] {
        let mut s = vec![];
        if full {
            s.extend(world().as_bytes());
            s.extend(ENTER.as_bytes());
        }
        s.extend(DUMP.as_bytes());
        s.extend(b"local bit = bit32\nlocal function __IBrun(...)\n");
        s.extend(&code);
        s.extend(b"\nend\nlocal ok, e = pcall(__IBrun) __IBprint(\"\\3\" .. tostring(e))\n");
        let out = job.run("luau", &s, 120, &[])?;
        if let Some(t) = tables(&out)? {
            table = Some(t);
            break;
        }
        last = lines(&out).filter_map(|l| l.strip_prefix(b"\x03")).last().map(|l| crate::expr::latin(l)).unwrap_or_default();
    }
    let table = table.ok_or_else(|| format!("the hidden script could not be loaded{}", if last.is_empty() { String::new() } else { format!(" ({})", last.chars().take(200).collect::<String>()) }))?;
    let mut ps = machine.lift(table).map_err(|e| format!("this IronBrew 2 version is built differently from the known ones ({})", e))?;
    crate::fold::strings(&mut ps);
    let ps = crate::flow::closure_of(&ps, 1);
    let (mut text, errors) = source(&ps, true, true).map_err(|e| format!("the script was unlocked but could not be written back as code ({})", e))?;
    if let Some(e) = compiles(&job, text.as_bytes())? {
        return Err(format!("the script was unlocked but the rebuilt code has an error ({})", e));
    }
    if text.trim().is_empty() {
        text = "\n".into();
    }
    Ok(Done { source: text, functions: ps.len(), errors })
}
