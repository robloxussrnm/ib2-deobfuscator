//! statements -> Luau text
use crate::expr::*;
use crate::func::Func;
use crate::ir::*;
use crate::post::Post;
use std::collections::{HashMap, HashSet};

/// Luau text of a byte string
pub fn lstr(b: &[u8]) -> String {
    let mut o = String::from("\"");
    if let Ok(t) = std::str::from_utf8(b) {
        let ok = |c: char| (c as u32) >= 32 && !matches!(c as u32, 127 | 0x2028 | 0x2029) || matches!(c, '\n' | '\t' | '\r');
        if t.chars().any(|c| c as u32 > 126) && t.chars().all(ok) {
            for c in t.chars() {
                match c {
                    '"' | '\\' => {
                        o.push('\\');
                        o.push(c)
                    }
                    '\n' => o += "\\n",
                    '\r' => o += "\\r",
                    '\t' => o += "\\t",
                    c => o.push(c),
                }
            }
            o.push('"');
            return o;
        }
    }
    for (i, c) in b.iter().enumerate() {
        match *c {
            b'"' | b'\\' => {
                o.push('\\');
                o.push(*c as char)
            }
            b'\n' => o += "\\n",
            b'\r' => o += "\\r",
            b'\t' => o += "\\t",
            32..=126 => o.push(*c as char),
            c => {
                if b.get(i + 1).map_or(false, |x| x.is_ascii_digit()) {
                    o += &format!("\\{:03}", c)
                } else {
                    o += &format!("\\{}", c)
                }
            }
        }
    }
    o.push('"');
    o
}

pub fn lnum(n: &Num) -> String {
    match n {
        Num::S("nan") => "(0 / 0)".into(),
        Num::S("inf") => "math.huge".into(),
        Num::S("-inf") => "-math.huge".into(),
        Num::S(s) => s.to_string(),
        Num::I(i) => i.to_string(),
        Num::F(v) => {
            if *v == v.trunc() && v.abs() < 1e15 {
                return format!("{}", *v as i64);
            }
            let a = v.abs();
            if (1e-4..1e16).contains(&a) {
                return format!("{:?}", v);
            }
            let s = format!("{:e}", v);
            let (m, e) = s.split_once('e').unwrap();
            let e: i32 = e.parse().unwrap();
            format!("{}e{}{:02}", m, if e < 0 { '-' } else { '+' }, e.abs())
        }
    }
}

fn prec_of(op: &str) -> i32 {
    match op {
        "or" => 1,
        "and" => 2,
        ".." => 4,
        "+" | "-" => 5,
        "*" | "/" | "//" | "%" => 6,
        "^" => 8,
        _ => 3,
    }
}

fn notnot(e: &E) -> Option<&E> {
    if let X::Un("not ", a) = &e.k {
        if let X::Un("not ", b) = &a.k {
            if isbool(b) {
                return Some(b);
            }
        }
    }
    None
}

fn prec(e: &E) -> i32 {
    if let Some(b) = notnot(e) {
        return prec(b);
    }
    match &e.k {
        X::One(a) => prec(a),
        X::Bin(op, ..) => prec_of(op),
        X::And(..) => 2,
        X::Or(..) => 1,
        X::Un(..) => 7,
        X::Ifx(..) => 0,
        X::Num(n) if lnum(n).starts_with('-') => 7,
        _ => 10,
    }
}

fn multi(e: &E) -> bool {
    matches!(e.k, X::One(_) | X::Call(..) | X::MCall(..) | X::Dots)
}

fn sconst(e: &E) -> Option<String> {
    if let X::Str(s) = &e.k {
        Some(latin(s))
    } else {
        None
    }
}

fn unlatin(s: &str) -> Vec<u8> {
    s.chars().map(|c| c as u8).collect()
}

fn tabs(n: usize) -> String {
    "\t".repeat(n)
}

fn dotted(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && (b[0].is_ascii_alphabetic() || b[0] == b'_') && s.chars().all(|c| c == '.' || c == '_' || c.is_alphanumeric())
}

fn keyword(s: &str) -> bool {
    hard(s) || matches!(s, "continue" | "type" | "export" | "self")
}

pub struct Printer<'a> {
    pub p: &'a mut Prog,
    /// names that can be seen here, innermost block last
    scopes: Vec<HashMap<String, i64>>,
    /// names of fields that are called with a colon somewhere
    methods: HashSet<String>,
    /// parameter names for the function that is written next
    args: Vec<&'static str>,
    fields: i64,
    colon: bool,
}

/// what the functions connected to an event get
fn event_args(n: &str) -> &'static [&'static str] {
    match n {
        "InputBegan" | "InputChanged" | "InputEnded" => &["input", "gameProcessed"],
        "PlayerAdded" | "PlayerRemoving" => &["player"],
        "CharacterAdded" | "CharacterRemoving" | "CharacterAppearanceLoaded" => &["character"],
        "ChildAdded" | "ChildRemoved" => &["child"],
        "DescendantAdded" | "DescendantRemoving" => &["descendant"],
        "Touched" | "TouchEnded" => &["hit"],
        "Heartbeat" | "RenderStepped" | "PreRender" | "PreSimulation" | "PostSimulation" => &["deltaTime"],
        "Stepped" => &["time", "deltaTime"],
        "FocusLost" => &["enterPressed", "input"],
        "OnClientEvent" => &["data"],
        "OnServerEvent" => &["player", "data"],
        "MouseMoved" | "MouseEnter" | "MouseLeave" => &["x", "y"],
        "Chatted" => &["message"],
        "StateChanged" => &["old", "new"],
        "HealthChanged" => &["health"],
        "KeyDown" | "KeyUp" => &["key"],
        "Equipped" => &["mouse"],
        "AncestryChanged" => &["child", "parent"],
        "Triggered" => &["player"],
        _ => &[],
    }
}

fn meta_args(n: &str) -> &'static [&'static str] {
    match n {
        "__index" => &["self", "key"],
        "__newindex" => &["self", "key", "value"],
        "__call" | "__tostring" | "__len" | "__unm" | "__iter" | "__gc" => &["self"],
        "__add" | "__sub" | "__mul" | "__div" | "__mod" | "__pow" | "__concat" | "__eq" | "__lt" | "__le" => &["a", "b"],
        "__namecall" => &["self"],
        _ => &[],
    }
}

/// a short name out of a text, or nothing
fn word(s: &str) -> Option<String> {
    let mut o = String::new();
    let mut up = false;
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            o.push(if up { c.to_ascii_uppercase() } else { c });
            up = false;
        } else {
            up = !o.is_empty();
        }
    }
    let n = o.chars().filter(|c| c.is_ascii_alphabetic()).count();
    (n >= 2 && o.len() <= 28 && o.as_bytes()[0].is_ascii_alphabetic()).then_some(o)
}

fn bare(e: &E) -> &E {
    let mut e = e;
    while let X::One(a) = &e.k {
        e = a;
    }
    e
}

fn small(s: &str) -> String {
    let mut c = s.chars();
    c.next().map(|x| x.to_ascii_lowercase().to_string() + c.as_str()).unwrap_or_default()
}

/// loadstring(game:HttpGet("https://site/library.lua"))  ->  library
fn site(u: &str) -> Option<String> {
    let u = u.split(['?', '#']).next()?;
    let u = u.split_once("://")?.1;
    let mut p: Vec<&str> = u.split('/').skip(1).filter(|x| !x.is_empty()).collect();
    while let Some(x) = p.pop() {
        let x = x.split('.').next().unwrap_or("");
        let dull = matches!(x.to_ascii_lowercase().as_str(), "main" | "master" | "source" | "init" | "raw" | "script" | "loader" | "index" | "refs" | "heads" | "releases" | "download" | "latest" | "src" | "dist");
        if !dull && !x.chars().all(|c| c.is_ascii_hexdigit()) {
            if let Some(w) = word(&x.replace("%20", " ")) {
                return Some(w);
            }
        }
    }
    Some("library".into())
}

impl<'a> Printer<'a> {
    fn open(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn close(&mut self) {
        self.scopes.pop();
    }

    fn seen(&self, n: &str) -> bool {
        self.scopes.iter().any(|s| s.contains_key(n))
    }

    /// a name that nothing else visible here has
    fn fresh(&mut self, h: &str) -> String {
        if h == "i" {
            if let Some(n) = ["i", "j", "k"].into_iter().find(|n| !self.seen(n)) {
                return n.into();
            }
        }
        if !self.seen(h) && !matches!(h, "v" | "arg" | "fn") {
            return h.into();
        }
        let k = format!("#{}", h);
        let mut c = self.scopes.iter().filter_map(|s| s.get(&k)).max().copied().unwrap_or(if matches!(h, "v" | "arg" | "fn") { 0 } else { 1 });
        loop {
            c += 1;
            let n = if h.ends_with(|x: char| x.is_ascii_digit()) { format!("{}_{}", h, c) } else { format!("{}{}", h, c) };
            if !self.seen(&n) {
                self.scopes.last_mut().unwrap().insert(k, c);
                return n;
            }
        }
    }

    fn scope_declare(&mut self, v: V, hint: &str) -> String {
        if self.p.steady {
            let mut h: String = hint.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            if h.is_empty() || h.as_bytes()[0].is_ascii_digit() {
                h.insert(0, 'v');
            }
            h.truncate(32);
            if keyword(&h) && h != "self" {
                h.push('_');
            }
            let n = if h == "_" && !self.scopes[0].contains_key("_") { h } else { self.fresh(&h) };
            self.scopes.last_mut().unwrap().insert(n.clone(), 0);
            self.p.vm(v).name = Some(n.clone());
            return n;
        }
        let mut h: String = hint.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if h.is_empty() || h.as_bytes()[0].is_ascii_digit() {
            h.insert(0, 'v');
        }
        h.truncate(32);
        if keyword(&h) {
            h.push('_');
        }
        let mut n = h.clone();
        if matches!(h.as_str(), "v" | "arg" | "fn") || self.p.taken.contains_key(&n) {
            let k = format!("#{}", h);
            let mut c = *self.p.taken.entry(k.clone()).or_insert(0);
            loop {
                c += 1;
                n = if h.ends_with(|x: char| x.is_ascii_digit()) { format!("{}_{}", h, c) } else { format!("{}{}", h, c) };
                if !self.p.taken.contains_key(&n) {
                    break;
                }
            }
            self.p.taken.insert(k, c);
        }
        self.p.taken.insert(n.clone(), 1);
        self.p.vm(v).name = Some(n.clone());
        n
    }

    fn name(&mut self, v: V) -> String {
        let v = self.p.rep(v);
        if let Some(n) = &self.p.v(v).name {
            return n.clone();
        }
        if let Up::In(h) = self.p.v(v).up {
            let hint = self.p.v(v).hint.clone().unwrap_or("v".into());
            let n = if self.p.steady {
                self.fields += 1;
                format!("{}_{}", hint, self.fields)
            } else {
                self.scope_declare(v, &hint)
            };
            let n = format!("{}.{}", self.name(h), n);
            self.p.vm(v).name = Some(n.clone());
            return n;
        }
        if self.p.steady {
            // used but never set: a name of its own
            self.fields += 1;
            let n = format!("unset{}", self.fields);
            self.p.vm(v).name = Some(n.clone());
            return n;
        }
        self.scope_declare(v, "v")
    }

    fn wrap(&mut self, e: &E, p: i32, ind: usize) -> Res<String> {
        let t = self.ex(e, ind)?;
        Ok(if prec(e) < p { format!("({})", t) } else { t })
    }

    /// prefix expression
    fn pre(&mut self, e: &E, ind: usize) -> Res<String> {
        let mut x = e;
        while let X::One(a) = &x.k {
            x = a;
        }
        let t = self.ex(e, ind)?;
        Ok(if matches!(x.k, X::Var(_) | X::Glob(_) | X::GlobX(_) | X::Idx(..) | X::Call(..) | X::MCall(..)) { t } else { format!("({})", t) })
    }

    fn args(&mut self, l: &[E], op: bool, ind: usize) -> Res<String> {
        let mut r = vec![];
        for (i, e) in l.iter().enumerate() {
            let t = self.ex(e, ind)?;
            r.push(if i == l.len() - 1 && !op && multi(e) { format!("({})", t) } else { t });
        }
        Ok(r.join(", "))
    }

    fn glob(&self, n: &str) -> String {
        if plain(n) {
            n.to_string()
        } else {
            format!("getfenv()[{}]", lstr(&unlatin(n)))
        }
    }

    fn index(&mut self, o: &E, i: &E, ind: usize) -> Res<String> {
        let t = self.pre(o, ind)?;
        if let Some(n) = sconst(i) {
            if plain(&n) {
                return Ok(format!("{}.{}", t, n));
            }
        }
        Ok(format!("{}[{}]", t, self.ex(i, ind)?))
    }

    fn ex(&mut self, e: &E, ind: usize) -> Res<String> {
        if let Some(b) = notnot(e) {
            return self.ex(b, ind);
        }
        Ok(match &e.k {
            X::Nil => "nil".into(),
            X::Bool(b) => b.to_string(),
            X::Num(n) => lnum(n),
            X::Str(s) => lstr(s),
            X::Var(v) => self.name(*v),
            X::One(a) => return self.ex(a, ind),
            X::Glob(n) => self.glob(n),
            X::GlobX(a) => format!("getfenv()[{}]", self.ex(a, ind)?),
            X::Dots => "...".into(),
            X::Sel(n) if *n > 1 => format!("(select({}, ...))", n),
            X::Sel(_) => "(...)".into(),
            X::Idx(o, i) => return self.index(o, i, ind),
            X::Bin(op, a, b) if self.p.steady && is_cmp(op) && a.is_const() && !b.is_const() => {
                let op = match *op {
                    "<" => ">",
                    "<=" => ">=",
                    ">" => "<",
                    ">=" => "<=",
                    o => o,
                };
                let b = self.wrap(b, 3, ind)?;
                format!("{} {} {}", b, op, self.wrap(a, 4, ind)?)
            }
            X::Bin(op, a, b) => {
                let p = prec_of(op);
                let (l, r) = if matches!(*op, ".." | "^") { (p + 1, p) } else { (p, p + 1) };
                let a = self.wrap(a, l, ind)?;
                format!("{} {} {}", a, op, self.wrap(b, r, ind)?)
            }
            X::And(a, b) | X::Or(a, b) => {
                let and = matches!(e.k, X::And(..));
                let p = if and { 2 } else { 1 };
                let same = matches!((&b.k, and), (X::And(..), true) | (X::Or(..), false));
                let a = self.wrap(a, p, ind)?;
                format!("{} {} {}", a, if and { "and" } else { "or" }, self.wrap(b, p + !same as i32, ind)?)
            }
            X::Un(op, a) => {
                let mut t = self.wrap(a, 7, ind)?;
                if *op == "-" && t.starts_with('-') {
                    t = format!("({})", t);
                }
                format!("{}{}", op, t)
            }
            X::Ifx(a, b, c) => {
                let a = self.ex(a, ind)?;
                let b = self.ex(b, ind)?;
                format!("if {} then {} else {}", a, b, self.ex(c, ind)?)
            }
            X::Call(f, l, op) => {
                if let (X::Idx(o, i), Some(a)) = (&f.k, l.first()) {
                    let same = match (&o.k, &a.k) {
                        (X::Var(x), X::Var(y)) => x == y,
                        (X::Glob(x), X::Glob(y)) => x == y,
                        _ => false,
                    };
                    if let (true, Some(n)) = (same, sconst(i)) {
                        if plain(&n) {
                            let o = self.pre(o, ind)?;
                            return Ok(format!("{}:{}({})", o, n, self.args(&l[1..], *op, ind)?));
                        }
                    }
                }
                let f = self.pre(f, ind)?;
                format!("{}({})", f, self.args(l, *op, ind)?)
            }
            X::MCall(o, m, l, op) => {
                if let (true, X::Idx(_, e), Some(X::Func(..))) = (self.p.steady && matches!(m.as_str(), "Connect" | "connect" | "Once"), &o.k, l.first().map(|f| &f.k)) {
                    if let Some(e) = sconst(e) {
                        self.args = event_args(&e).to_vec();
                    }
                }
                let o = self.pre(o, ind)?;
                format!("{}:{}({})", o, m, self.args(l, *op, ind)?)
            }
            X::Tab(items, op) => {
                if items.is_empty() {
                    return Ok("{}".into());
                }
                let mut r = vec![];
                for (n, (k, v)) in items.iter().enumerate() {
                    if let (true, X::Func(..), Some(k)) = (self.p.steady, &v.k, k.as_ref().and_then(sconst)) {
                        self.args = meta_args(&k).to_vec();
                        if self.args.is_empty() && self.methods.contains(&k) {
                            self.args = vec!["self"];
                        }
                    }
                    let t = self.ex(v, ind + 1)?;
                    r.push(match k {
                        None if n == items.len() - 1 && !op && multi(v) => format!("({})", t),
                        None => t,
                        Some(k) => match sconst(k) {
                            Some(s) if plain(&s) => format!("{} = {}", s, t),
                            _ => format!("[{}] = {}", self.ex(k, ind + 1)?, t),
                        },
                    });
                }
                if r.iter().map(|x| x.chars().count()).sum::<usize>() + r.len() * 2 < 90 && !r.iter().any(|x| x.contains('\n')) {
                    return Ok(format!("{{{}}}", r.join(", ")));
                }
                let pad = tabs(ind + 1);
                let mut s = String::from("{\n");
                for x in r {
                    s += &pad;
                    s += &x;
                    s += ",\n";
                }
                s += &tabs(ind);
                s.push('}');
                s
            }
            X::Func(..) => format!("function{}", self.func(e, ind)?),
            X::Unk => return Err("internal value in code".into()),
        })
    }

    /// everything after the word function (and its name)
    fn func(&mut self, e: &E, ind: usize) -> Res<String> {
        let (pid, caps) = match &e.k {
            X::Func(p, c) => (*p, c.borrow().clone()),
            _ => return Err("function".into()),
        };
        let hints = std::mem::take(&mut self.args);
        let colon = std::mem::take(&mut self.colon);
        let mut f = Func::new(self.p, pid)?;
        let body = f.body(self.p, caps)?;
        let body = Post::run(&mut f, self.p, body);
        self.open();
        let mut ps = vec![];
        for (i, v) in f.params.iter().enumerate() {
            let h = self.p.v(*v).hint.clone().filter(|x| !x.is_empty()).unwrap_or("arg".into());
            ps.push(self.scope_declare(*v, hints.get(i).copied().unwrap_or(&h)));
        }
        if f.d.vararg {
            ps.push("...".into());
        }
        // written with a colon: the first one is not mentioned
        if colon {
            ps.remove(0);
        }
        self.name_by_use(&body);
        let t = self.lines(&body, ind + 1)?;
        self.close();
        Ok(format!("({})\n{}{}end", ps.join(", "), t, tabs(ind)))
    }

    /// names that the script itself gives:  x.Name = "Main"  and functions connected to events
    fn name_by_use(&mut self, l: &[S]) {
        if !self.p.steady {
            return;
        }
        let mut found: Vec<(V, String)> = vec![];
        crate::post::visit(l, &mut |s| match s {
            S::Assign(a, r, _) => {
                if let ([L::Idx(o, k)], [e]) = (&a[..], &r[..]) {
                    if let (X::Var(v), Some("Name"), Some(n)) = (&o.k, sconst(k).as_deref(), sconst(e)) {
                        if let Some(n) = word(&n) {
                            found.push((*v, n));
                        }
                    }
                }
            }
            S::Call(e) => {
                if let X::MCall(o, m, a, _) = &e.k {
                    if let (true, X::Idx(_, k), Some(X::Var(f))) = (m == "Connect" || m == "connect", &o.k, a.first().map(|x| &x.k)) {
                        if let Some(k) = sconst(k).and_then(|k| word(&k)) {
                            found.push((*f, format!("on{}", k)));
                        }
                    }
                }
            }
            _ => {}
        });
        for (v, n) in found {
            let v = self.p.rep(v);
            let x = self.p.vm(v);
            if x.hint.is_none() && !x.param && !x.loopvar && x.name.is_none() {
                x.hint = Some(n);
            }
        }
    }

    /// what the text of a script comes from
    fn library(&self, e: &E) -> Option<String> {
        match &bare(e).k {
            X::MCall(_, m, u, _) if m.starts_with("HttpGet") => u.first().and_then(sconst).and_then(|u| site(&u)),
            X::Call(f, u, _) if matches!(&bare(f).k, X::Idx(_, k) if sconst(k).is_some_and(|k| k.starts_with("HttpGet"))) => u.iter().find_map(sconst).and_then(|u| site(&u)),
            _ => None,
        }
    }

    fn better(&self, e: &E) -> Option<String> {
        let e = bare(e);
        let called = |n: &str| -> Option<String> {
            for p in ["get", "Get", "find", "Find", "create", "Create", "make", "Make", "new", "New", "fetch", "load"] {
                if let Some(r) = n.strip_prefix(p).filter(|r| r.starts_with(|c: char| c.is_ascii_uppercase())) {
                    return word(&small(r));
                }
            }
            None
        };
        match &e.k {
            X::Call(f, a, _) => match &bare(f).k {
                X::Call(g, x, _) if matches!(&bare(g).k, X::Glob(n) if n == "loadstring") => x.first().and_then(|x| self.library(x)),
                X::Glob(n) => match n.as_str() {
                    "tostring" => Some("text".into()),
                    "tonumber" => Some("number".into()),
                    "tick" | "time" => Some("now".into()),
                    "require" => match a.first().map(|a| &bare(a).k) {
                        Some(X::Idx(_, k)) => sconst(k).and_then(|k| word(&k)),
                        Some(X::MCall(_, _, l, _)) => l.first().and_then(sconst).and_then(|k| word(&k)),
                        _ => Some("module".into()),
                    },
                    "setmetatable" => Some("object".into()),
                    n => called(n),
                },
                X::Idx(o, k) => {
                    let k = sconst(k)?;
                    match (&o.k, k.as_str()) {
                        (X::Glob(l), "clock" | "time") if l == "os" => Some("now".into()),
                        (X::Glob(l), "format" | "sub" | "gsub" | "rep" | "upper" | "lower" | "char" | "reverse") if l == "string" => Some("text".into()),
                        (X::Glob(l), "concat") if l == "table" => Some("text".into()),
                        (_, "new" | "fromRGB" | "fromHSV" | "fromHex" | "Angles" | "lookAt") => None,
                        (_, k) => called(k),
                    }
                }
                X::Var(v) => self.p.v(self.p.rep(*v)).name.as_deref().and_then(called),
                _ => None,
            },
            X::Un("#", _) => Some("count".into()),
            X::Un("not ", _) | X::Bool(_) => Some("flag".into()),
            X::Bin("..", ..) | X::Str(_) => Some("text".into()),
            X::Bin(op, ..) if is_cmp(op) => Some("flag".into()),
            X::MCall(_, m, ..) if matches!(m.as_str(), "IsA" | "IsDescendantOf" | "IsKeyDown") => Some("flag".into()),
            X::MCall(_, m, ..) if matches!(m.as_str(), "format" | "sub" | "gsub" | "rep" | "upper" | "lower") => Some("text".into()),
            X::Or(a, _) => self.hintof(a),
            X::Idx(..) => self.plainhint(e).and_then(|n| word(&n)),
            _ => None,
        }
    }

    fn hintof(&self, e: &E) -> Option<String> {
        if self.p.steady {
            return self.better(e).or_else(|| self.plainhint(e).filter(|h| h.len() >= 2 || matches!(h.as_str(), "x" | "y" | "z")));
        }
        self.plainhint(e)
    }

    fn plainhint(&self, e: &E) -> Option<String> {
        let mut e = e;
        while let X::One(a) = &e.k {
            e = a;
        }
        match &e.k {
            X::MCall(_, m, a, _) => {
                if matches!(m.as_str(), "GetService" | "WaitForChild" | "FindFirstChild" | "FindFirstChildOfClass" | "FindFirstChildWhichIsA" | "service" | "getService") {
                    if let Some(s) = a.first().and_then(sconst) {
                        return Some(s);
                    }
                }
                for p in ["Create", "Add", "Make", "New"] {
                    if let Some(r) = m.strip_prefix(p) {
                        return Some(if r.is_empty() { m.clone() } else { r.to_string() });
                    }
                }
                if let Some(r) = m.strip_prefix("Get") {
                    return Some(r.to_string());
                }
                match m.as_str() {
                    "Connect" => Some("connection".into()),
                    "Clone" => Some("clone".into()),
                    _ => None,
                }
            }
            X::Call(f, a, _) => {
                if let X::Idx(o, i) = &f.k {
                    if let (X::Glob(g), Some(n)) = (&o.k, sconst(i)) {
                        if n == "new" {
                            if g == "Instance" {
                                if let Some(s) = a.first().and_then(sconst) {
                                    return Some(s);
                                }
                            }
                            let mut c = g.chars();
                            let f = c.next().map(|x| x.to_lowercase().collect::<String>()).unwrap_or_default();
                            return Some(f + c.as_str());
                        }
                    }
                }
                None
            }
            X::Idx(_, i) => sconst(i),
            X::Glob(g) => Some(format!("{}_", g)),
            X::Func(..) => Some("fn".into()),
            X::Tab(..) => Some("tbl".into()),
            _ => None,
        }
    }

    fn declare(&mut self, vs: &[V], es: &[E]) -> String {
        let mut r = vec![];
        let guarded = self.p.steady && vs.len() >= 2 && matches!(es, [e] if matches!(&e.k, X::Call(f, ..) if matches!(&f.k, X::Glob(n) if n == "pcall" || n == "xpcall")));
        for (i, v) in vs.iter().enumerate() {
            let mut h = self.p.v(*v).hint.clone();
            if guarded && i < 2 && h.is_none() {
                h = Some(["success", "result"][i].into());
            }
            if h.is_none() && i < es.len() && (es.len() == vs.len() || i == 0) {
                h = self.hintof(&es[i]);
            }
            let h = h.filter(|x| !x.is_empty()).unwrap_or("v".into());
            r.push(self.scope_declare(*v, &h));
        }
        r.join(", ")
    }

    fn exs(&mut self, l: &[E], ind: usize) -> Res<String> {
        Ok(l.iter().map(|e| self.ex(e, ind)).collect::<Res<Vec<_>>>()?.join(", "))
    }

    fn block(&mut self, l: &[S], ind: usize) -> Res<String> {
        self.open();
        let r = self.lines(l, ind);
        self.close();
        r
    }

    /// a condition; a long one gets a line for every part
    fn cond(&mut self, e: &E, ind: usize, room: usize) -> Res<String> {
        let t = self.ex(e, ind)?;
        if !self.p.steady || t.len() + room + ind * 4 < 118 || t.contains('\n') {
            return Ok(t);
        }
        let and = matches!(e.k, X::And(..));
        // every part of the chain, however it is nested
        let mut parts = vec![];
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            match &x.k {
                X::And(a, b) if and => todo.extend([b, a]),
                X::Or(a, b) if !and => todo.extend([b, a]),
                _ => parts.push(x),
            }
        }
        if parts.len() < 3 {
            return Ok(t);
        }
        let mut o = String::new();
        for (i, y) in parts.into_iter().enumerate() {
            if i > 0 {
                o += &format!("\n{}{} ", tabs(ind + 1), if and { "and" } else { "or" });
            }
            o += &self.wrap(y, if and { 3 } else { 2 }, ind + 1)?;
        }
        o.push('\n');
        o += &tabs(ind);
        Ok(o)
    }

    fn head(word: &str, c: &str, end: &str) -> String {
        if c.ends_with(|x: char| x == '\n' || x == '\t') || c.contains("\n") && c.trim_end_matches('\t').ends_with('\n') {
            format!("{} {}{}", word, c, end)
        } else {
            format!("{} {} {}", word, c, end)
        }
    }

    fn lines(&mut self, l: &[S], ind: usize) -> Res<String> {
        let pad = tabs(ind);
        let mut o: Vec<String> = vec![];
        let mut prev = false;
        let mut line = true;
        for s in l {
            let t = match s {
                S::Local(vs, es) => {
                    if vs.len() == 1 && es.len() == 1 && matches!(es[0].k, X::Func(..)) {
                        if self.p.steady {
                            let n = self.declare(vs, es);
                            format!("local function {}{}", n, self.func(&es[0], ind)?)
                        } else {
                            let f = self.func(&es[0], ind)?;
                            format!("local function {}{}", self.declare(vs, es), f)
                        }
                    } else if es.is_empty() {
                        format!("local {}", self.declare(vs, es))
                    } else {
                        let r = if es.len() == vs.len() { self.exs(es, ind)? } else { self.args(es, es.len() < vs.len(), ind)? };
                        format!("local {} = {}", self.declare(vs, es), r)
                    }
                }
                S::LocalFunc(v, e) => {
                    let h = self.p.v(*v).hint.clone().unwrap_or("fn".into());
                    let n = self.scope_declare(*v, &h);
                    format!("local function {}{}", n, self.func(e, ind)?)
                }
                S::Assign(ls, r, _) => {
                    let mut a = vec![];
                    for x in ls {
                        a.push(match x {
                            L::Var(v) => self.name(*v),
                            L::Glob(n) => self.glob(n),
                            L::GlobX(e) => format!("getfenv()[{}]", self.ex(e, ind)?),
                            L::Idx(o, i) => self.index(o, i, ind)?,
                        });
                    }
                    if a.len() == 1 && matches!(r[0].k, X::Func(..)) && dotted(&a[0]) {
                        let mut n = a[0].clone();
                        if let (true, L::Idx(_, k), X::Func(q, _)) = (self.p.steady, &ls[0], &r[0].k) {
                            let k = sconst(k).unwrap_or_default();
                            let takes = self.p.protos.get(q).map_or(0, |d| d.params.len());
                            if self.methods.contains(&k) && takes > 0 {
                                self.args = vec!["self"];
                                if !self.seen("self") {
                                    n = format!("{}:{}", &n[..n.len() - k.len() - 1], k);
                                    self.colon = true;
                                }
                            } else {
                                self.args = meta_args(&k).to_vec();
                            }
                        }
                        format!("function {}{}", n, self.func(&r[0], ind)?)
                    } else {
                        let mut t = None;
                        if a.len() == 1 {
                            if let X::Bin(op, x, y) = &r[0].k {
                                if !is_cmp(op) && !x.side && self.ex(x, ind)? == a[0] {
                                    t = Some(format!("{} {}= {}", a[0], op, self.ex(y, ind)?));
                                }
                            }
                        }
                        match t {
                            Some(t) => t,
                            None => format!("{} = {}", a.join(", "), self.exs(r, ind)?),
                        }
                    }
                }
                S::Call(e) => self.ex(e, ind)?,
                S::Return(l, _) if l.is_empty() => "return".into(),
                S::Return(l, op) => format!("return {}", self.args(l, *op, ind)?),
                S::Break => "break".into(),
                S::Continue => "continue".into(),
                S::If(c, a, b) => self.ifs(c, a, b, ind)?,
                S::Loop(a) => format!("while true do\n{}{}end", self.block(a, ind + 1)?, pad),
                S::While(a, c) => {
                    let c = self.cond(c, ind, 9)?;
                    format!("{}\n{}{}end", Self::head("while", &c, "do"), self.block(a, ind + 1)?, pad)
                }
                S::Repeat(a, c) => {
                    self.open();
                    let a = self.lines(a, ind + 1)?;
                    let c = self.ex(c, ind)?;
                    self.close();
                    format!("repeat\n{}{}until {}", a, pad, c)
                }
                S::ForNum(v, a, b, c, d) => {
                    let mut h = format!("{}, ", self.ex(a, ind)?);
                    h += &self.ex(b, ind)?;
                    if let Some(c) = c {
                        h += &format!(", {}", self.ex(c, ind)?);
                    }
                    self.open();
                    let n = self.scope_declare(*v, "i");
                    let d = self.lines(d, ind + 1)?;
                    self.close();
                    format!("for {} = {} do\n{}{}end", n, h, d, pad)
                }
                S::ForIn(vs, r, d) => {
                    let h = self.args(r, true, ind)?;
                    let mut ns = vec![];
                    self.open();
                    let (first, second) = if self.p.steady { looped(r) } else { ("k", "v") };
                    // nobody reads the last ones
                    let mut vs = &vs[..];
                    while self.p.steady && vs.len() > 1 && self.p.v(vs[vs.len() - 1]).hint.as_deref() == Some("_") {
                        vs = &vs[..vs.len() - 1];
                    }
                    for (i, v) in vs.iter().enumerate() {
                        let n = match i {
                            0 if vs.len() == 1 && !self.p.steady => "item",
                            0 => first,
                            1 => second,
                            _ => "w",
                        };
                        let unused = self.p.steady && self.p.v(*v).hint.as_deref() == Some("_");
                        ns.push(self.scope_declare(*v, if unused { "_" } else { n }));
                    }
                    let d = self.lines(d, ind + 1)?;
                    self.close();
                    format!("for {} in {} do\n{}{}end", ns.join(", "), h, d, pad)
                }
                S::Trap => continue,
                S::ForTest(..) => return Err("stmt fortest".into()),
            };
            if t.starts_with('(') {
                if let Some(z) = o.iter().rposition(|x| x != "\n") {
                    if !o[z].trim().is_empty() {
                        let n = o[z].trim_end_matches('\n').len();
                        o[z].truncate(n);
                        o[z] += ";\n";
                    }
                }
            }
            let big = t.contains('\n');
            // room around functions, and around everything long at the top
            let fun = self.p.steady && big && (t.starts_with("local function ") || t.starts_with("function "));
            if !o.is_empty() && (if ind == 0 { big || prev } else { fun || prev }) {
                o.push("\n".into());
            }
            // a new object starts a new group
            let made = self.p.steady && t.starts_with("local ") && !big && t.contains(" = Instance.new(");
            if made && !line && o.last().is_some_and(|x| x != "\n") {
                o.push("\n".into());
            }
            line = t.starts_with("local ");
            prev = if ind == 0 { big } else { fun };
            o.push(format!("{}{}\n", pad, t));
        }
        Ok(o.concat())
    }

    fn ifs(&mut self, c: &E, a: &[S], b: &[S], ind: usize) -> Res<String> {
        let pad = tabs(ind);
        let c = self.cond(c, ind, 9)?;
        let mut t = Self::head("if", &c, "then") + "\n";
        t += &self.block(a, ind + 1)?;
        let mut y = b;
        while !y.is_empty() {
            t += &pad;
            if let [S::If(c, a, b)] = y {
                let c = self.cond(c, ind, 13)?;
                t += &Self::head("elseif", &c, "then");
                t += "\n";
                t += &self.block(a, ind + 1)?;
                y = b;
            } else {
                t += "else\n";
                t += &self.block(y, ind + 1)?;
                break;
            }
        }
        t += &pad;
        t += "end";
        Ok(t)
    }
}

/// Luau source of converted functions; the first one is the script. Gives the text and the number of holes
pub fn source(ps: &[Proto], marktraps: bool, steady: bool) -> Res<(String, usize)> {
    let root = ps.first().ok_or("no functions")?.id;
    let mut p = Prog::new(ps.iter().map(crate::flow::convert).collect(), marktraps, steady);
    let mut f = Func::new(&mut p, root)?;
    let body = f.body(&mut p, vec![])?;
    let body = Post::run(&mut f, &mut p, body);
    let mut taken = HashMap::new();
    for g in p.globals.clone().into_iter().chain(["getfenv", "select", "math"].map(String::from)) {
        taken.insert(g, 1);
    }
    let mut methods = HashSet::new();
    if steady {
        for r in p.protos.values().flat_map(|d| &d.code).flat_map(|c| &c.1) {
            let get: HashMap<Id, (&O, &O)> = r.ev.iter().filter_map(|e| if let K::Idx(a, b) = &e.k { Some((e.id, (a, b))) } else { None }).collect();
            for e in &r.ev {
                if let K::Call(O::V(f, 0), a) = &e.k {
                    if let (Some((o, O::Str(n))), Some(x)) = (get.get(f), a.first()) {
                        if *o == x {
                            methods.insert(latin(n));
                        }
                    }
                }
            }
        }
        taken.insert("table".into(), 1);
        taken.insert("string".into(), 1);
        p.taken.clear();
    } else {
        p.taken = taken.clone();
    }
    let mut w = Printer { p: &mut p, scopes: vec![taken], methods, args: vec![], fields: 0, colon: false };
    w.name_by_use(&body);
    let t = w.lines(&body, 0)?;
    Ok((t, p.errors))
}

/// names for the variables of a loop, by what it goes through
fn looped(r: &[E]) -> (&'static str, &'static str) {
    let mut e = match r.first() {
        Some(e) => e,
        None => return ("k", "v"),
    };
    while let X::One(a) = &e.k {
        e = a;
    }
    let (f, a) = match &e.k {
        X::Call(f, a, _) => (f, a),
        X::MCall(_, m, ..) if m == "gmatch" => return ("item", "v"),
        _ => return ("k", "v"),
    };
    let first = match &f.k {
        X::Glob(n) if n == "ipairs" => "i",
        X::Glob(n) if n == "pairs" || n == "next" => "k",
        X::Idx(_, k) if sconst(k).as_deref() == Some("gmatch") => return ("item", "v"),
        _ => return ("k", "v"),
    };
    let mut x = match a.first() {
        Some(x) => x,
        None => return (first, "v"),
    };
    while let X::One(a) = &x.k {
        x = a;
    }
    let n = match &x.k {
        X::MCall(_, m, ..) => m.as_str(),
        _ => "",
    };
    match n {
        "GetPlayers" | "getPlayers" => ("i", "player"),
        "GetChildren" | "getChildren" | "children" => ("i", "child"),
        "GetDescendants" | "getDescendants" => ("i", "descendant"),
        "GetTouchingParts" | "GetPartsInPart" | "GetPartBoundsInBox" | "GetPartBoundsInRadius" => ("i", "part"),
        "GetConnections" => ("i", "connection"),
        "GetPlayingAnimationTracks" => ("i", "track"),
        _ => (first, "v"),
    }
}
