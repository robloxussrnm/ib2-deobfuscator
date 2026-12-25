//! runs the handlers of a register virtual machine on unknown values and records what they do.
//! Works on the syntax tree of the machine itself, so names, opcode numbers and merged handlers do not matter
use crate::ir::*;
use crate::syntax::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

type Res<T> = Result<T, String>;

/// how many results or extra arguments stand for "all of them"
const NRES: i32 = 8;
const NVA: i32 = 20;
const LOOP: &str = "main loop";

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Key {
    N(i64),
    F(u64),
    S(Bytes),
    B(bool),
}

#[derive(Default)]
pub struct Tab<'a> {
    pub map: HashMap<Key, Val<'a>>,
    pub meta: Option<Val<'a>>,
    /// holds all results of this call, or all extra arguments starting with key 0
    open: Option<Id>,
}

pub type T<'a> = Rc<RefCell<Tab<'a>>>;

#[derive(Clone)]
pub enum Val<'a> {
    Unset,
    Nil,
    Bool(bool),
    Num(f64),
    Str(Bytes),
    /// only known when the script runs
    Sym(O),
    Param(i64),
    Tab(T<'a>),
    Func(&'a Func),
    Lib(String),
    Stack,
    Env,
    Ups,
    /// list of captured variables that are still open, and its length
    Open,
    OpenLen,
    Cell(u8, i64),
}

enum Flow<'a> {
    Go,
    Break,
    Ret(Vec<Val<'a>>),
    /// the loop of the machine was reached
    Loop,
}

#[derive(Clone)]
struct State<'a> {
    vals: Vec<Val<'a>>,
    /// items put into the tables that are being built, by register
    items: Rc<BTreeMap<i64, i64>>,
}

struct Seg {
    pc: i64,
    run: Run,
}

pub struct Machine<'a> {
    src: &'a [u8],
    env: Vec<Val<'a>>,
    init: HashMap<u32, (&'a Ex, usize, usize)>,
    wrap: &'a Func,
    head: &'a St,
    body: &'a [St],
    inst: &'a Loc,
    ip: &'a Loc,
    /// variables that keep their value from one instruction to the next
    keep: Vec<u32>,
    roles: Vec<(u32, u8)>,
    args: Vec<Vec<Val<'a>>>,
    // recording
    on: bool,
    probe: bool,
    ev: Vec<Ev>,
    dec: Vec<bool>,
    dp: usize,
    dp0: usize,
    regs: HashMap<i64, O>,
    seen: Vec<(O, bool)>,
    segs: Vec<Seg>,
    pc: i64,
    first: bool,
    nid: Id,
    items: Rc<BTreeMap<i64, i64>>,
    protos: Vec<T<'a>>,
    depth: u32,
}

fn key(v: &Val) -> Res<Key> {
    Ok(match v {
        Val::Num(n) if *n == n.trunc() && n.abs() < 9e15 => Key::N(*n as i64),
        Val::Num(n) => Key::F(n.to_bits()),
        Val::Str(s) => Key::S(s.clone()),
        Val::Bool(b) => Key::B(*b),
        _ => return Err("table key".into()),
    })
}

fn known<'a>(v: &Val<'a>) -> bool {
    !matches!(v, Val::Sym(_) | Val::Param(_) | Val::OpenLen)
}

fn truthy(v: &Val) -> bool {
    !matches!(v, Val::Nil | Val::Bool(false) | Val::Unset)
}

pub fn number(n: f64) -> O {
    O::Num(if n.is_nan() {
        Num::S("nan")
    } else if n == f64::INFINITY {
        Num::S("inf")
    } else if n == f64::NEG_INFINITY {
        Num::S("-inf")
    } else if n == 0.0 && n.is_sign_negative() {
        Num::S("-0")
    } else if n == n.trunc() && n.abs() < 9e15 {
        Num::I(n as i64)
    } else {
        Num::F(n)
    })
}

fn textof(s: &[u8]) -> Bytes {
    // a string literal without its quotes
    let mut o = vec![];
    if s[0] == b'[' {
        let n = s.iter().skip(1).position(|c| *c == b'[').unwrap_or(0) + 2;
        let b = &s[n..s.len() - n];
        return b.strip_prefix(b"\n").unwrap_or(b).into();
    }
    let b = &s[1..s.len() - 1];
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        i += 1;
        if c != b'\\' || i >= b.len() {
            o.push(c);
            continue;
        }
        let c = b[i];
        i += 1;
        match c {
            b'a' => o.push(7),
            b'b' => o.push(8),
            b'f' => o.push(12),
            b'n' => o.push(10),
            b'r' => o.push(13),
            b't' => o.push(9),
            b'v' => o.push(11),
            b'x' => {
                let h = std::str::from_utf8(&b[i..(i + 2).min(b.len())]).ok().and_then(|h| u8::from_str_radix(h, 16).ok());
                o.push(h.unwrap_or(0));
                i += 2;
            }
            b'0'..=b'9' => {
                let mut n = (c - b'0') as u32;
                let mut k = 1;
                while k < 3 && i < b.len() && b[i].is_ascii_digit() {
                    n = n * 10 + (b[i] - b'0') as u32;
                    i += 1;
                    k += 1;
                }
                o.push(n as u8);
            }
            c => o.push(c),
        }
    }
    o.into()
}

fn numeral(s: &[u8]) -> Res<f64> {
    let t: String = s.iter().filter(|c| **c != b'_').map(|c| *c as char).collect::<String>().to_lowercase();
    let bad = |_| format!("number {}", t);
    if let Some(h) = t.strip_prefix("0x") {
        return u64::from_str_radix(h, 16).map(|x| x as f64).map_err(bad);
    }
    if let Some(h) = t.strip_prefix("0b") {
        return u64::from_str_radix(h, 2).map(|x| x as f64).map_err(bad);
    }
    t.parse().map_err(|_| format!("number {}", t))
}

/// the variable, table and position in  a = b[c]
fn fetch(s: &St) -> Option<(&Loc, &Loc, &Loc)> {
    let (v, e) = match &s.k {
        S::Assign(v, e) if !v.is_empty() && !e.is_empty() => (v[0].local()?, &e[0]),
        S::Local(v, e) if !v.is_empty() && !e.is_empty() => (&v[0], &e[0]),
        _ => return None,
    };
    match &e.un().k {
        X::Index(t, i) => Some((v, t.local()?, i.local()?)),
        _ => None,
    }
}

/// Wrap(Deserialize(), {}, environment): the machine is started here
pub struct Start<'a> {
    pub wrap: &'a Loc,
    pub load: &'a Ex,
    pub call: &'a Ex,
}

pub fn starts(root: &[St]) -> Vec<Start<'_>> {
    let mut r = vec![];
    walk(root, &mut |n| {
        if let N::E(e @ Ex { k: X::Call(f, a), .. }) = n {
            if let (Some(w), true) = (f.local(), a.len() >= 2) {
                if let (X::Call(g, l), X::Table(t)) = (&a[0].un().k, &a[1].un().k) {
                    if g.local().is_some() && l.is_empty() && t.is_empty() {
                        r.push(Start { wrap: w, load: &a[0], call: e });
                    }
                }
            }
        }
        true
    });
    r
}

impl<'a> Machine<'a> {
    pub fn new(src: &'a [u8], root: &'a [St], locals: u32, start: &Start) -> Res<Machine<'a>> {
        let mut init: HashMap<u32, (&'a Ex, usize, usize)> = HashMap::new();
        walk(root, &mut |n| {
            if let N::S(s) = n {
                match &s.k {
                    S::Local(v, e) => {
                        for (i, l) in v.iter().enumerate() {
                            if let Some(x) = e.get(i.min(e.len().max(1) - 1)) {
                                init.insert(l.id, (x, i, e.len()));
                            }
                        }
                    }
                    S::LocalFunc(l, e) => {
                        init.insert(l.id, (e, 0, 1));
                    }
                    S::Assign(v, e) if v.len() == 1 && e.len() == 1 => {
                        if let (Some(l), X::Func(_)) = (v[0].local(), &e[0].un().k) {
                            init.entry(l.id).or_insert((&e[0], 0, 1));
                        }
                    }
                    S::FuncStat(v, e) => {
                        if let Some(l) = v.local() {
                            init.entry(l.id).or_insert((e, 0, 1));
                        }
                    }
                    _ => {}
                }
            }
            true
        });
        let wrap: &'a Func = match init.get(&start.wrap.id).map(|x| &x.0.un().k) {
            Some(X::Func(f)) => f,
            _ => return Err("the machine's function was not found".into()),
        };
        let mut head: Option<&'a St> = None;
        walk(&wrap.body, &mut |n| {
            if let N::S(s @ St { k: S::While(_, b) | S::Repeat(b, _), .. }) = n {
                if b.first().and_then(fetch).is_some() {
                    head = Some(s);
                    return false;
                }
            }
            true
        });
        let head = head.ok_or("the machine's main loop was not found")?;
        let body: &'a [St] = match &head.k {
            S::While(_, b) | S::Repeat(b, _) => b,
            _ => unreachable!(),
        };
        let (inst, _, ip) = fetch(&body[0]).unwrap();
        // what is written in the loop but declared outside
        let (mut inner, mut set) = (HashSet::new(), vec![]);
        walk(body, &mut |n| {
            match n {
                N::S(s) => match &s.k {
                    S::Local(v, _) | S::ForIn(v, ..) => inner.extend(v.iter().map(|l| l.id)),
                    S::LocalFunc(l, _) | S::For(l, ..) => {
                        inner.insert(l.id);
                    }
                    S::Assign(v, _) => set.extend(v.iter().filter_map(|x| x.local()).map(|l| l.id)),
                    S::Compound(v, _) => set.extend(v.local().map(|l| l.id)),
                    _ => {}
                },
                N::E(Ex { k: X::Func(f), .. }) => inner.extend(f.params.iter().map(|l| l.id)),
                _ => {}
            }
            true
        });
        let mut keep = vec![];
        for x in set {
            if !inner.contains(&x) && x != inst.id && !keep.contains(&x) {
                keep.push(x);
            }
        }
        Ok(Machine {
            src,
            env: vec![Val::Unset; locals as usize + 1],
            init,
            wrap,
            head,
            body,
            inst,
            ip,
            keep,
            roles: vec![],
            args: vec![],
            on: false,
            probe: false,
            ev: vec![],
            dec: vec![],
            dp: 0,
            dp0: 0,
            regs: HashMap::new(),
            seen: vec![],
            segs: vec![],
            pc: 0,
            first: true,
            nid: 0,
            items: Default::default(),
            protos: vec![],
            depth: 0,
        })
    }

    /// all functions of the loaded script, the first one is the script itself
    pub fn lift(&mut self, root: T<'a>) -> Res<Vec<Proto>> {
        // which variable is which: start the machine with one parameter and look
        self.enter(Val::Tab(root.clone()), Some(1))?;
        self.protos.push(root);
        let mut out = vec![];
        while out.len() < self.protos.len() {
            let t = self.protos[out.len()].clone();
            let p = self.proto(t, out.len() as u32 + 1)?;
            out.push(p);
        }
        Ok(out)
    }

    /// run the start of a function up to the main loop
    fn enter(&mut self, chunk: Val<'a>, pretend: Option<i64>) -> Res<i64> {
        self.on = false;
        let t = match &chunk {
            Val::Tab(t) => t.clone(),
            _ => return Err("function table".into()),
        };
        let nums: Vec<(Key, i64)> = t.borrow().map.iter().filter_map(|(k, v)| if let Val::Num(n) = v { Some((k.clone(), *n as i64)) } else { None }).collect();
        let (k, n) = match &nums[..] {
            [x] => x.clone(),
            _ => return Err("parameter count".into()),
        };
        let n = pretend.unwrap_or(n);
        if pretend.is_some() {
            t.borrow_mut().map.insert(k.clone(), Val::Num(n as f64));
        }
        let args: Vec<Val<'a>> = (0..n).map(Val::Param).chain((1..=NVA).map(|i| Val::Sym(O::Va(i)))).collect();
        let r = self.start(chunk, args);
        if pretend.is_some() {
            t.borrow_mut().map.insert(k, Val::Num(nums[0].1 as f64));
        }
        r?;
        if pretend.is_some() {
            for i in 0..self.env.len() {
                if let Val::Tab(t) = &self.env[i] {
                    let t = t.borrow();
                    let role = match t.map.get(&Key::N(0)) {
                        Some(Val::Param(0)) => 0,
                        Some(Val::Sym(O::Va(1))) => 1,
                        None if t.map.is_empty() => 2,
                        _ => continue,
                    };
                    self.roles.push((i as u32, role));
                }
            }
            if !self.roles.iter().any(|r| r.1 == 0) {
                return Err("the machine's registers were not found".into());
            }
        }
        for (v, role) in &self.roles {
            match role {
                0 => self.env[*v as usize] = Val::Stack,
                1 => {
                    if let Val::Tab(t) = &self.env[*v as usize] {
                        t.borrow_mut().open = Some(-1);
                    }
                }
                _ => self.env[*v as usize] = Val::Open,
            }
        }
        Ok(n)
    }

    fn start(&mut self, chunk: Val<'a>, args: Vec<Val<'a>>) -> Res<()> {
        self.args.clear();
        self.depth = 0;
        let f = match self.invoke(self.wrap, vec![chunk, Val::Ups, Val::Env])? {
            Flow::Ret(v) => match v.first() {
                Some(Val::Func(f)) => *f,
                _ => return Err("the machine gives no function".into()),
            },
            _ => return Err("the machine gives no function".into()),
        };
        match self.invoke(f, args) {
            Ok(Flow::Loop) => Ok(()),
            // reached inside a protected call
            Err(e) if e == LOOP => Ok(()),
            Err(e) => Err(e),
            _ => Err("the main loop was not reached".into()),
        }
    }

    fn state(&self) -> State<'a> {
        State { vals: self.keep.iter().map(|v| self.env[*v as usize].clone()).collect(), items: self.items.clone() }
    }

    fn at(&self, v: &Loc) -> Res<i64> {
        match self.env[v.id as usize] {
            Val::Num(n) => Ok(n as i64),
            _ => Err("instruction position".into()),
        }
    }

    fn proto(&mut self, t: T<'a>, id: u32) -> Res<Proto> {
        let n = self.enter(Val::Tab(t), None)?;
        self.items = Default::default();
        let entry = self.at(self.ip)?;
        let mut states: HashMap<i64, State<'a>> = HashMap::from([(entry, self.state())]);
        let mut code: OMap<Runs> = OMap::new();
        let mut todo = vec![entry];
        let mut done = HashSet::new();
        while let Some(pc) = todo.pop() {
            if !done.insert(pc) {
                continue;
            }
            let st = states[&pc].clone();
            let mut alts = vec![vec![]];
            let mut paths = 0;
            while let Some(dec) = alts.pop() {
                paths += 1;
                if paths > 200 {
                    break;
                }
                let base = dec.len();
                let x = self.run(pc, &st, dec);
                for i in base..self.dec.len() {
                    let mut d = self.dec[..=i].to_vec();
                    d[i] = !d[i];
                    alts.push(d);
                }
                if let Exit::Next(t) = x {
                    states.entry(t).or_insert_with(|| self.state());
                    todo.push(t);
                }
                for s in std::mem::take(&mut self.segs) {
                    match code.map.get_mut(&s.pc) {
                        Some(l) => {
                            if !l.iter().any(|r| r.dec == s.run.dec) {
                                l.push(s.run);
                            }
                        }
                        None => code.insert(s.pc, vec![s.run]),
                    }
                }
            }
        }
        thread(&mut code);
        let code: Vec<(i64, Runs)> = code.order.iter().map(|k| (*k, code.map.remove(k).unwrap())).collect();
        Ok(Proto { id, n, base: 1, vararg: false, params: vec![], entry, code })
    }

    fn cut(&mut self, x: Exit) {
        let run = Run { dec: self.dec[self.dp0.min(self.dec.len())..self.dp.min(self.dec.len())].to_vec(), ev: std::mem::take(&mut self.ev), x };
        self.segs.push(Seg { pc: self.pc, run });
        self.dp0 = self.dp;
        self.regs.clear();
        self.seen.clear();
    }

    /// one instruction, with the given answers to its tests
    fn run(&mut self, pc: i64, st: &State<'a>, dec: Vec<bool>) -> Exit {
        for (v, x) in self.keep.iter().zip(&st.vals) {
            self.env[*v as usize] = x.clone();
        }
        self.items = st.items.clone();
        self.env[self.ip.id as usize] = Val::Num(pc as f64);
        self.pc = pc;
        self.ev.clear();
        self.segs.clear();
        self.regs.clear();
        self.seen.clear();
        self.dec = dec;
        self.dp = 0;
        self.dp0 = 0;
        self.first = true;
        self.on = true;
        self.args.truncate(1);
        self.depth = 0;
        let x = match self.block(self.body) {
            Ok(Flow::Go) => match self.at(self.ip) {
                Ok(n) => Exit::Next(n),
                Err(_) => Exit::Err,
            },
            Ok(Flow::Ret(v)) => match v.iter().map(|x| self.op(x)).collect::<Res<Vec<O>>>() {
                Ok(l) => Exit::Ret(l),
                Err(_) => Exit::Err,
            },
            Ok(_) => Exit::Err,
            Err(e) => {
                if std::env::var_os("TRACE").is_some() {
                    eprintln!("pc {}: {}", pc, e);
                }
                Exit::Err
            }
        };
        self.on = false;
        self.cut(x.clone());
        x
    }

    // ---- recording
    fn emit(&mut self, k: K) -> Res<Id> {
        if !self.on {
            return Err("unknown value at the start".into());
        }
        if self.ev.len() > 200_000 {
            return Err("instruction too long".into());
        }
        self.nid += 1;
        self.ev.push(Ev { id: self.nid, k });
        Ok(self.nid)
    }

    fn sym(&mut self, k: K) -> Res<Val<'a>> {
        Ok(Val::Sym(O::V(self.emit(k)?, 0)))
    }

    /// a value as an operand
    fn op(&mut self, v: &Val<'a>) -> Res<O> {
        Ok(match v {
            Val::Nil | Val::Unset => O::Nil,
            Val::Bool(b) => O::Bool(*b),
            Val::Num(n) => number(*n),
            Val::Str(s) => O::Str(s.clone()),
            Val::Sym(o) => o.clone(),
            Val::Param(i) => self.read(*i)?,
            Val::Tab(t) if t.borrow().map.is_empty() && t.borrow().meta.is_none() => O::V(self.emit(K::Tab(vec![], vec![]))?, 0),
            Val::Env => return Err("environment as a value".into()),
            _ => return Err("internal value".into()),
        })
    }

    fn read(&mut self, r: i64) -> Res<O> {
        if let Some(o) = self.regs.get(&r) {
            return Ok(o.clone());
        }
        let o = O::V(self.emit(K::Get(b'r', r + 1))?, 0);
        self.regs.insert(r, o.clone());
        Ok(o)
    }

    fn write(&mut self, r: i64, v: &Val<'a>) -> Res<()> {
        let fresh = matches!(v, Val::Tab(_));
        let o = self.op(v)?;
        if fresh {
            Rc::make_mut(&mut self.items).insert(r, 0);
        }
        self.emit(K::Set(b'r', r + 1, o.clone()))?;
        self.regs.insert(r, o);
        Ok(())
    }

    fn branch(&mut self, o: O) -> Res<bool> {
        if let Some(x) = self.seen.iter().find(|x| x.0 == o) {
            return Ok(x.1);
        }
        if self.dp == self.dec.len() {
            self.dec.push(true);
        }
        let d = self.dec[self.dp];
        self.dp += 1;
        self.emit(K::Br(o.clone(), d))?;
        self.seen.push((o, d));
        Ok(d)
    }

    // ---- statements
    fn block(&mut self, l: &'a [St]) -> Res<Flow<'a>> {
        for s in l {
            match self.stat(s)? {
                Flow::Go => {}
                f => return Ok(f),
            }
        }
        Ok(Flow::Go)
    }

    fn list(&mut self, l: &'a [Ex]) -> Res<Vec<Val<'a>>> {
        let mut r = vec![];
        for (i, e) in l.iter().enumerate() {
            if i == l.len() - 1 {
                r.extend(self.many(e)?);
            } else {
                r.push(self.eval(e)?);
            }
        }
        Ok(r)
    }

    fn set(&mut self, l: &Loc, v: Val<'a>) -> Res<()> {
        if self.on && l == self.inst {
            // the next instruction starts, also in the middle of a merged handler
            if !self.first {
                let n = self.at(self.ip)?;
                self.cut(Exit::Next(n));
                self.pc = n;
            }
            self.first = false;
        }
        let v = match (&self.env[l.id as usize], v) {
            (Val::Stack, Val::Tab(_)) if self.on => Val::Stack,
            (_, v) => v,
        };
        self.env[l.id as usize] = v;
        Ok(())
    }

    fn stat(&mut self, s: &'a St) -> Res<Flow<'a>> {
        if std::ptr::eq(s, self.head) {
            return Ok(Flow::Loop);
        }
        match &s.k {
            S::Local(v, e) => {
                let mut r = self.list(e)?.into_iter();
                for l in v {
                    self.set(l, r.next().unwrap_or(Val::Nil))?;
                }
            }
            S::LocalFunc(l, e) => {
                let v = self.eval(e)?;
                self.set(l, v)?;
            }
            S::Assign(v, e) => {
                enum To<'a, 'b> {
                    Var(&'b Loc),
                    Slot(Val<'a>, Val<'a>),
                    Global,
                }
                let mut to = vec![];
                for x in v {
                    to.push(match &x.un().k {
                        X::Local(l) => To::Var(l),
                        X::Index(o, i) => To::Slot(self.eval(o)?, self.eval(i)?),
                        X::Name(o) => To::Slot(self.eval(o)?, self.field(x)),
                        X::Global(_) => To::Global,
                        _ => return Err("assignment".into()),
                    });
                }
                let mut r = self.list(e)?.into_iter();
                for t in to {
                    let x = r.next().unwrap_or(Val::Nil);
                    match t {
                        To::Var(l) => self.set(l, x)?,
                        To::Slot(o, i) => self.store(&o, &i, x)?,
                        To::Global => return Err("global assignment".into()),
                    }
                }
            }
            S::Compound(..) => return Err("compound assignment".into()),
            S::Expr(e) => {
                self.many(e)?;
            }
            S::Do(b) => return self.block(b),
            S::Return(l) => return Ok(Flow::Ret(self.list(l)?)),
            S::Break => return Ok(Flow::Break),
            S::If(c, a, b) => {
                if self.cond(c)? {
                    return self.block(a);
                }
                if let Some(b) = b {
                    return self.block(b);
                }
            }
            S::For(v, e, b) => return self.numeric(v, e, b),
            S::While(c, b) => {
                let mut n = 0;
                while self.cond(c)? {
                    match self.block(b)? {
                        Flow::Go => {}
                        Flow::Break => break,
                        f => return Ok(f),
                    }
                    n += 1;
                    if n > 100_000 {
                        return Err("endless loop".into());
                    }
                }
            }
            _ => return Err("statement".into()),
        }
        Ok(Flow::Go)
    }

    fn numeric(&mut self, v: &'a Loc, e: &'a [Ex], b: &'a [St]) -> Res<Flow<'a>> {
        let a = self.eval(&e[0])?;
        let z = self.eval(&e[1])?;
        if let Val::OpenLen = z {
            return self.close(b).map(|_| Flow::Go);
        }
        let step = if e.len() > 2 { self.eval(&e[2])? } else { Val::Num(1.0) };
        let (a, z, step) = match (a, z, step) {
            (Val::Num(a), Val::Num(z), Val::Num(s)) if s != 0.0 => (a, z, s),
            _ => return Err("loop over unknown numbers".into()),
        };
        // k = k .. register[i]   joins from the right, like the real operator
        if let [St { k: S::Assign(l, r), .. }] = b {
            if let ([l], [Ex { k: X::Bin("..", x, y), .. }]) = (&l[..], &r[..]) {
                if let (Some(k), true) = (l.local(), l.local() == x.local()) {
                    let mut parts = vec![self.eval(l)?];
                    let mut i = a;
                    while i <= z {
                        self.set(v, Val::Num(i))?;
                        parts.push(self.eval(y)?);
                        i += step;
                    }
                    let mut o = self.op(&parts.pop().unwrap())?;
                    while let Some(p) = parts.pop() {
                        let p = self.op(&p)?;
                        o = O::V(self.emit(K::Bin("..", p, o))?, 0);
                    }
                    self.set(k, Val::Sym(o))?;
                    return Ok(Flow::Go);
                }
            }
        }
        let mut i = a;
        while if step > 0.0 { i <= z } else { i >= z } {
            self.set(v, Val::Num(i))?;
            match self.block(b)? {
                Flow::Go => {}
                Flow::Break => break,
                f => return Ok(f),
            }
            i += step;
        }
        Ok(Flow::Go)
    }

    /// the loop that closes captured registers: the lowest one stands in a comparison
    fn close(&mut self, b: &'a [St]) -> Res<()> {
        let mut found = None;
        walk(b, &mut |n| {
            if let N::E(Ex { k: X::Bin(op, x, y), .. }) = n {
                let more = match *op {
                    ">=" => Some((y, 0)),
                    ">" => Some((y, 1)),
                    "<=" => Some((x, 0)),
                    "<" => Some((x, 1)),
                    _ => None,
                };
                if let Some((e, n)) = more {
                    found = Some((&**e, n));
                    return false;
                }
            }
            true
        });
        let (e, n) = found.ok_or("closing loop")?;
        match self.eval(e)? {
            Val::Num(r) => {
                self.emit(K::Close(r as i64 + n + 1))?;
                self.regs.clear();
                Ok(())
            }
            _ => Err("closing loop".into()),
        }
    }

    // ---- expressions
    fn field(&self, e: &Ex) -> Val<'a> {
        let e = e.un();
        let t = &self.src[e.sp.0..e.sp.1];
        let n = t.iter().rev().take_while(|c| c.is_ascii_alphanumeric() || **c == b'_').count();
        Val::Str(t[t.len() - n..].into())
    }

    fn cond(&mut self, e: &'a Ex) -> Res<bool> {
        match &e.k {
            X::Group(a) => return self.cond(a),
            X::Un("not", a) => return Ok(!self.cond(a)?),
            X::Bin("and", a, b) => return Ok(self.cond(a)? && self.cond(b)?),
            X::Bin("or", a, b) => return Ok(self.cond(a)? || self.cond(b)?),
            _ => {}
        }
        let v = self.eval(e)?;
        match v {
            Val::Sym(O::V(i, 1)) => {
                // first result of an iterator: a real for loop stops at nil
                let two = self.ev.iter().rev().any(|x| x.id == i && matches!(&x.k, K::Call(_, a) if a.len() == 2));
                if two {
                    let c = self.emit(K::Bin("==", O::V(i, 1), O::Nil))?;
                    return Ok(!self.branch(O::V(c, 0))?);
                }
                self.branch(O::V(i, 1))
            }
            Val::Sym(_) | Val::Param(_) => {
                let o = self.op(&v)?;
                self.branch(o)
            }
            v => Ok(truthy(&v)),
        }
    }

    fn eval(&mut self, e: &'a Ex) -> Res<Val<'a>> {
        Ok(match &e.k {
            X::Num => Val::Num(numeral(&self.src[e.sp.0..e.sp.1])?),
            X::Bool => Val::Bool(self.src[e.sp.0] == b't'),
            X::Nil => Val::Nil,
            X::Str => Val::Str(textof(&self.src[e.sp.0..e.sp.1])),
            X::Field(n) => Val::Str(n.as_bytes().into()),
            X::Local(l) => return self.var(l),
            X::Global(n) => Val::Lib(n.clone()),
            X::Group(a) => return self.eval(a),
            X::Func(f) => Val::Func(f),
            X::Dots | X::Call(..) => return Ok(self.many(e)?.into_iter().next().unwrap_or(Val::Nil)),
            X::Index(a, b) => {
                let a = self.eval(a)?;
                let b = self.eval(b)?;
                return self.index(&a, &b);
            }
            X::Name(a) => {
                let a = self.eval(a)?;
                let k = self.field(e);
                return self.index(&a, &k);
            }
            X::Table(l) => return self.table(l),
            X::IfElse(c, a, b) => {
                let x = if self.cond(c)? { a } else { b };
                return self.eval(x);
            }
            X::Un(op, a) => {
                let v = self.eval(a)?;
                match (*op, &v) {
                    ("-", Val::Num(n)) => Val::Num(-n),
                    ("not", v) if known(v) => Val::Bool(!truthy(v)),
                    ("#", Val::Open) => Val::OpenLen,
                    ("#", Val::Str(s)) => Val::Num(s.len() as f64),
                    ("#", Val::Tab(t)) => {
                        let t = t.borrow();
                        let mut n = 0;
                        while t.map.contains_key(&Key::N(n + 1)) {
                            n += 1;
                        }
                        Val::Num(n as f64)
                    }
                    (op, _) => {
                        let o = self.op(&v)?;
                        return self.sym(K::Un(if op == "not" { "not " } else { op }, o));
                    }
                }
            }
            X::Bin(op @ ("and" | "or"), a, b) => {
                let v = self.eval(a)?;
                let t = if known(&v) {
                    truthy(&v)
                } else {
                    let o = self.op(&v)?;
                    self.branch(o)?
                };
                return if t == (*op == "or") { Ok(v) } else { self.eval(b) };
            }
            X::Bin(op, a, b) => {
                let a = self.eval(a)?;
                let b = self.eval(b)?;
                return self.binary(op, a, b);
            }
        })
    }

    fn binary(&mut self, op: &'static str, a: Val<'a>, b: Val<'a>) -> Res<Val<'a>> {
        if matches!(a, Val::OpenLen) || matches!(b, Val::OpenLen) {
            return Ok(Val::OpenLen);
        }
        if known(&a) && known(&b) {
            if let "==" | "~=" = op {
                let same = match (&a, &b) {
                    (Val::Num(x), Val::Num(y)) => x == y,
                    (Val::Str(x), Val::Str(y)) => x == y,
                    (Val::Bool(x), Val::Bool(y)) => x == y,
                    (Val::Nil | Val::Unset, Val::Nil | Val::Unset) => true,
                    (Val::Tab(x), Val::Tab(y)) => Rc::ptr_eq(x, y),
                    _ => false,
                };
                return Ok(Val::Bool(same == (op == "==")));
            }
            if let (Val::Num(x), Val::Num(y)) = (&a, &b) {
                let (x, y) = (*x, *y);
                return Ok(match op {
                    "+" => Val::Num(x + y),
                    "-" => Val::Num(x - y),
                    "*" => Val::Num(x * y),
                    "/" => Val::Num(x / y),
                    "%" => Val::Num(x - (x / y).floor() * y),
                    "^" => Val::Num(x.powf(y)),
                    "//" => Val::Num((x / y).floor()),
                    "<" => Val::Bool(x < y),
                    "<=" => Val::Bool(x <= y),
                    ">" => Val::Bool(x > y),
                    ">=" => Val::Bool(x >= y),
                    _ => return Err(format!("operator {}", op)),
                });
            }
        }
        let x = self.op(&a)?;
        let y = self.op(&b)?;
        self.sym(K::Bin(op, x, y))
    }

    fn table(&mut self, l: &'a [(Option<Ex>, Ex)]) -> Res<Val<'a>> {
        let mut t = Tab::default();
        let mut n = 0;
        for (i, (k, v)) in l.iter().enumerate() {
            match k {
                Some(k) => {
                    let k = self.eval(k)?;
                    let v = self.eval(v)?;
                    t.map.insert(key(&k)?, v);
                }
                None => {
                    let vs = if i == l.len() - 1 { self.many(v)? } else { vec![self.eval(v)?] };
                    if let (Some(Val::Sym(O::V(id, 1))), true) = (vs.first(), n == 0 && vs.len() == NRES as usize) {
                        t.open = Some(*id);
                    }
                    for v in vs {
                        n += 1;
                        if truthy(&v) || matches!(v, Val::Bool(_)) {
                            t.map.insert(Key::N(n), v);
                        }
                    }
                }
            }
        }
        Ok(Val::Tab(Rc::new(RefCell::new(t))))
    }

    fn var(&mut self, l: &Loc) -> Res<Val<'a>> {
        let i = l.id as usize;
        if let Val::Unset = self.env[i] {
            let v = match self.init.get(&l.id).copied() {
                None => Val::Nil,
                Some((e, k, n)) => {
                    self.depth += 1;
                    if self.depth > 60 {
                        return Err("start-up code".into());
                    }
                    let on = std::mem::replace(&mut self.on, false);
                    let r = if k >= n && n > 0 { self.many(e).map(|v| v.into_iter().nth(k + 1 - n).unwrap_or(Val::Nil)) } else { self.eval(e) };
                    self.on = on;
                    self.depth -= 1;
                    r?
                }
            };
            self.env[i] = v;
        }
        Ok(self.env[i].clone())
    }

    fn index(&mut self, o: &Val<'a>, i: &Val<'a>) -> Res<Val<'a>> {
        match o {
            Val::Stack | Val::Ups => {
                let r = match i {
                    Val::Num(n) => *n as i64,
                    _ => return Err("unknown register".into()),
                };
                let stack = matches!(o, Val::Stack);
                if self.probe {
                    return Ok(if stack { Val::Cell(b'c', r) } else { Val::Cell(b'u', r) });
                }
                if stack {
                    Ok(Val::Sym(self.read(r)?))
                } else {
                    self.sym(K::Get(b'u', r + 1))
                }
            }
            Val::Env => {
                let k = self.op(i)?;
                self.sym(K::Getg(k))
            }
            Val::Tab(t) => {
                let k = key(i)?;
                let t = t.borrow();
                if let Some(v) = t.map.get(&k) {
                    return Ok(v.clone());
                }
                if let (Some(id), Key::N(n)) = (t.open, &k) {
                    if id < 0 && *n >= 0 {
                        return Ok(Val::Sym(O::Va(*n as i32 + 1)));
                    }
                    if id >= 0 && *n > 0 {
                        return Ok(Val::Sym(O::V(id, *n as i32)));
                    }
                }
                Ok(Val::Nil)
            }
            Val::Lib(n) => match i {
                Val::Str(s) => Ok(Val::Lib(format!("{}.{}", n, String::from_utf8_lossy(s)))),
                _ => Err("library".into()),
            },
            Val::Sym(_) | Val::Param(_) | Val::Str(_) => {
                let a = self.op(o)?;
                let b = self.op(i)?;
                self.sym(K::Idx(a, b))
            }
            _ => Err("index of an internal value".into()),
        }
    }

    fn store(&mut self, o: &Val<'a>, i: &Val<'a>, v: Val<'a>) -> Res<()> {
        match o {
            Val::Stack | Val::Ups => {
                let r = match i {
                    Val::Num(n) => *n as i64,
                    _ => return Err("unknown register".into()),
                };
                if matches!(o, Val::Stack) {
                    return self.write(r, &v);
                }
                let x = self.op(&v)?;
                self.emit(K::Set(b'u', r + 1, x))?;
            }
            Val::Env => {
                let k = self.op(i)?;
                let x = self.op(&v)?;
                self.emit(K::Setg(k, x))?;
            }
            Val::Open => {}
            Val::Tab(t) => {
                let k = key(i)?;
                let mut t = t.borrow_mut();
                if matches!(v, Val::Nil) {
                    t.map.remove(&k);
                } else {
                    t.map.insert(k, v);
                }
            }
            Val::Sym(_) | Val::Param(_) => {
                let a = self.op(o)?;
                let b = self.op(i)?;
                let x = self.op(&v)?;
                self.emit(K::Setidx(a, b, x))?;
            }
            _ => return Err("write to an internal value".into()),
        }
        Ok(())
    }

    /// all values of an expression
    fn many(&mut self, e: &'a Ex) -> Res<Vec<Val<'a>>> {
        match &e.k {
            X::Dots => Ok(self.args.last().cloned().unwrap_or_default()),
            X::Call(f, a) => {
                let g = self.eval(f)?;
                let a = self.list(a)?;
                self.call(g, a)
            }
            _ => Ok(vec![self.eval(e)?]),
        }
    }

    fn invoke(&mut self, f: &'a Func, args: Vec<Val<'a>>) -> Res<Flow<'a>> {
        self.depth += 1;
        if self.depth > 60 {
            return Err("calls nested too deeply".into());
        }
        let mut a = args.into_iter();
        for p in &f.params {
            self.env[p.id as usize] = a.next().unwrap_or(Val::Nil);
        }
        self.args.push(a.collect());
        let r = self.block(&f.body)?;
        if !matches!(r, Flow::Loop) {
            self.args.pop();
        }
        self.depth -= 1;
        Ok(r)
    }

    fn call(&mut self, f: Val<'a>, a: Vec<Val<'a>>) -> Res<Vec<Val<'a>>> {
        match f {
            Val::Func(f) if self.on && std::ptr::eq(f, self.wrap) => {
                let t = match a.first() {
                    Some(Val::Tab(t)) => t.clone(),
                    _ => return Err("function table".into()),
                };
                let caps = self.captures(a.get(1))?;
                let n = match self.protos.iter().position(|p| Rc::ptr_eq(p, &t)) {
                    Some(n) => n,
                    None => {
                        self.protos.push(t);
                        self.protos.len() - 1
                    }
                };
                Ok(vec![self.sym(K::Clos(n as u32 + 1, caps))?])
            }
            Val::Func(f) => match self.invoke(f, a)? {
                Flow::Ret(v) => Ok(v),
                Flow::Go => Ok(vec![]),
                Flow::Loop => Err(LOOP.into()),
                Flow::Break => Err("break".into()),
            },
            Val::Sym(_) | Val::Param(_) | Val::Str(_) => {
                let g = self.op(&f)?;
                let l = a.iter().map(|x| self.op(x)).collect::<Res<Vec<O>>>()?;
                let id = self.emit(K::Call(g, l))?;
                Ok((1..=NRES).map(|i| Val::Sym(O::V(id, i))).collect())
            }
            Val::Lib(n) => self.library(&n, a),
            _ => Err("call of an internal value".into()),
        }
    }

    /// what a new closure captures: ask its variable table where every entry lives
    fn captures(&mut self, t: Option<&Val<'a>>) -> Res<Vec<O>> {
        let m = match t {
            Some(Val::Tab(t)) => t.borrow().meta.clone(),
            _ => return Ok(vec![]),
        };
        let get = match m {
            Some(Val::Tab(m)) => m.borrow().map.get(&Key::S(b"__index"[..].into())).cloned(),
            _ => return Ok(vec![]),
        };
        let f = match get {
            Some(Val::Func(f)) => f,
            _ => return Err("captured variables".into()),
        };
        let mut r = vec![];
        self.probe = true;
        while let Ok(Flow::Ret(v)) = self.invoke(f, vec![Val::Nil, Val::Num(r.len() as f64)]) {
            r.push(match v.first() {
                Some(Val::Cell(b'c', n)) => O::Cell(b'c', 10001 + n),
                Some(Val::Cell(_, n)) => O::Cell(b'u', n + 1),
                _ => break,
            });
            if r.len() > 300 {
                break;
            }
        }
        self.probe = false;
        self.depth = 0;
        self.args.truncate(1);
        Ok(r)
    }

    fn library(&mut self, n: &str, a: Vec<Val<'a>>) -> Res<Vec<Val<'a>>> {
        let num = |i: usize| match a.get(i) {
            Some(Val::Num(n)) => Ok(*n as i64),
            _ => Err(format!("argument of {}", n)),
        };
        Ok(match n {
            "select" => match a.first() {
                Some(Val::Str(s)) if &s[..] == b"#" => vec![Val::Num(a.len() as f64 - 1.0)],
                _ => a[(num(0)? as usize).min(a.len())..].to_vec(),
            },
            "unpack" | "table.unpack" => {
                let from = if a.len() > 1 { num(1)? } else { 1 };
                let to = if a.len() > 2 { num(2)? } else { return Err("unpack without an end".into()) };
                if to - from > 10_000 {
                    return Err("unpack".into());
                }
                let mut r = vec![];
                for i in from..=to {
                    r.push(self.index(&a[0], &Val::Num(i as f64))?);
                }
                r
            }
            "table.insert" if a.len() == 2 => {
                let t = a[0].clone();
                match &t {
                    Val::Sym(o) => {
                        // position: count what went into this register's table so far
                        let id = if let O::V(i, _) = o { *i } else { 0 };
                        let reg = self.ev.iter().find_map(|e| match e.k {
                            K::Get(b'r', r) if e.id == id => Some(r - 1),
                            _ => None,
                        });
                        let reg = reg.ok_or("table of a list")?;
                        let m = Rc::make_mut(&mut self.items);
                        let c = m.entry(reg).or_insert(0);
                        *c += 1;
                        let c = *c;
                        self.store(&t, &Val::Num(c as f64), a[1].clone())?;
                    }
                    Val::Open => {}
                    Val::Tab(x) => {
                        let mut x = x.borrow_mut();
                        let mut n = 1;
                        while x.map.contains_key(&Key::N(n)) {
                            n += 1;
                        }
                        x.map.insert(Key::N(n), a[1].clone());
                    }
                    _ => return Err("table.insert".into()),
                }
                vec![]
            }
            "setmetatable" => {
                if let Some(Val::Tab(t)) = a.first() {
                    t.borrow_mut().meta = a.get(1).cloned();
                }
                a.into_iter().take(1).collect()
            }
            "pcall" => match a.first() {
                // the machine can run inside a protected call
                Some(Val::Func(f)) => match self.invoke(f, a[1..].to_vec())? {
                    Flow::Ret(v) => std::iter::once(Val::Bool(true)).chain(v).collect(),
                    Flow::Loop => return Err(LOOP.into()),
                    _ => vec![Val::Bool(true)],
                },
                _ => return Err("pcall".into()),
            },
            "getfenv" => vec![Val::Env],
            "math.floor" => match a.first() {
                Some(Val::Num(n)) => vec![Val::Num(n.floor())],
                _ => return Err("math.floor".into()),
            },
            _ => return Err(format!("library function {}", n)),
        })
    }
}

/// the same test twice in a row: the second one already has its answer
fn thread(code: &mut OMap<Runs>) {
    // registers and constants of a block that only compares
    /// (what is tested, where each answer leads, what each answer stores)
    type Test = (String, [i64; 2], [String; 2]);
    fn test(rs: &Runs) -> Option<Test> {
        if rs.len() != 2 {
            return None;
        }
        let mut key = None;
        let mut to = [0; 2];
        let mut sets = [String::new(), String::new()];
        for r in rs {
            let (d, t) = match (&r.dec[..], &r.x) {
                ([d], Exit::Next(t)) => (*d, *t),
                _ => return None,
            };
            let mut names: HashMap<Id, String> = HashMap::new();
            let mut k = String::new();
            for e in &r.ev {
                let name = |o: &O, names: &HashMap<Id, String>| match o {
                    O::V(i, 0) => names.get(i).cloned(),
                    o if o.is_const() => Some(format!("{:?}", o)),
                    _ => None,
                };
                match &e.k {
                    K::Get(b'r', r) => {
                        names.insert(e.id, format!("r{}", r));
                    }
                    K::Bin(op, a, b) if crate::expr::is_cmp(op) => {
                        let n = format!("({} {} {})", name(a, &names)?, op, name(b, &names)?);
                        names.insert(e.id, n);
                    }
                    K::Br(o, _) => k = name(o, &names)?,
                    K::Set(b'r', r, o) => {
                        let v = name(o, &names)?;
                        sets[d as usize] += &format!("{}={};", r, v);
                    }
                    _ => return None,
                }
            }
            if key.get_or_insert(k.clone()) != &k {
                return None;
            }
            to[d as usize] = t;
        }
        key.map(|k| (k, to, sets))
    }
    let tests: HashMap<i64, Test> = code.order.iter().filter_map(|k| test(code.at(*k)).map(|t| (*k, t))).collect();
    if tests.is_empty() {
        return;
    }
    let empty = |code: &OMap<Runs>, x: i64| match code.get(x).map(|r| &r[..]) {
        Some([Run { ev, x: Exit::Next(t), .. }]) if ev.is_empty() => Some(*t),
        _ => None,
    };
    for pc in code.keys() {
        if let Some((k, _, sets)) = tests.get(&pc) {
            for i in 0..2 {
                let (d, mut t) = match &code.at(pc)[i] {
                    Run { dec, x: Exit::Next(t), .. } => (dec[0], *t),
                    _ => continue,
                };
                let first = t;
                let mut best = t;
                for _ in 0..200 {
                    if let Some(n) = empty(code, t) {
                        t = n;
                    } else if let Some((_, to, _)) = tests.get(&t).filter(|x| x.0 == *k && t != pc && x.2[d as usize] == sets[d as usize]) {
                        t = to[d as usize];
                        best = t;
                    } else {
                        break;
                    }
                }
                if best != first {
                    code.at_mut(pc)[i].x = Exit::Next(best);
                }
            }
        }
    }
    // drop what is no longer reached
    let mut seen = HashSet::new();
    let mut st = vec![code.order[0]];
    while let Some(x) = st.pop() {
        if code.has(x) && seen.insert(x) {
            st.extend(code.at(x).iter().flat_map(|r| r.x.targets()));
        }
    }
    code.map.retain(|k, _| seen.contains(k));
    code.order.retain(|k| seen.contains(k));
}

impl<'a> Tab<'a> {
    pub fn put(&mut self, k: &Val<'a>, v: Val<'a>) -> Res<()> {
        self.map.insert(key(k)?, v);
        Ok(())
    }
}
