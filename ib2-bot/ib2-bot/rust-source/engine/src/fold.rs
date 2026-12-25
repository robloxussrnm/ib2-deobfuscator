//! string decryption that is written into the script: run those pieces here and keep only their result
use crate::ir::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

const NRES: i32 = 8;
/// work limits: for one piece and for the whole script
const PIECE: u64 = 20_000_000;
const TOTAL: u64 = 1_500_000_000;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    N(u64),
    S(Bytes),
    B(bool),
}

#[derive(Clone)]
enum V {
    Unk,
    Nil,
    Bool(bool),
    Num(f64),
    Str(Bytes),
    Tab(Rc<RefCell<HashMap<Key, V>>>),
    Lib(Rc<str>),
    /// function and what it captured
    Clos(u32, Rc<Vec<V>>),
}

/// not computable here
struct Stop;
type R<T> = Result<T, Stop>;

fn key(v: &V) -> R<Key> {
    Ok(match v {
        V::Num(n) => Key::N((*n + 0.0).to_bits()),
        V::Str(s) => Key::S(s.clone()),
        V::Bool(b) => Key::B(*b),
        _ => return Err(Stop),
    })
}

fn truthy(v: &V) -> R<bool> {
    match v {
        V::Unk => Err(Stop),
        V::Nil | V::Bool(false) => Ok(false),
        _ => Ok(true),
    }
}

fn num(v: Option<&V>) -> R<f64> {
    match v {
        Some(V::Num(n)) => Ok(*n),
        Some(V::Str(s)) => std::str::from_utf8(s).ok().and_then(|s| s.trim().parse().ok()).ok_or(Stop),
        _ => Err(Stop),
    }
}

fn text(v: Option<&V>) -> R<Bytes> {
    match v {
        Some(V::Str(s)) => Ok(s.clone()),
        Some(V::Num(n)) if *n == n.trunc() && n.abs() < 1e15 => Ok(format!("{}", n).into_bytes().into()),
        _ => Err(Stop),
    }
}

/// a string that nobody types: encrypted data
fn odd(s: &[u8]) -> bool {
    s.iter().any(|c| (*c < 32 && !matches!(c, 9 | 10 | 13)) || *c == 127) || std::str::from_utf8(s).is_err()
}

fn same(a: &V, b: &V) -> bool {
    match (a, b) {
        (V::Lib(x), V::Lib(y)) => x == y,
        (V::Clos(x, a), V::Clos(y, b)) => x == y && a.is_empty() && b.is_empty(),
        _ => false,
    }
}

fn strs(k: &K, f: &mut dyn FnMut(&Bytes)) {
    crate::flow::each_op(k, &mut |o| {
        if let O::Str(s) = o {
            f(s)
        }
    });
}

/// one instruction; values are numbered by their place, so all its paths fit together
type Step = Vec<Run>;

struct Fold<'a> {
    ps: &'a [Proto],
    at: HashMap<u32, usize>,
    code: Vec<HashMap<i64, Step>>,
    size: Vec<usize>,
    libs: HashSet<&'static str>,
    /// what captured variables hold, when they always hold the same function
    ups: HashMap<(u32, i64), V>,
    steps: u64,
    limit: u64,
    /// something was really computed: a call of a function of the script or a loop
    work: bool,
    /// encrypted data or a decoder took part
    raw: bool,
    open: Option<(i64, usize)>,
    /// functions with encrypted data in them, or that put text together from character codes
    odd: HashSet<u32>,
    vals: Vec<Vec<V>>,
    /// what the running function captured
    mine: Rc<Vec<V>>,
    /// captured variables that somebody assigns, and shared registers that change while they are shared
    writes: HashSet<(u32, i64)>,
    poison: Vec<HashSet<i64>>,
}

/// registers; the flag says whether the piece itself wrote it
type Regs = Vec<(V, bool)>;
type Known = HashMap<i64, V>;

struct Region {
    /// where to go on
    to: i64,
    set: BTreeMap<i64, O>,
    path: Vec<i64>,
    /// first register and number of values when the last call gives all its results to the next instruction
    open: Option<(i64, usize)>,
}

fn compiled(p: &Proto) -> (HashMap<i64, Step>, usize) {
    let mut top = p.base + p.n + 1;
    let code = p
        .code
        .iter()
        .map(|(pc, rs)| {
            let l = rs
                .iter()
                .map(|r| {
                    let pos: HashMap<Id, Id> = r.ev.iter().enumerate().map(|(i, e)| (e.id, i as Id)).collect();
                    let mut f = |o: &O| match o {
                        O::V(i, n) => O::V(*pos.get(i).unwrap_or(&-1), *n),
                        o => o.clone(),
                    };
                    let ev = r.ev.iter().map(|e| Ev { id: e.id, k: crate::flow::map_ops(&e.k, &mut f) }).collect::<Vec<_>>();
                    for e in &ev {
                        if let K::Get(b'r', x) | K::Set(b'r', x, _) = &e.k {
                            top = top.max(*x + 1);
                        }
                    }
                    let x = match &r.x {
                        Exit::Ret(l) => Exit::Ret(l.iter().map(&mut f).collect()),
                        x => x.clone(),
                    };
                    Run { dec: r.dec.clone(), ev, x }
                })
                .collect();
            (*pc, l)
        })
        .collect();
    (code, top as usize)
}

fn value(o: &O, vals: &[Vec<V>]) -> R<V> {
    Ok(match o {
        O::V(i, n) => vals.get(*i as usize).ok_or(Stop)?.get((*n - 1).max(0) as usize).cloned().unwrap_or(V::Nil),
        O::Nil => V::Nil,
        O::Bool(b) => V::Bool(*b),
        O::Num(n) => V::Num(n.val().ok_or(Stop)?),
        O::Str(s) => V::Str(s.clone()),
        _ => return Err(Stop),
    })
}

fn values(l: &[O], vals: &[Vec<V>]) -> R<Vec<V>> {
    let mut a = l.iter().map(|o| value(o, vals)).collect::<R<Vec<V>>>()?;
    // all results of another call
    if let (true, Some(O::V(i, NRES))) = (l.len() >= NRES as usize, l.last()) {
        if l[l.len() - NRES as usize] == O::V(*i, 1) {
            let have = vals.get(*i as usize).map_or(0, |x| x.len());
            if have > NRES as usize {
                return Err(Stop);
            }
            a.truncate(l.len() - NRES as usize + have);
        }
    }
    Ok(a)
}

impl<'a> Fold<'a> {
    fn run(&mut self, p: usize, pc: i64, regs: &mut Regs, depth: u32) -> R<Result<i64, Vec<V>>> {
        let mut vals = std::mem::take(&mut self.vals);
        vals.clear();
        let r = self.run1(p, pc, regs, depth, &mut vals);
        self.vals = vals;
        r
    }

    fn run1(&mut self, p: usize, pc: i64, regs: &mut Regs, depth: u32, vals: &mut Vec<Vec<V>>) -> R<Result<i64, Vec<V>>> {
        // the steps stay alive while this function changes only counters
        let step: *const Step = self.code[p].get(&pc).ok_or(Stop)?;
        let rs: &Step = unsafe { &*step };
        let mut r = &rs[0];
        let open = self.open.take();
        // arguments that are all results of the instruction before
        let cut = |l: &'_ [O], ev: &[Ev]| -> usize {
            let k = NRES as usize;
            if let (Some((f, n)), true) = (open, l.len() >= k) {
                let at = |o: &O| if let O::V(i, 0) = o { ev.get(*i as usize).and_then(|e| if let K::Get(b'r', x) = e.k { Some(x) } else { None }) } else { None };
                if l[l.len() - k..].iter().enumerate().all(|(i, o)| at(o) == Some(f + i as i64)) {
                    return l.len() - k + n.min(k);
                }
            }
            l.len()
        };
        let mut decs = 0;
        let mut i = 0;
        while i < r.ev.len() {
            self.steps += 1;
            if self.steps > self.limit {
                return Err(Stop);
            }
            let one = |v: V| vec![v];
            let op = |o: &O| value(o, vals);
            let out = match &r.ev[i].k {
                K::Get(b'r', x) => one(regs[*x as usize].0.clone()),
                K::Set(b'r', x, o) => {
                    regs[*x as usize] = (op(o)?, true);
                    vec![]
                }
                K::Get(b'u', n) => one(self.up(p, *n)),
                K::Getg(O::Str(s)) => {
                    let n = crate::expr::latin(s);
                    if !self.libs.contains(n.as_str()) {
                        return Err(Stop);
                    }
                    one(V::Lib(n.into()))
                }
                K::Idx(a, b) => match (op(a)?, op(b)?) {
                    (V::Tab(t), k) => one(t.borrow().get(&key(&k)?).cloned().unwrap_or(V::Nil)),
                    (V::Lib(n), V::Str(s)) if matches!(&*n, "string" | "table" | "math" | "bit32" | "bit") => one(V::Lib(format!("{}.{}", n, crate::expr::latin(&s)).into())),
                    (V::Str(_), V::Str(s)) => one(V::Lib(format!("string.{}", crate::expr::latin(&s)).into())),
                    _ => return Err(Stop),
                },
                K::Setidx(a, b, c) => match op(a)? {
                    V::Tab(t) => {
                        let (k, v) = (key(&op(b)?)?, op(c)?);
                        match v {
                            V::Unk => return Err(Stop),
                            V::Nil => t.borrow_mut().remove(&k),
                            v => t.borrow_mut().insert(k, v),
                        };
                        vec![]
                    }
                    _ => return Err(Stop),
                },
                K::Tab(l, h) if l.is_empty() && h.is_empty() => one(V::Tab(Default::default())),
                K::Bin(o, a, b) => one(binary(o, &op(a)?, &op(b)?)?),
                K::Un(o, a) => {
                    let a = op(a)?;
                    one(match (*o, &a) {
                        ("not ", a) => V::Bool(!truthy(a)?),
                        ("-", a) => V::Num(-num(Some(a))?),
                        ("#", V::Str(s)) => V::Num(s.len() as f64),
                        ("#", V::Tab(t)) => {
                            let t = t.borrow();
                            let mut n = 0u64;
                            while t.contains_key(&Key::N(((n + 1) as f64).to_bits())) {
                                n += 1;
                            }
                            V::Num(n as f64)
                        }
                        _ => return Err(Stop),
                    })
                }
                K::Clos(q, c) => {
                    let mut l = vec![];
                    for (j, o) in c.iter().enumerate() {
                        l.push(match o {
                            _ if self.writes.contains(&(*q, j as i64 + 1)) => V::Unk,
                            O::Cell(b'c', x) if !self.poison[p].contains(&(x - 10000)) => regs[(x - 10000) as usize].0.clone(),
                            O::Cell(b'u', n) => self.up(p, *n),
                            _ => V::Unk,
                        });
                    }
                    one(V::Clos(*q, Rc::new(l)))
                }
                K::Call(f, a) => {
                    let f = op(f)?;
                    let a = values(&a[..cut(a, &r.ev)], vals)?;
                    if a.iter().any(|x| matches!(x, V::Unk)) {
                        return Err(Stop);
                    }
                    match f {
                        V::Lib(n) => {
                            if depth == 0 && matches!(&*n, "string.char" | "string.reverse") {
                                self.work = true;
                                self.raw = true;
                            }
                            self.library(&n, &a, depth)?
                        }
                        V::Clos(q, c) => {
                            self.work = true;
                            self.raw |= self.odd.contains(&q);
                            self.call(q, &c, a, depth + 1)?
                        }
                        _ => return Err(Stop),
                    }
                }
                K::Br(o, _) => {
                    let d = truthy(&op(o)?)?;
                    if r.dec[decs] != d {
                        let had = &r.dec[..decs];
                        r = rs.iter().find(|x| x.dec.len() > decs && x.dec[..decs] == *had && x.dec[decs] == d).ok_or(Stop)?;
                    }
                    decs += 1;
                    vec![]
                }
                _ => return Err(Stop),
            };
            vals.push(out);
            i += 1;
        }
        self.open = None;
        {
            // all results of a call are stored in a row
            for e in &r.ev {
                if let K::Set(b'r', x, O::V(id, NRES)) = &e.k {
                    if r.ev.iter().any(|q| q.k == K::Set(b'r', *x - NRES as i64 + 1, O::V(*id, 1))) {
                        self.open = Some((*x - NRES as i64 + 1, vals[*id as usize].len()));
                    }
                }
            }
        }
        match &r.x {
            Exit::Next(t) => Ok(Ok(*t)),
            Exit::Ret(l) => Ok(Err(values(&l[..cut(l, &r.ev)], vals)?)),
            _ => Err(Stop),
        }
    }

    fn up(&self, p: usize, n: i64) -> V {
        match self.mine.get(n as usize - 1) {
            Some(V::Unk) | None => self.ups.get(&(self.ps[p].id, n)).cloned().unwrap_or(V::Unk),
            Some(v) => v.clone(),
        }
    }

    fn call(&mut self, q: u32, c: &Rc<Vec<V>>, a: Vec<V>, depth: u32) -> R<Vec<V>> {
        let old = std::mem::replace(&mut self.mine, c.clone());
        let r = self.call1(q, a, depth);
        self.mine = old;
        r
    }

    fn call1(&mut self, q: u32, a: Vec<V>, depth: u32) -> R<Vec<V>> {
        if depth > 20 {
            return Err(Stop);
        }
        let i = *self.at.get(&q).ok_or(Stop)?;
        let (n, base) = (self.ps[i].n, self.ps[i].base);
        let mut regs: Regs = vec![(V::Unk, false); self.size[i]];
        let mut a = a.into_iter();
        for x in 0..n {
            regs[(base + x) as usize].0 = a.next().unwrap_or(V::Nil);
        }
        let mut pc = self.ps[i].entry;
        loop {
            match self.run(i, pc, &mut regs, depth)? {
                Ok(t) => pc = t,
                Err(v) => return Ok(v),
            }
        }
    }

    /// library functions that call back into the script, then the plain ones
    fn library(&mut self, n: &str, a: &[V], depth: u32) -> R<Vec<V>> {
        if n != "string.gsub" {
            return library(n, a);
        }
        let s = text(a.first())?;
        let p = text(a.get(1))?;
        let hex = |c: &u8| c.is_ascii_hexdigit();
        let any = |_: &u8| true;
        let (n, ok): (usize, &dyn Fn(&u8) -> bool) = match &p[..] {
            b"." => (1, &any),
            b".." => (2, &any),
            b"%x%x" => (2, &hex),
            _ => return Err(Stop),
        };
        if a.len() != 3 {
            return Err(Stop);
        }
        let (mut o, mut i, mut c) = (vec![], 0, 0);
        while i < s.len() {
            if i + n <= s.len() && s[i..i + n].iter().all(ok) {
                let m = V::Str(s[i..i + n].into());
                let r = match &a[2] {
                    V::Clos(q, c) => {
                        self.work = true;
                        self.call(*q, c, vec![m.clone()], depth + 1)?.into_iter().next().unwrap_or(V::Nil)
                    }
                    V::Tab(t) => t.borrow().get(&key(&m)?).cloned().unwrap_or(V::Nil),
                    _ => return Err(Stop),
                };
                o.extend(&text(Some(if matches!(r, V::Nil | V::Bool(false)) { &m } else { &r }))?[..]);
                i += n;
                c += 1;
            } else {
                o.push(s[i]);
                i += 1;
            }
        }
        Ok(vec![V::Str(o.into()), V::Num(c as f64)])
    }

    /// compute from this instruction on until only finished strings are left
    fn region(&mut self, p: usize, start: i64, known: &Known, live: &HashMap<i64, HashSet<i64>>, held: &HashMap<i64, HashSet<i64>>, inside: &HashMap<i64, HashSet<i64>>) -> Option<Region> {
        let mut regs: Regs = vec![(V::Unk, false); self.size[p]];
        for (r, v) in known {
            regs[*r as usize].0 = v.clone();
        }
        let mut seen: HashSet<i64> = HashSet::new();
        let mut path = vec![];
        let mut pc = start;
        let mut looped = false;
        let mut maybe: Option<Region> = None;
        self.work = false;
        self.raw = false;
        self.open = None;
        self.limit = (self.steps + PIECE).min(TOTAL);
        loop {
            if !seen.insert(pc) {
                looped = true;
            } else {
                path.push(pc);
                if path.len() > 1500 {
                    return maybe;
                }
                // finished? every register that is still needed holds plain text, nothing encrypted is left
                let around = inside.get(&pc).map_or(true, |l| inside.get(&start).map_or(l.is_empty(), |s| l.is_subset(s)));
                if around && self.raw && (looped || self.work) {
                    if let Some((set, clean, good)) = self.finished(p, &path, &regs, live.get(&pc)?) {
                        let g = Region { to: pc, set, path: path[..path.len() - 1].to_vec(), open: self.open };
                        if clean {
                            return Some(g);
                        }
                        // the text is there, but a copy of the encrypted one seems to be used later
                        if good && maybe.is_none() {
                            maybe = Some(g);
                        }
                    }
                }
                let shared = held.get(&pc);
                let mut raw = false;
                for e in self.code[p].get(&pc)?.iter().flat_map(|r| &r.ev) {
                    strs(&e.k, &mut |s| raw |= odd(s));
                    if let (K::Set(b'r', x, _), Some(h)) = (&e.k, shared) {
                        if h.contains(x) {
                            return maybe;
                        }
                    }
                }
                self.raw |= raw;
            }
            match self.run(p, pc, &mut regs, 0) {
                Ok(Ok(t)) => pc = t,
                _ => return maybe,
            }
        }
    }

    fn finished(&self, p: usize, path: &[i64], regs: &Regs, live: &HashSet<i64>) -> Option<(BTreeMap<i64, O>, bool, bool)> {
        let mut out = BTreeMap::new();
        let (mut clean, mut good) = (true, false);
        for r in live {
            let (v, mine) = regs.get(*r as usize)?;
            if !mine {
                continue;
            }
            let o = match v {
                V::Nil => O::Nil,
                V::Bool(b) => O::Bool(*b),
                V::Num(n) => crate::trace::number(*n),
                V::Str(s) => {
                    if odd(s) && self.input(p, path, s) {
                        clean = false;
                    } else {
                        good = true;
                    }
                    O::Str(s.clone())
                }
                _ => return None,
            };
            out.insert(*r, o);
        }
        Some((out, clean, good))
    }

    /// is this text still one of the encrypted ones?
    fn input(&self, p: usize, path: &[i64], s: &[u8]) -> bool {
        path.iter().any(|pc| {
            self.code[p][pc].iter().flat_map(|r| &r.ev).any(|e| {
                let mut h = false;
                strs(&e.k, &mut |x| h |= x[..] == *s);
                h
            })
        })
    }
}

fn binary(o: &str, a: &V, b: &V) -> R<V> {
    if let "==" | "~=" = o {
        let same = match (a, b) {
            (V::Unk, _) | (_, V::Unk) => return Err(Stop),
            (V::Nil, V::Nil) => true,
            (V::Bool(x), V::Bool(y)) => x == y,
            (V::Num(x), V::Num(y)) => x == y,
            (V::Str(x), V::Str(y)) => x == y,
            (V::Tab(x), V::Tab(y)) => Rc::ptr_eq(x, y),
            (V::Lib(_) | V::Clos(..), V::Lib(_) | V::Clos(..)) => return Err(Stop),
            _ => false,
        };
        return Ok(V::Bool(same == (o == "==")));
    }
    if o == ".." {
        return Ok(V::Str([&text(Some(a))?[..], &text(Some(b))?[..]].concat().into()));
    }
    if let (V::Str(x), V::Str(y), true) = (a, b, crate::expr::is_cmp(o)) {
        return Ok(V::Bool(match o {
            "<" => x < y,
            "<=" => x <= y,
            ">" => x > y,
            _ => x >= y,
        }));
    }
    let (x, y) = (num(Some(a))?, num(Some(b))?);
    Ok(match o {
        "+" => V::Num(x + y),
        "-" => V::Num(x - y),
        "*" => V::Num(x * y),
        "/" => V::Num(x / y),
        "%" => V::Num(x - (x / y).floor() * y),
        "^" => V::Num(x.powf(y)),
        "//" => V::Num((x / y).floor()),
        "<" => V::Bool(x < y),
        "<=" => V::Bool(x <= y),
        ">" => V::Bool(x > y),
        ">=" => V::Bool(x >= y),
        _ => return Err(Stop),
    })
}

fn library(n: &str, a: &[V]) -> R<Vec<V>> {
    let range = |i: f64, j: f64, len: usize| {
        let l = len as f64;
        let i = if i < 0.0 { (l + i + 1.0).max(1.0) } else { i.max(1.0) };
        let j = if j < 0.0 { l + j + 1.0 } else { j.min(l) };
        if i > j {
            0..0
        } else {
            i as usize - 1..j as usize
        }
    };
    let opt = |i: usize, d: f64| if matches!(a.get(i), None | Some(V::Nil)) { Ok(d) } else { num(a.get(i)) };
    let bits = |i: usize| num(a.get(i)).map(|n| (n.rem_euclid(4294967296.0)) as u32);
    Ok(vec![match n {
        "string.char" => {
            let mut s = vec![];
            for i in 0..a.len() {
                let c = num(a.get(i))?;
                if !(0.0..256.0).contains(&c) {
                    return Err(Stop);
                }
                s.push(c as u8);
            }
            V::Str(s.into())
        }
        "string.byte" => {
            let s = text(a.first())?;
            let i = opt(1, 1.0)?;
            return Ok(s[range(i, opt(2, i)?, s.len())].iter().map(|c| V::Num(*c as f64)).collect());
        }
        "string.sub" => {
            let s = text(a.first())?;
            V::Str(s[range(num(a.get(1))?, opt(2, -1.0)?, s.len())].into())
        }
        "string.len" => V::Num(text(a.first())?.len() as f64),
        "string.reverse" => V::Str(text(a.first())?.iter().rev().copied().collect::<Vec<u8>>().into()),
        "table.concat" => {
            let t = match a.first() {
                Some(V::Tab(t)) => t.borrow(),
                _ => return Err(Stop),
            };
            let sep = if a.len() > 1 { text(a.get(1))? } else { b""[..].into() };
            let mut o = vec![];
            let mut n = 1.0f64;
            while let Some(v) = t.get(&Key::N(n.to_bits())) {
                if n > 1.0 {
                    o.extend(&sep[..]);
                }
                o.extend(&text(Some(v))?[..]);
                n += 1.0;
            }
            if a.len() > 2 {
                return Err(Stop);
            }
            V::Str(o.into())
        }
        "table.insert" if a.len() == 2 => {
            if let V::Tab(t) = &a[0] {
                let mut t = t.borrow_mut();
                let mut n = 1.0f64;
                while t.contains_key(&Key::N(n.to_bits())) {
                    n += 1.0;
                }
                t.insert(Key::N(n.to_bits()), a[1].clone());
                return Ok(vec![]);
            }
            return Err(Stop);
        }
        "unpack" | "table.unpack" => {
            if let (Some(V::Tab(t)), 1) = (a.first(), a.len()) {
                let t = t.borrow();
                let mut r = vec![];
                while let Some(v) = t.get(&Key::N((r.len() as f64 + 1.0).to_bits())) {
                    r.push(v.clone());
                }
                return Ok(r);
            }
            return Err(Stop);
        }
        "tonumber" if a.len() == 2 => {
            let s = text(a.first())?;
            let n = std::str::from_utf8(&s).ok().and_then(|s| i64::from_str_radix(s.trim(), num(a.get(1)).ok().filter(|b| (2.0..=36.0).contains(b))? as u32).ok());
            V::Num(n.ok_or(Stop)? as f64)
        }
        "math.floor" => V::Num(num(a.first())?.floor()),
        "math.abs" => V::Num(num(a.first())?.abs()),
        "bit32.bxor" | "bit.bxor" => V::Num((bits(0)? ^ bits(1)?) as f64),
        "bit32.band" | "bit.band" => V::Num((bits(0)? & bits(1)?) as f64),
        "bit32.bor" | "bit.bor" => V::Num((bits(0)? | bits(1)?) as f64),
        "tonumber" if a.len() == 1 => V::Num(num(a.first())?),
        "tostring" if a.len() == 1 => V::Str(text(a.first())?),
        _ => return Err(Stop),
    }])
}

/// registers whose value is really used after the start of every instruction. A copy that nobody uses does not count
fn live(p: &Proto, held: &HashMap<i64, HashSet<i64>>) -> HashMap<i64, HashSet<i64>> {
    let code: HashMap<i64, &Runs> = p.code.iter().map(|c| (c.0, &c.1)).collect();
    let mut pred: HashMap<i64, Vec<i64>> = HashMap::new();
    for (pc, rs) in &p.code {
        for t in rs.iter().flat_map(|r| r.x.targets()) {
            pred.entry(t).or_default().push(*pc);
        }
    }
    let mut l: HashMap<i64, HashSet<i64>> = p.code.iter().map(|c| (c.0, HashSet::new())).collect();
    let mut work: Vec<i64> = p.code.iter().map(|c| c.0).collect();
    let mut need: HashSet<Id> = HashSet::new();
    while let Some(pc) = work.pop() {
        let mut n: HashSet<i64> = HashSet::new();
        for r in code[&pc] {
            let mut now: HashSet<i64> = r.x.targets().iter().filter_map(|t| l.get(t)).flatten().copied().collect();
            need.clear();
            let mut set: HashSet<i64> = HashSet::new();
            let want = |o: &O, need: &mut HashSet<Id>| {
                if let O::V(i, _) = o {
                    need.insert(*i);
                }
            };
            if let Exit::Ret(x) = &r.x {
                x.iter().for_each(|o| want(o, &mut need));
            }
            for e in r.ev.iter().rev() {
                match &e.k {
                    K::Set(b'r', x, o) => {
                        // a closure that shares the register can read it later
                        let shared = held.get(&pc).is_some_and(|h| h.contains(x));
                        set.insert(*x);
                        if now.remove(x) || shared {
                            want(o, &mut need);
                        }
                    }
                    K::Get(b'r', x) => {
                        if need.contains(&e.id) {
                            now.insert(*x);
                        }
                    }
                    K::Get(..) | K::Tab(..) => {}
                    // local function f ... f() ... end: it shares the place where it is stored itself
                    K::Clos(_, c) => now.extend(caught(c).map(|x| x.1).filter(|x| !set.contains(x))),
                    k => crate::flow::each_op(k, &mut |o| want(o, &mut need)),
                }
            }
            n.extend(now);
        }
        if n.len() != l[&pc].len() {
            l.insert(pc, n);
            work.extend(pred.get(&pc).into_iter().flatten());
        }
    }
    l
}

/// the instruction takes all values from register r on, and now there are n of them
fn shorten(run: &mut Run, r: i64, n: usize) {
    let regs: HashMap<Id, i64> = run.ev.iter().filter_map(|e| if let K::Get(b'r', x) = e.k { Some((e.id, x)) } else { None }).collect();
    let at = |o: &O| if let O::V(i, 0) = o { regs.get(i).copied() } else { None };
    let cut = |l: &mut Vec<O>| {
        let k = NRES as usize;
        if l.len() >= k && l[l.len() - k..].iter().enumerate().all(|(i, o)| at(o) == Some(r + i as i64)) {
            l.truncate(l.len() - k + n.min(k));
        }
    };
    for e in &mut run.ev {
        if let K::Call(_, a) = &mut e.k {
            cut(a);
        }
    }
    if let Exit::Ret(l) = &mut run.x {
        cut(l);
    }
    let gone = |x: Option<i64>| x.map_or(false, |x| x >= r + n as i64 && x < r + NRES as i64);
    run.ev.retain(|e| !matches!(&e.k, K::Setidx(_, O::Num(_), v) if gone(at(v))));
}

/// the loops around every instruction, named by their heads
fn cycles(p: &Proto) -> HashMap<i64, HashSet<i64>> {
    let next: HashMap<i64, Vec<i64>> = p.code.iter().map(|c| (c.0, c.1.iter().flat_map(|r| r.x.targets()).collect())).collect();
    let mut pred: HashMap<i64, Vec<i64>> = HashMap::new();
    for (a, l) in &next {
        for b in l {
            pred.entry(*b).or_default().push(*a);
        }
    }
    let mut back = vec![];
    let mut state: HashMap<i64, bool> = HashMap::from([(p.entry, true)]);
    let mut st = vec![(p.entry, 0)];
    while let Some((n, i)) = st.pop() {
        match next.get(&n).and_then(|l| l.get(i)) {
            Some(t) => {
                st.push((n, i + 1));
                match state.get(t) {
                    None => {
                        state.insert(*t, true);
                        st.push((*t, 0));
                    }
                    Some(true) => back.push((n, *t)),
                    _ => {}
                }
            }
            None => {
                state.insert(n, false);
            }
        }
    }
    let mut r: HashMap<i64, HashSet<i64>> = p.code.iter().map(|c| (c.0, HashSet::new())).collect();
    for (tail, head) in back {
        let mut seen = HashSet::from([head]);
        let mut st = vec![tail];
        while let Some(x) = st.pop() {
            if seen.insert(x) {
                st.extend(pred.get(&x).into_iter().flatten());
            }
        }
        for x in seen {
            if let Some(s) = r.get_mut(&x) {
                s.insert(head);
            }
        }
    }
    r
}

/// captured variables that are assigned by the function that captures them
fn writers(ps: &[Proto]) -> HashSet<(u32, i64)> {
    let mut w = HashSet::new();
    loop {
        let n = w.len();
        for p in ps {
            for e in p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                match &e.k {
                    K::Set(b'u', i, _) => {
                        w.insert((p.id, *i));
                    }
                    K::Clos(q, c) => {
                        for (j, o) in c.iter().enumerate() {
                            if let O::Cell(b'u', i) = o {
                                if w.contains(&(*q, j as i64 + 1)) {
                                    w.insert((p.id, *i));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if w.len() == n {
            return w;
        }
    }
}

fn caught(c: &[O]) -> impl Iterator<Item = (usize, i64)> + '_ {
    c.iter().enumerate().filter_map(|(j, o)| if let O::Cell(b'c', x) = o { Some((j, x - 10000)) } else { None })
}

/// registers that a closure shares at the start of every instruction
fn held(p: &Proto) -> HashMap<i64, HashSet<i64>> {
    let code: HashMap<i64, &Runs> = p.code.iter().map(|c| (c.0, &c.1)).collect();
    if !p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev).any(|e| matches!(&e.k, K::Clos(_, c) if caught(c).next().is_some())) {
        return HashMap::new();
    }
    let mut at: HashMap<i64, HashSet<i64>> = HashMap::from([(p.entry, HashSet::new())]);
    let mut work = vec![p.entry];
    while let Some(pc) = work.pop() {
        for r in code.get(&pc).into_iter().flat_map(|r| r.iter()) {
            let mut h = at[&pc].clone();
            for e in &r.ev {
                match &e.k {
                    K::Clos(_, c) => h.extend(caught(c).map(|x| x.1)),
                    K::Close(b) => h.retain(|x| x < b),
                    _ => {}
                }
            }
            for t in r.x.targets() {
                match at.get_mut(&t) {
                    None => {
                        at.insert(t, h.clone());
                        work.push(t);
                    }
                    Some(o) => {
                        let n = o.len();
                        o.extend(&h);
                        if o.len() != n {
                            work.push(t);
                        }
                    }
                }
            }
        }
    }
    at
}

/// a shared register that is written while it is shared can hold anything
fn changing(p: &Proto, held: &HashMap<i64, HashSet<i64>>, writes: &HashSet<(u32, i64)>) -> HashSet<i64> {
    let mut poison: HashSet<i64> = HashSet::new();
    for (pc, rs) in &p.code {
        let mut h = held.get(pc).cloned().unwrap_or_default();
        for e in rs.iter().flat_map(|r| &r.ev) {
            match &e.k {
                K::Set(b'r', x, _) if h.contains(x) => {
                    poison.insert(*x);
                }
                K::Clos(q, c) => {
                    for (j, x) in caught(c) {
                        if writes.contains(&(*q, j as i64 + 1)) {
                            poison.insert(x);
                        }
                        h.insert(x);
                    }
                }
                _ => {}
            }
        }
    }
    poison
}

/// functions that registers hold for sure at the start of every instruction
fn functions(f: &mut Fold, i: usize, p: &Proto) -> HashMap<i64, Known> {
    let code: HashMap<i64, &Runs> = p.code.iter().map(|c| (c.0, &c.1)).collect();
    let poison = f.poison[i].clone();
    let writes = f.writes.clone();
    let mut at: HashMap<i64, Known> = HashMap::from([(p.entry, HashMap::new())]);
    let mut work = vec![p.entry];
    let mut sites: Vec<(u32, i64, Option<V>)> = vec![];
    let none: Rc<Vec<V>> = Default::default();
    let mut last = false;
    let mut rounds = 0;
    loop {
        while let Some(pc) = work.pop() {
            rounds += 1;
            for r in code.get(&pc).into_iter().flat_map(|r| r.iter()) {
                let mut k = at[&pc].clone();
                let mut vals: HashMap<Id, V> = HashMap::new();
                for e in &r.ev {
                    let get = |o: &O| if let O::V(i, 0) = o { vals.get(i).cloned() } else { None };
                    let v = match &e.k {
                        K::Get(b'r', x) => k.get(x).cloned(),
                        K::Get(b'u', n) => f.ups.get(&(p.id, *n)).cloned(),
                        K::Getg(O::Str(s)) => f.libs.get(crate::expr::latin(s).as_str()).map(|n| V::Lib((*n).into())),
                        K::Idx(a, O::Str(s)) => match get(a) {
                            Some(V::Lib(n)) if matches!(&*n, "string" | "table" | "math" | "bit32" | "bit") => Some(V::Lib(format!("{}.{}", n, crate::expr::latin(s)).into())),
                            _ => None,
                        },
                        K::Clos(q, c) => {
                            if last {
                                for (j, o) in c.iter().enumerate() {
                                    let v = match o {
                                        O::Cell(b'c', x) if !poison.contains(&(x - 10000)) => k.get(&(x - 10000)).cloned(),
                                        O::Cell(b'u', n) if !writes.contains(&(p.id, *n)) => f.ups.get(&(p.id, *n)).cloned(),
                                        _ => None,
                                    };
                                    sites.push((*q, j as i64 + 1, v));
                                }
                            }
                            Some(V::Clos(*q, none.clone()))
                        }
                        K::Set(b'r', x, o) => {
                            match get(o).filter(|_| !poison.contains(x)) {
                                Some(v) => k.insert(*x, v),
                                None => k.remove(x),
                            };
                            None
                        }
                        _ => None,
                    };
                    if let Some(v) = v {
                        vals.insert(e.id, v);
                    }
                }
                if last {
                    continue;
                }
                for t in r.x.targets() {
                    match at.get_mut(&t) {
                        None => {
                            at.insert(t, k.clone());
                            work.push(t);
                        }
                        Some(o) => {
                            let n = o.len();
                            o.retain(|x, v| k.get(x).map_or(false, |w| same(v, w)));
                            if o.len() != n {
                                work.push(t);
                            }
                        }
                    }
                }
            }
        }
        if last || rounds > 5_000_000 {
            break;
        }
        // now that all is settled: what do the closures capture?
        last = true;
        work = at.keys().copied().collect();
    }
    let mut seen: HashMap<(u32, i64), Option<V>> = HashMap::new();
    for (q, j, v) in sites {
        match seen.get_mut(&(q, j)) {
            None => {
                seen.insert((q, j), v);
            }
            Some(o) => {
                if !matches!((&o, &v), (Some(a), Some(b)) if same(a, b)) {
                    *o = None;
                }
            }
        }
    }
    f.ups.extend(seen.into_iter().filter_map(|(k, v)| v.map(|v| (k, v))));
    at
}

/// text can be encrypted more than once
pub fn strings(ps: &mut Vec<Proto>) {
    for _ in 0..6 {
        let any = round(ps);
        let less = unused(ps);
        if !any && !less {
            return;
        }
    }
}

fn round(ps: &mut [Proto]) -> bool {
    let mut touched: Vec<Vec<(i64, Region)>> = vec![];
    {
        let mut libs: HashSet<&'static str> = ["string", "table", "math", "bit32", "bit", "tonumber", "tostring", "unpack"].into_iter().collect();
        for e in ps.iter().flat_map(|p| &p.code).flat_map(|c| &c.1).flat_map(|r| &r.ev) {
            if let K::Setg(O::Str(s), _) = &e.k {
                libs.remove(crate::expr::latin(s).as_str());
            }
        }
        let ps: &[Proto] = ps;
        let mut odds = HashSet::new();
        let mut parts: HashMap<u32, (bool, bool, bool)> = HashMap::new();
        for p in ps {
            let (mut o, mut c, mut d) = (false, false, false);
            for e in p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                strs(&e.k, &mut |s| {
                    o |= odd(s);
                    c |= &s[..] == b"char";
                    d |= matches!(&s[..], b"byte" | b"sub" | b"gsub" | b"bxor" | b"tonumber" | b"reverse");
                });
            }
            parts.insert(p.id, (o, c, d));
        }
        for p in ps.iter().rev() {
            let mut a = parts[&p.id];
            for e in p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                if let K::Clos(q, _) = &e.k {
                    if let Some(b) = parts.get(q) {
                        a = (a.0 || b.0, a.1 || b.1, a.2 || b.2);
                    }
                }
            }
            parts.insert(p.id, a);
            if a.0 || a.1 && a.2 {
                odds.insert(p.id);
            }
        }
        let writes = writers(ps);
        let (code, size) = ps.iter().map(compiled).unzip();
        let at = ps.iter().enumerate().map(|(i, p)| (p.id, i)).collect();
        let helds: Vec<_> = ps.iter().map(held).collect();
        let poison = ps.iter().zip(&helds).map(|(p, h)| changing(p, h, &writes)).collect();
        let mut f = Fold { mine: Default::default(), writes, poison, ps, at, code, size, libs, ups: HashMap::new(), steps: 0, limit: 0, work: false, raw: false, open: None, odd: odds, vals: vec![] };
        for (i, p) in ps.iter().enumerate() {
            let mut out = vec![];
            let held = &helds[i];
            let known = functions(&mut f, i, p);
            // worth a try: encrypted data, a decoder, or character codes
            let mut hot = false;
            for e in p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                strs(&e.k, &mut |s| hot |= odd(s) || matches!(&s[..], b"char" | b"reverse"));
                hot |= matches!(&e.k, K::Clos(q, _) if f.odd.contains(q));
            }
            hot |= known.values().any(|k| k.values().any(|v| matches!(v, V::Clos(q, _) if f.odd.contains(q))));
            hot |= f.ups.iter().any(|(k, v)| k.0 == p.id && matches!(v, V::Clos(q, _) if f.odd.contains(q)));
            if hot {
                let live = live(p, held);
                let inside = cycles(p);
                let none = Known::new();
                let mut done: HashSet<i64> = HashSet::new();
                for (pc, _) in &p.code {
                    if done.contains(pc) || f.steps >= TOTAL {
                        continue;
                    }
                    if let Some(mut g) = f.region(i, *pc, known.get(pc).unwrap_or(&none), &live, held, &inside) {
                        // leave out what stands before the decryption
                        let mut start = *pc;
                        for next in g.path[1..].to_vec().into_iter().rev() {
                            if let Some(h) = f.region(i, next, known.get(&next).unwrap_or(&none), &live, held, &inside).filter(|h| h.to == g.to) {
                                start = next;
                                g = h;
                                break;
                            }
                        }
                        done.extend(g.path.iter().copied());
                        out.push((start, g));
                    }
                }
            }
            touched.push(out);
        }
    }
    let any = touched.iter().any(|l| !l.is_empty());
    let mut id = ps.iter().flat_map(|p| &p.code).flat_map(|c| &c.1).flat_map(|r| &r.ev).map(|e| e.id).max().unwrap_or(0);
    for (p, l) in ps.iter_mut().zip(touched) {
        let at: HashMap<i64, usize> = p.code.iter().enumerate().map(|(i, c)| (c.0, i)).collect();
        for (start, g) in l {
            if let (Some((r, n)), Some(c)) = (g.open, at.get(&g.to)) {
                p.code[*c].1.iter_mut().for_each(|run| shorten(run, r, n));
            }
            let ev = g
                .set
                .into_iter()
                .map(|(r, o)| {
                    id += 1;
                    Ev { id, k: K::Set(b'r', r, o) }
                })
                .collect();
            p.code[at[&start]].1 = vec![Run { dec: vec![], ev, x: Exit::Next(g.to) }];
        }
        // drop what is no longer reached
        let code: HashMap<i64, Vec<i64>> = p.code.iter().map(|c| (c.0, c.1.iter().flat_map(|r| r.x.targets()).collect())).collect();
        let mut seen = HashSet::new();
        let mut st = vec![p.entry];
        while let Some(x) = st.pop() {
            if seen.insert(x) {
                st.extend(code.get(&x).into_iter().flatten());
            }
        }
        p.code.retain(|c| seen.contains(&c.0));
    }
    any
}

/// captured variables that a function no longer uses, and decoders that nobody calls anymore
fn unused(ps: &mut Vec<Proto>) -> bool {
    let mut any = false;
    let mut order: Vec<usize> = (0..ps.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(ps[*i].id));
    let mut keep: HashMap<u32, Vec<bool>> = HashMap::new();
    // functions come after the ones that build them, so the last one goes first
    for i in order {
        let mut used: HashSet<i64> = HashSet::new();
        for e in ps[i].code.iter_mut().flat_map(|c| &mut c.1).flat_map(|r| &mut r.ev) {
            match &mut e.k {
                K::Get(b'u', n) | K::Set(b'u', n, _) => {
                    used.insert(*n);
                }
                K::Clos(q, c) => {
                    if let Some(k) = keep.get(q).filter(|k| k.len() == c.len()) {
                        let mut j = 0;
                        c.retain(|_| {
                            j += 1;
                            k[j - 1]
                        });
                    }
                    used.extend(c.iter().filter_map(|o| if let O::Cell(b'u', n) = o { Some(*n) } else { None }));
                }
                _ => {}
            }
        }
        let id = ps[i].id;
        let n = ps.iter().flat_map(|p| &p.code).flat_map(|c| &c.1).flat_map(|r| &r.ev).find_map(|e| if let K::Clos(q, c) = &e.k { (*q == id).then_some(c.len()) } else { None }).unwrap_or(0);
        if n == 0 {
            continue;
        }
        let k: Vec<bool> = (1..=n as i64).map(|x| used.contains(&x)).collect();
        if k.iter().any(|x| !x) {
            any = true;
            let mut to = HashMap::new();
            for (x, y) in k.iter().enumerate() {
                if *y {
                    to.insert(x as i64 + 1, to.len() as i64 + 1);
                }
            }
            for e in ps[i].code.iter_mut().flat_map(|c| &mut c.1).flat_map(|r| &mut r.ev) {
                match &mut e.k {
                    K::Get(b'u', n) | K::Set(b'u', n, _) => *n = to[n],
                    K::Clos(_, c) => {
                        for o in c.iter_mut() {
                            if let O::Cell(b'u', n) = o {
                                *n = to[n];
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        keep.insert(id, k);
    }
    any
}
