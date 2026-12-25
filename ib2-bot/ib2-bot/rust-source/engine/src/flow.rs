//! raw instruction traces -> clean ones: loops, known values, captured variables, dead writes
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

const CELL: i64 = 10000;

type Code = OMap<Runs>;
type Succ = HashMap<i64, Vec<i64>>;

fn succ_of(code: &Code, r: &Runs) -> Vec<i64> {
    let mut s = vec![];
    for q in r {
        for t in q.x.targets() {
            if code.has(t) && !s.contains(&t) {
                s.push(t);
            }
        }
    }
    s
}

#[derive(Clone, Copy, PartialEq)]
enum Vl {
    N(i64),
    B(bool),
}

fn truthy(v: Vl) -> bool {
    match v {
        Vl::N(n) => n != 0,
        Vl::B(b) => b,
    }
}

fn as_num(v: Vl) -> i64 {
    match v {
        Vl::N(n) => n,
        Vl::B(b) => b as i64,
    }
}

/// follow one path with given register values: Some(true) when it applies, None when that cannot be told
fn calc(run: &Run, regs: &[(i64, i64)]) -> Option<bool> {
    let mut env: HashMap<Id, Option<Vl>> = HashMap::new();
    let ev = |o: &O, env: &HashMap<Id, Option<Vl>>| -> Option<Vl> {
        match o {
            O::V(i, 0) => env.get(i).copied().flatten(),
            O::Num(n) => match n {
                Num::I(i) => Some(Vl::N(*i)),
                Num::F(f) if *f == f.floor() && f.abs() < 1e15 => Some(Vl::N(*f as i64)),
                _ => None,
            },
            O::Bool(b) => Some(Vl::B(*b)),
            _ => None,
        }
    };
    let mut n = 0;
    for e in &run.ev {
        let v = match &e.k {
            K::Get(b'r', r) => regs.iter().find(|x| x.0 == *r).map(|x| Vl::N(x.1)),
            K::Bin(op, a, b) => match (ev(a, &env), ev(b, &env)) {
                (Some(a), Some(b)) => {
                    let (x, y) = (as_num(a), as_num(b));
                    match *op {
                        "+" => Some(Vl::N(x + y)),
                        "-" => Some(Vl::N(x - y)),
                        "<" => Some(Vl::B(x < y)),
                        "<=" => Some(Vl::B(x <= y)),
                        ">" => Some(Vl::B(x > y)),
                        ">=" => Some(Vl::B(x >= y)),
                        "==" => Some(Vl::B(x == y)),
                        "~=" => Some(Vl::B(x != y)),
                        _ => None,
                    }
                }
                _ => None,
            },
            K::Un("not ", a) => ev(a, &env).map(|x| Vl::B(!truthy(x))),
            K::Br(a, _) => {
                let x = ev(a, &env)?;
                if truthy(x) != run.dec[n] {
                    return Some(false);
                }
                n += 1;
                continue;
            }
            _ => None,
        };
        env.insert(e.id, v);
    }
    Some(true)
}

/// registers that the tests of a path depend on; None: something else too
fn used(run: &Run, r: &mut BTreeSet<i64>) -> bool {
    let g: HashMap<Id, &Ev> = run.ev.iter().map(|e| (e.id, e)).collect();
    fn go(o: &O, g: &HashMap<Id, &Ev>, r: &mut BTreeSet<i64>) -> bool {
        if let O::V(i, _) = o {
            if let Some(e) = g.get(i) {
                return match &e.k {
                    K::Get(b'r', x) => {
                        r.insert(*x);
                        true
                    }
                    K::Bin(_, a, b) => go(a, g, r) & go(b, g, r),
                    K::Un(_, a) => go(a, g, r),
                    _ => false,
                };
            }
        }
        true
    }
    let mut ok = true;
    for e in &run.ev {
        if let K::Br(o, _) = &e.k {
            ok &= go(o, &g, r);
        }
    }
    ok
}

#[derive(Clone, Copy, PartialEq, Debug)]
struct Loop {
    step: bool,
    p: [i64; 3],
    body: i64,
    exit: i64,
}

/// is this instruction the head or the step of a numeric for?
fn numeric(rs: &Runs) -> Option<Loop> {
    if rs.len() < 3 {
        return None;
    }
    let mut t: BTreeSet<i64> = BTreeSet::new();
    for r in rs {
        match r.x {
            Exit::Next(a) => t.insert(a),
            _ => return None,
        };
    }
    let mut u = BTreeSet::new();
    let mut ok = true;
    for r in rs {
        ok &= used(r, &mut u);
    }
    if t.len() != 2 || !ok || u.len() < 2 || u.len() > 3 {
        return None;
    }
    let u: Vec<i64> = u.into_iter().collect();
    let perms: Vec<[i64; 3]> = if u.len() == 2 {
        vec![[u[0], u[1], u[0]], [u[1], u[0], u[1]]]
    } else {
        [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].iter().map(|p| [u[p[0]], u[p[1]], u[p[2]]]).collect()
    };
    for step in [true, false] {
        if step && u.len() == 2 {
            continue;
        }
        'p: for p in &perms {
            let mut got: [Option<i64>; 2] = [None, None];
            for i0 in [1, 2, 3, 5] {
                for lim in [1, 2, 3, 4] {
                    for st0 in [1i64, -1, 2, -2] {
                        let (mut i, mut st) = (i0, st0);
                        if u.len() == 2 {
                            st = st.abs();
                            i = st;
                        }
                        let v = [(p[2], st), (p[1], lim), (p[0], i)];
                        let j = if step { i + st } else { i };
                        let w = if st > 0 { j <= lim } else { j >= lim };
                        let mut h = None;
                        for r in rs {
                            if calc(r, &v) == Some(true) {
                                if h.is_some() {
                                    continue 'p;
                                }
                                h = r.x.targets().first().copied();
                            }
                        }
                        let h = match h {
                            Some(h) => h,
                            None => continue 'p,
                        };
                        let g = &mut got[w as usize];
                        if g.get_or_insert(h) != &h {
                            continue 'p;
                        }
                    }
                }
            }
            if let [Some(f), Some(t)] = got {
                if f != t {
                    return Some(Loop { step, p: *p, body: t, exit: f });
                }
            }
        }
    }
    None
}

fn chain(code: &Code, x: i64) -> Vec<i64> {
    // where a jump really ends: follow instructions that do nothing (or only store the filler numbers)
    let mut r = vec![x];
    let mut x = x;
    while r.len() < 60 {
        let c = match code.get(x) {
            Some(c) if c.len() == 1 => &c[0],
            _ => break,
        };
        let t = match c.x {
            Exit::Next(t) => t,
            _ => break,
        };
        if !c.ev.iter().all(|e| matches!(&e.k, K::Set(b'r', _, O::Num(_) | O::Nil))) {
            break;
        }
        x = t;
        if r.contains(&x) {
            break;
        }
        r.push(x);
    }
    r
}

fn meet(code: &Code, a: i64, b: i64) -> Option<i64> {
    if a == b {
        return Some(a);
    }
    let (ca, cb) = (chain(code, a), chain(code, b));
    if ca.contains(&b) {
        Some(a)
    } else if cb.contains(&a) {
        Some(b)
    } else {
        ca.iter().find(|x| cb.contains(x)).copied()
    }
}

fn retarget(code: &mut Code, pc: i64, from: i64, to: i64) {
    for r in code.at_mut(pc) {
        if r.x == Exit::Next(from) {
            r.x = Exit::Next(to);
        }
    }
}

fn next(ev: Vec<Ev>, t: i64) -> Runs {
    vec![Run { dec: vec![], ev, x: Exit::Next(t) }]
}

/// rebuild numeric and generic for loops out of the merged instructions
fn loops(code: &mut Code) -> HashSet<i64> {
    let mut top = code.map.values().flatten().flat_map(|r| r.ev.iter().map(|e| e.id)).max().unwrap_or(0);
    let mut lab = *code.order.iter().max().unwrap();
    let mut keep = HashSet::new();
    for pc in code.keys() {
        for run in code.at_mut(pc) {
            let g: HashMap<Id, i64> = run.ev.iter().filter_map(|e| if let K::Get(b'r', r) = e.k { Some((e.id, r)) } else { None }).collect();
            run.ev.retain(|e| !matches!(&e.k, K::Set(b'r', r, O::V(i, _)) if g.get(i) == Some(r)));
        }
    }
    let nums: Vec<(i64, Loop)> = code.keys().into_iter().filter_map(|pc| numeric(code.at(pc)).map(|n| (pc, n))).collect();
    for (pc, n) in &nums {
        if n.step {
            for (pc2, m) in &nums {
                if !m.step && m.body == n.body && m.exit != n.exit && m.p[..2] == n.p[..2] {
                    if let Some(x) = meet(code, n.exit, m.exit) {
                        retarget(code, *pc, n.exit, x);
                        retarget(code, *pc2, m.exit, x);
                    }
                }
            }
        }
    }
    let mut found: Vec<((i64, i64), Vec<(i64, Loop)>)> = vec![];
    for pc in code.keys() {
        if let Some(n) = numeric(code.at(pc)) {
            let k = (n.body, n.exit);
            match found.iter_mut().find(|x| x.0 == k) {
                Some(x) => x.1.push((pc, n)),
                None => found.push((k, vec![(pc, n)])),
            }
        }
    }
    for ((body, exit), l) in found {
        let steps: Vec<&(i64, Loop)> = l.iter().filter(|x| x.1.step).collect();
        if steps.len() != 1 {
            continue;
        }
        let [i, lim, st] = steps[0].1.p;
        let preps = l.iter().filter(|x| !x.1.step && x.1.p[..2] == [i, lim]).count();
        if preps == 0 || preps + 1 != l.len() {
            continue;
        }
        let (h, c) = (lab + 1, lab + 2);
        lab += 2;
        let mut copies: Option<Vec<i64>> = None;
        let mut parts: Vec<(i64, bool, Vec<Ev>)> = vec![];
        let mut fine = true;
        for (pc, n) in &l {
            let run = code.at(*pc).iter().find(|r| r.x == Exit::Next(body)).unwrap();
            let g: HashMap<Id, &Ev> = run.ev.iter().map(|e| (e.id, e)).collect();
            let (mut evs, mut cp) = (vec![], vec![]);
            for e in &run.ev {
                if let K::Br(..) = e.k {
                    continue;
                }
                if let K::Set(b'r', r, O::V(v, 0)) = &e.k {
                    if let Some(q) = g.get(v) {
                        let hit = if n.step { matches!(q.k, K::Bin("+", ..)) } else { q.k == K::Get(b'r', i) };
                        if hit && *r != i && *r != st {
                            cp.push(*r);
                            continue;
                        }
                    }
                }
                evs.push(e.clone());
            }
            match &copies {
                None => copies = Some(cp),
                Some(q) => {
                    let (mut a, mut b) = (q.clone(), cp);
                    a.sort();
                    b.sort();
                    if a != b {
                        fine = false;
                        break;
                    }
                }
            }
            parts.push((*pc, n.step, evs));
        }
        if !fine {
            continue;
        }
        for (pc, step, mut evs) in parts {
            if step {
                // the addition stays alone, so that the loop is recognised
                lab += 1;
                let s = lab;
                keep.insert(s);
                let (a, b, c) = (top + 1, top + 2, top + 3);
                top += 4;
                code.insert(
                    s,
                    next(
                        vec![
                            Ev { id: a, k: K::Get(b'r', i) },
                            Ev { id: b, k: K::Get(b'r', st) },
                            Ev { id: c, k: K::Bin("+", O::V(a, 0), O::V(b, 0)) },
                            Ev { id: top, k: K::Set(b'r', i, O::V(c, 0)) },
                        ],
                        h,
                    ),
                );
                evs.retain(|e| !matches!(e.k, K::Set(b'r', r, _) if r == i));
                code.insert(pc, next(evs, s));
            } else {
                code.insert(pc, next(evs, h));
            }
        }
        code.insert(h, vec![Run { dec: vec![], ev: vec![], x: Exit::For([i, lim, st], c, exit) }]);
        let mut ev = vec![];
        for r in copies.unwrap_or_default() {
            top += 2;
            ev.push(Ev { id: top - 1, k: K::Get(b'r', i) });
            ev.push(Ev { id: top, k: K::Set(b'r', r, O::V(top - 1, 0)) });
        }
        code.insert(c, next(ev, body));
    }
    // generic for: the head calls the iterator once itself, let it jump to the step instead
    type Head = (i64, Ev);
    let mut heads: Vec<((i64, i64), Vec<Head>)> = vec![];
    for pc in code.keys() {
        let rs = code.at(pc);
        if rs.len() != 2 || rs.iter().any(|r| !matches!(r.x, Exit::Next(_)) || r.dec.len() != 1) {
            continue;
        }
        let r = &rs[0];
        let b = r.ev.iter().find_map(|e| if let K::Br(o, _) = &e.k { Some(o) } else { None });
        let g: HashMap<Id, &Ev> = r.ev.iter().map(|e| (e.id, e)).collect();
        let mut c = match b {
            Some(O::V(i, _)) => g.get(i).copied(),
            _ => None,
        };
        let mut neg = false;
        while let Some(Ev { k: K::Un("not ", a), .. }) = c {
            c = if let O::V(i, _) = a { g.get(i).copied() } else { None };
            neg = !neg;
        }
        let (eq, call) = match c.map(|c| &c.k) {
            Some(K::Bin(op, O::V(i, 1), O::Nil)) if *op == "==" || *op == "~=" => (*op == "==", *i),
            _ => continue,
        };
        let k = match g.get(&call) {
            Some(e) if matches!(&e.k, K::Call(_, a) if a.len() == 2) => (*e).clone(),
            _ => continue,
        };
        let isnil = eq != neg;
        let to = |want: bool| rs.iter().find(|q| q.dec[0] == want).and_then(|q| q.x.targets().first().copied());
        let (mut x, body) = match (to(isnil), to(!isnil)) {
            (Some(x), Some(b)) => (x, b),
            _ => continue,
        };
        let old: Vec<(i64, i64)> = heads.iter().map(|h| h.0).collect();
        for (b2, x2) in old {
            if b2 == body && x2 != x {
                if let Some(m) = meet(code, x, x2) {
                    retarget(code, pc, x, m);
                    let p = heads.iter().position(|h| h.0 == (b2, x2)).unwrap();
                    let (_, l) = heads.remove(p);
                    for q in &l {
                        retarget(code, q.0, x2, m);
                    }
                    match heads.iter().position(|h| h.0 == (body, m)) {
                        Some(p) => heads[p].1 = l,
                        None => heads.push(((body, m), l)),
                    }
                    x = m;
                }
            }
        }
        match heads.iter_mut().find(|h| h.0 == (body, x)) {
            Some(h) => h.1.push((pc, k)),
            None => heads.push(((body, x), vec![(pc, k)])),
        }
    }
    for ((body, _), l) in heads {
        let mut step: Vec<(i64, [i64; 3])> = vec![];
        for (pc, k) in &l {
            let r = &code.at(*pc)[0];
            let g: HashMap<Id, &Ev> = r.ev.iter().map(|e| (e.id, e)).collect();
            if let K::Call(f, a) = &k.k {
                let reg = |o: &O| match o {
                    O::V(i, _) => g.get(i).and_then(|e| if let K::Get(b'r', r) = e.k { Some(r) } else { None }),
                    _ => None,
                };
                if let (Some(x), Some(y), Some(z)) = (reg(f), reg(&a[0]), reg(&a[1])) {
                    if r.ev.iter().all(|e| matches!(e.k, K::Get(..) | K::Set(..) | K::Br(..) | K::Bin(..) | K::Un(..)) || e.id == k.id) {
                        step.push((*pc, [x, y, z]));
                    }
                }
            }
        }
        if step.is_empty() || step.iter().any(|x| x.1 != step[0].1) {
            continue;
        }
        let (s, [rf, rs, rc]) = step[0];
        keep.insert(s);
        let same: Vec<i64> = step[1..].iter().map(|x| x.0).collect();
        #[derive(PartialEq)]
        enum Eff {
            Res(i32),
            Other(O),
        }
        let eff = |pc: i64| -> HashMap<i64, Eff> {
            let r = code.at(pc).iter().find(|r| r.x == Exit::Next(body)).unwrap();
            let k = r.ev.iter().rev().find(|e| matches!(e.k, K::Call(..))).unwrap().id;
            r.ev.iter()
                .filter_map(|e| match &e.k {
                    K::Set(_, r, O::V(i, x)) if *i == k => Some((*r, Eff::Res(*x))),
                    K::Set(_, r, o) => Some((*r, Eff::Other(o.clone()))),
                    _ => None,
                })
                .collect()
        };
        let e0 = eff(s);
        if same.iter().any(|x| eff(*x) != e0) {
            continue;
        }
        for x in &same {
            code.insert(*x, next(vec![], s));
        }
        for (pc, k) in &l {
            if *pc == s || same.contains(pc) {
                continue;
            }
            let mut ev: Vec<Ev> = code.at(*pc)[0].ev.iter().take_while(|e| e.id != k.id).cloned().collect();
            if let K::Call(f, a) = &k.k {
                for (r, v) in [(rf, f), (rs, &a[0]), (rc, &a[1])] {
                    top += 1;
                    ev.push(Ev { id: top, k: K::Set(b'r', r, v.clone()) });
                }
            }
            code.insert(*pc, next(ev, s));
        }
    }
    keep
}

/// rewrite every operand of an event
pub fn map_ops(k: &K, f: &mut dyn FnMut(&O) -> O) -> K {
    match k {
        K::Get(a, b) => K::Get(*a, *b),
        K::New(a, b, o) => K::New(*a, *b, f(o)),
        K::Set(a, b, o) => K::Set(*a, *b, f(o)),
        K::Getg(o) => K::Getg(f(o)),
        K::Setg(a, b) => K::Setg(f(a), f(b)),
        K::Idx(a, b) => K::Idx(f(a), f(b)),
        K::Setidx(a, b, c) => K::Setidx(f(a), f(b), f(c)),
        K::Bin(p, a, b) => K::Bin(p, f(a), f(b)),
        K::Un(p, a) => K::Un(p, f(a)),
        K::Call(a, l) => K::Call(f(a), l.iter().map(|x| f(x)).collect()),
        K::Tab(l, h) => K::Tab(l.iter().map(|x| f(x)).collect(), h.iter().map(|(a, b)| (f(a), f(b))).collect()),
        K::Clos(p, l) => K::Clos(*p, l.iter().map(|x| f(x)).collect()),
        K::Br(o, d) => K::Br(f(o), *d),
        K::Close(r) => K::Close(*r),
        K::Tree(o, t) => K::Tree(f(o), *t),
    }
}

pub fn each_op(k: &K, f: &mut dyn FnMut(&O)) {
    match k {
        K::Get(..) | K::Close(_) => {}
        K::New(_, _, o) | K::Set(_, _, o) | K::Getg(o) | K::Un(_, o) | K::Br(o, _) | K::Tree(o, _) => f(o),
        K::Setg(a, b) | K::Idx(a, b) | K::Bin(_, a, b) => {
            f(a);
            f(b)
        }
        K::Setidx(a, b, c) => {
            f(a);
            f(b);
            f(c)
        }
        K::Call(a, l) => {
            f(a);
            l.iter().for_each(|x| f(x))
        }
        K::Tab(l, h) => {
            l.iter().for_each(|x| f(x));
            h.iter().for_each(|(a, b)| {
                f(a);
                f(b)
            })
        }
        K::Clos(_, l) => l.iter().for_each(|x| f(x)),
    }
}

type State = HashMap<i64, O>;

/// one path with known register values; None: it cannot happen
fn construn(run: &Run, st: &State, rewrite: bool) -> Option<(State, Option<Run>)> {
    let mut st = st.clone();
    let mut val: HashMap<Id, O> = HashMap::new();
    let mut out = vec![];
    let mut dec = vec![];
    let mut n = 0;
    for e in &run.ev {
        let mut o = |x: &O| match x {
            O::V(i, 0) => val.get(i).cloned().unwrap_or_else(|| x.clone()),
            _ => x.clone(),
        };
        let k = match &e.k {
            K::Get(b'r', r) => {
                if let Some(v) = st.get(r) {
                    val.insert(e.id, v.clone());
                    continue;
                }
                e.k.clone()
            }
            K::Clos(..) | K::Close(_) | K::Get(..) => e.k.clone(),
            K::Br(c, d) => {
                let c2 = o(c);
                if !matches!(c2, O::V(..)) {
                    let t = !matches!(c2, O::Nil | O::Bool(false));
                    if t != run.dec[n] {
                        return None;
                    }
                    n += 1;
                    continue;
                }
                dec.push(run.dec[n]);
                n += 1;
                K::Br(c.clone(), *d)
            }
            _ => map_ops(&e.k, &mut o),
        };
        match &k {
            K::Bin(op, a, b) => {
                if let ("..", O::Str(x), O::Str(y)) = (*op, a, b) {
                    let mut v = x.to_vec();
                    v.extend_from_slice(y);
                    val.insert(e.id, O::Str(v.into()));
                    continue;
                }
                if let (O::Num(x), O::Num(y)) = (a, b) {
                    if let (Some(x), Some(y)) = (x.val(), y.val()) {
                        let r = match *op {
                            "<" => Some(x < y),
                            "<=" => Some(x <= y),
                            ">" => Some(x > y),
                            ">=" => Some(x >= y),
                            "==" => Some(x == y),
                            "~=" => Some(x != y),
                            _ => None,
                        };
                        if let Some(r) = r {
                            val.insert(e.id, O::Bool(r));
                            continue;
                        }
                    }
                }
            }
            K::Un("not ", O::Bool(b)) => {
                val.insert(e.id, O::Bool(!b));
                continue;
            }
            K::Set(b'r', r, v) => {
                if v.is_const() {
                    st.insert(*r, v.clone());
                } else {
                    st.remove(r);
                }
            }
            _ => {}
        }
        if rewrite {
            out.push(Ev { id: e.id, k });
        }
    }
    let r = if rewrite {
        let x = match &run.x {
            Exit::Ret(l) => Exit::Ret(
                l.iter()
                    .map(|x| match x {
                        O::V(i, 0) => val.get(i).cloned().unwrap_or_else(|| x.clone()),
                        _ => x.clone(),
                    })
                    .collect(),
            ),
            x => x.clone(),
        };
        Some(Run { dec, ev: out, x })
    } else {
        None
    };
    Some((st, r))
}

fn constants(code: &mut Code, entry: i64, keep: &HashSet<i64>) {
    let mut inn: HashMap<i64, State> = HashMap::new();
    inn.insert(entry, State::new());
    let mut work = vec![entry];
    while let Some(pc) = work.pop() {
        for run in code.at(pc) {
            let st = match construn(run, &inn[&pc], false) {
                Some(x) => x.0,
                None => continue,
            };
            for t in run.x.targets() {
                if !code.has(t) {
                    continue;
                }
                let mut q = st.clone();
                if let Exit::For(r, _, _) = run.x {
                    q.remove(&r[0]);
                }
                match inn.get_mut(&t) {
                    None => {
                        inn.insert(t, q);
                        work.push(t);
                    }
                    Some(m) => {
                        let n = m.len();
                        m.retain(|k, v| q.get(k) == Some(v));
                        if m.len() != n {
                            work.push(t);
                        }
                    }
                }
            }
        }
    }
    for pc in code.keys() {
        let st = match inn.get(&pc) {
            Some(s) => s,
            None => {
                code.remove(pc);
                continue;
            }
        };
        let k = keep.contains(&pc);
        let rs = std::mem::take(code.at_mut(pc));
        *code.at_mut(pc) = rs
            .into_iter()
            .filter_map(|r| {
                let q = construn(&r, st, !k)?;
                Some(q.1.unwrap_or(r))
            })
            .collect();
    }
}

fn remap(x: &O, m: &HashMap<Id, Id>) -> O {
    match x {
        O::V(i, n) => O::V(*m.get(i).unwrap_or(i), *n),
        _ => x.clone(),
    }
}

fn kindno(k: &K) -> u8 {
    match k {
        K::Get(..) => 0,
        K::New(..) => 1,
        K::Set(..) => 2,
        K::Getg(..) => 3,
        K::Setg(..) => 4,
        K::Idx(..) => 5,
        K::Setidx(..) => 6,
        K::Bin(..) => 7,
        K::Un(..) => 8,
        K::Call(..) => 9,
        K::Tab(..) => 10,
        K::Clos(..) => 11,
        K::Br(..) => 12,
        K::Close(..) => 13,
        K::Tree(..) => 14,
    }
}

/// the common start of several paths gets the same value numbers in all of them
fn sameids(rs: &mut Runs) {
    for j in 1..rs.len() {
        let (mut best, mut bk) = (0, -1i64);
        for (q, r) in rs[..j].iter().enumerate() {
            let k = r.dec.iter().zip(&rs[j].dec).take_while(|(a, b)| a == b).count() as i64;
            if k > bk {
                best = q;
                bk = k;
            }
        }
        let mut m = HashMap::new();
        let mut n = 0;
        for (a, b) in rs[best].ev.iter().zip(&rs[j].ev) {
            if kindno(&a.k) != kindno(&b.k) {
                break;
            }
            m.insert(b.id, a.id);
            if let K::Br(..) = a.k {
                n += 1;
                if n > bk {
                    break;
                }
            }
        }
        let r = &mut rs[j];
        for e in &mut r.ev {
            *e = Ev { id: *m.get(&e.id).unwrap_or(&e.id), k: map_ops(&e.k, &mut |x| remap(x, &m)) };
        }
        if let Exit::Ret(l) = &mut r.x {
            for x in l {
                *x = remap(x, &m);
            }
        }
    }
}

/// x == nil or x == false  ->  not x
fn truth(rs: &mut Runs) {
    if rs.len() != 3 {
        return;
    }
    let a: Vec<usize> = (0..3).filter(|i| rs[*i].dec.len() == 1).collect();
    let b: Vec<usize> = (0..3).filter(|i| rs[*i].dec.len() == 2).collect();
    if a.len() != 1 || b.len() != 2 || rs[b[0]].dec[0] != rs[b[1]].dec[0] {
        return;
    }
    fn tests(run: &Run) -> Option<Vec<(O, O, bool)>> {
        let g: HashMap<Id, &Ev> = run.ev.iter().map(|e| (e.id, e)).collect();
        let mut out = vec![];
        for e in &run.ev {
            if let K::Br(o, _) = &e.k {
                let mut p = run.dec[out.len()];
                let mut c = if let O::V(i, _) = o { g.get(i).copied() } else { None };
                while let Some(Ev { k: K::Un("not ", O::V(i, _)), .. }) = c {
                    c = g.get(i).copied();
                    p = !p;
                }
                match c.map(|c| &c.k) {
                    Some(K::Bin(op, x @ O::V(..), y)) if *op == "==" || *op == "~=" => out.push((x.clone(), y.clone(), p == (*op == "=="))),
                    _ => return None,
                }
            }
        }
        Some(out)
    }
    let (ta, tb, tc) = match (tests(&rs[a[0]]), tests(&rs[b[0]]), tests(&rs[b[1]])) {
        (Some(x), Some(y), Some(z)) if !x.is_empty() && y.len() > 1 && !z.is_empty() => (x, y, z),
        _ => return,
    };
    let _ = tc;
    if ta[0].1 != O::Nil || !ta[0].2 || tb[1].1 != O::Bool(false) || tb[1].0 != tb[0].0 || ta[0].0 != tb[0].0 {
        return;
    }
    let (f, t) = if tb[1].2 { (b[0], b[1]) } else { (b[1], b[0]) };
    let rest = |r: &Run| -> (Vec<K>, Exit) {
        let k = r.ev.iter().rposition(|e| matches!(e.k, K::Br(..))).unwrap();
        (r.ev[k + 1..].iter().map(|e| e.k.clone()).collect(), r.x.clone())
    };
    if rest(&rs[a[0]]) != rest(&rs[f]) {
        return;
    }
    let mk = |r: &Run, d: bool| {
        let mut seen = false;
        let mut ev = vec![];
        for e in &r.ev {
            if let K::Br(..) = e.k {
                if seen {
                    continue;
                }
                seen = true;
                ev.push(Ev { id: e.id, k: K::Br(ta[0].0.clone(), d) });
            } else {
                ev.push(e.clone());
            }
        }
        Run { dec: vec![d], ev, x: r.x.clone() }
    };
    *rs = vec![mk(&rs[t], true), mk(&rs[f], false)];
}

/// if x then r = false else r = true end  ->  r = not x
fn flag(rs: &mut Runs) {
    if rs.len() != 2 || rs.iter().any(|r| r.dec.len() != 1) || rs[0].x != rs[1].x || !matches!(rs[0].x, Exit::Next(_)) {
        return;
    }
    let (t, f) = if rs[0].dec[0] { (&rs[0], &rs[1]) } else { (&rs[1], &rs[0]) };
    let i = match t.ev.iter().position(|e| matches!(e.k, K::Br(..))) {
        Some(i) => i,
        None => return,
    };
    if i >= f.ev.len() || t.ev[..i] != f.ev[..i] {
        return;
    }
    let c = match (&t.ev[i].k, &f.ev[i].k) {
        (K::Br(a @ O::V(..), _), K::Br(b, _)) if a == b => a.clone(),
        _ => return,
    };
    let (a, b) = (t.ev[i].id, -t.ev[i].id - 1000000);
    let mut out = t.ev[..i].to_vec();
    out.push(Ev { id: a, k: K::Un("not ", c) });
    let mut two = false;
    let pure = |e: &&Ev| !matches!(e.k, K::Bin(..) | K::Un(..) | K::Get(..));
    let p: Vec<&Ev> = t.ev[i + 1..].iter().filter(pure).collect();
    let q: Vec<&Ev> = f.ev[i + 1..].iter().filter(pure).collect();
    let late: HashSet<Id> = t.ev[i + 1..].iter().chain(&f.ev[i + 1..]).map(|e| e.id).collect();
    if p.len() != q.len() {
        return;
    }
    if p.iter().chain(&q).any(|e| match &e.k {
        K::Set(_, _, O::V(v, _)) => late.contains(v),
        K::Set(..) => false,
        _ => true,
    }) {
        return;
    }
    for (x, y) in p.iter().zip(&q) {
        if let (K::Set(k1, r1, v1), K::Set(k2, r2, v2)) = (&x.k, &y.k) {
            if (k1, r1) != (k2, r2) {
                return;
            }
            if v1 == v2 {
                out.push((*x).clone());
            } else if *v1 == O::Bool(false) && *v2 == O::Bool(true) {
                out.push(Ev { id: x.id, k: K::Set(*k1, *r1, O::V(a, 0)) });
            } else if *v1 == O::Bool(true) && *v2 == O::Bool(false) {
                if !two {
                    out.push(Ev { id: b, k: K::Un("not ", O::V(a, 0)) });
                    two = true;
                }
                out.push(Ev { id: x.id, k: K::Set(*k1, *r1, O::V(b, 0)) });
            } else {
                return;
            }
        }
    }
    *rs = vec![Run { dec: vec![], ev: out, x: t.x.clone() }];
}

/// a register write that happens on every path goes before the test
fn hoist(rs: &mut Runs) {
    if rs.len() < 2 {
        return;
    }
    let mut first = vec![];
    for r in rs.iter() {
        match r.ev.iter().position(|e| matches!(e.k, K::Br(..))) {
            Some(i) => first.push(i),
            None => return,
        }
    }
    let ids: HashSet<Id> = rs[0].ev[..first[0]].iter().map(|e| e.id).collect();
    if rs.iter().zip(&first).any(|(r, f)| r.ev[..*f].iter().map(|e| e.id).collect::<HashSet<_>>() != ids) {
        return;
    }
    let late: Vec<Vec<Ev>> = rs.iter().zip(&first).map(|(r, f)| r.ev[f + 1..].to_vec()).collect();
    for e in &late[0] {
        let (reg, v) = match &e.k {
            K::Set(b'r', r, v) => (*r, v),
            _ => continue,
        };
        if matches!(v, O::V(i, _) if !ids.contains(i)) {
            continue;
        }
        let same: Vec<Vec<&Ev>> = late.iter().map(|l| l.iter().filter(|x| matches!(x.k, K::Set(b'r', r, _) if r == reg)).collect()).collect();
        if same.iter().any(|x| x.len() != 1 || !matches!(&x[0].k, K::Set(_, _, w) if w == v)) || late.iter().flatten().any(|x| x.k == K::Get(b'r', reg)) {
            continue;
        }
        for (k, r) in rs.iter_mut().enumerate() {
            let p = r.ev.iter().position(|x| x == same[k][0]).unwrap();
            r.ev.remove(p);
            r.ev.insert(first[k], e.clone());
            first[k] += 1;
        }
    }
}

/// join straight pieces and use values directly instead of through registers
fn merge(code: &mut Code, entry: i64, keep: &HashSet<i64>) {
    let mut npred: HashMap<i64, i32> = HashMap::new();
    for r in code.map.values().flatten() {
        for t in r.x.targets() {
            *npred.entry(t).or_default() += 1;
        }
    }
    *npred.entry(entry).or_default() += 1;
    let mut gone = HashSet::new();
    for pc in code.keys() {
        while code.map.contains_key(&pc) {
            let rs = &code.map[&pc];
            let t = match (&rs[..], rs.first().map(|r| &r.x)) {
                ([_], Some(Exit::Next(t))) => *t,
                _ => break,
            };
            if keep.contains(&t) || keep.contains(&pc) || t == pc || !code.map.contains_key(&t) || npred.get(&t) != Some(&1) || matches!(code.map[&t].first().map(|r| &r.x), Some(Exit::For(..))) {
                break;
            }
            let tail = code.map.remove(&t).unwrap();
            gone.insert(t);
            let mut head = code.map.get_mut(&pc).unwrap().remove(0);
            if tail.len() == 1 {
                let r = tail.into_iter().next().unwrap();
                head.dec.extend(r.dec);
                head.ev.extend(r.ev);
                head.x = r.x;
                code.map.insert(pc, vec![head]);
                continue;
            }
            let mut out = vec![];
            for r in tail {
                let mut dec = head.dec.clone();
                dec.extend(r.dec);
                let mut ev = Vec::with_capacity(head.ev.len() + r.ev.len());
                ev.extend(head.ev.iter().cloned());
                ev.extend(r.ev);
                out.push(Run { dec, ev, x: r.x });
            }
            code.map.insert(pc, out);
        }
    }
    code.order.retain(|x| !gone.contains(x));
    let fors: HashMap<i64, [i64; 3]> = code.map.iter().filter_map(|(k, r)| if let Some(Exit::For(q, _, _)) = r.first().map(|r| &r.x) { Some((*k, *q)) } else { None }).collect();
    for rs in code.map.values_mut() {
        let single = rs.len() == 1;
        for run in rs.iter_mut() {
            let mut cur: HashMap<i64, O> = HashMap::new();
            let mut val: HashMap<Id, O> = HashMap::new();
            let mut out: Vec<Ev> = Vec::with_capacity(run.ev.len());
            for e in run.ev.drain(..) {
                let mut o = |x: &O| match x {
                    O::V(i, 0) => val.get(i).cloned().unwrap_or_else(|| x.clone()),
                    _ => x.clone(),
                };
                match &e.k {
                    K::Get(b'r', r) => {
                        if let Some(v) = cur.get(r) {
                            val.insert(e.id, v.clone());
                            continue;
                        }
                        cur.insert(*r, O::V(e.id, 0));
                        out.push(e);
                    }
                    K::Set(b'r', r, v) => {
                        let v = o(v);
                        cur.insert(*r, v.clone());
                        out.push(Ev { id: e.id, k: K::Set(b'r', *r, v) });
                    }
                    K::Clos(..) => out.push(e),
                    k => out.push(Ev { id: e.id, k: map_ops(k, &mut o) }),
                }
            }
            if let (true, Exit::Next(t)) = (single, &run.x) {
                if let Some(q) = fors.get(t) {
                    // start, limit and step of a loop stand right before it
                    let mut last: Vec<(i64, Ev)> = vec![];
                    for z in q {
                        if last.iter().any(|x| x.0 == *z) {
                            continue;
                        }
                        if let Some(e) = out.iter().rev().find(|e| matches!(e.k, K::Set(b'r', r, _) if r == *z)) {
                            last.push((*z, e.clone()));
                        }
                    }
                    out.retain(|e| !matches!(e.k, K::Set(b'r', r, _) if q.contains(&r)));
                    out.extend(q.iter().filter_map(|z| last.iter().find(|x| x.0 == *z).map(|x| x.1.clone())));
                }
            }
            run.ev = out;
            if let Exit::Ret(l) = &mut run.x {
                for x in l.iter_mut() {
                    if let O::V(i, 0) = x {
                        if let Some(v) = val.get(i) {
                            *x = v.clone();
                        }
                    }
                }
            }
        }
    }
}

/// remove register writes that nobody reads
fn dead(code: &mut Code) {
    let mut pred: HashMap<i64, Vec<i64>> = HashMap::new();
    for pc in &code.order {
        for s in succ_of(code, code.at(*pc)) {
            pred.entry(s).or_default().push(*pc);
        }
    }
    let mut live: HashMap<i64, HashSet<i64>> = code.order.iter().map(|k| (*k, HashSet::new())).collect();
    fn back(rs: &Runs, live: &HashMap<i64, HashSet<i64>>, sets: &mut HashSet<Id>, need: &mut HashSet<Id>) -> HashSet<i64> {
        let mut r = HashSet::new();
        for run in rs {
            let mut l: HashSet<i64> = HashSet::new();
            for t in run.x.targets() {
                if let Some(x) = live.get(&t) {
                    l.extend(x);
                }
            }
            if let Exit::For(q, _, _) = run.x {
                l.extend(q);
            }
            for e in run.ev.iter().rev() {
                match e.k {
                    K::Set(b'r', x, _) => {
                        sets.insert(e.id);
                        if l.remove(&x) {
                            need.insert(e.id);
                        }
                    }
                    K::Get(b'r', x) => {
                        l.insert(x);
                    }
                    _ => {}
                }
            }
            r.extend(l);
        }
        r
    }
    let mut work = code.keys();
    while let Some(pc) = work.pop() {
        let n = back(code.at(pc), &live, &mut HashSet::new(), &mut HashSet::new());
        if n != live[&pc] {
            live.insert(pc, n);
            if let Some(p) = pred.get(&pc) {
                work.extend(p);
            }
        }
    }
    for pc in code.keys() {
        let (mut sets, mut need) = (HashSet::new(), HashSet::new());
        back(code.at(pc), &live, &mut sets, &mut need);
        let rs = code.at_mut(pc);
        for run in rs.iter_mut() {
            run.ev.retain(|e| !sets.contains(&e.id) || need.contains(&e.id));
        }
        loop {
            let mut u: HashSet<Id> = HashSet::new();
            for run in rs.iter() {
                for e in &run.ev {
                    each_op(&e.k, &mut |o| {
                        if let O::V(i, _) = o {
                            u.insert(*i);
                        }
                    });
                }
                if let Exit::Ret(l) = &run.x {
                    for o in l {
                        if let O::V(i, _) = o {
                            u.insert(*i);
                        }
                    }
                }
            }
            let mut n = 0;
            for run in rs.iter_mut() {
                let k = run.ev.len();
                run.ev.retain(|e| u.contains(&e.id) || !matches!(e.k, K::Get(..) | K::Un("not ", _) | K::Bin("==" | "~=", ..)));
                n += k - run.ev.len();
            }
            if n == 0 {
                break;
            }
        }
    }
}

pub fn convert(p: &Proto) -> Proto {
    let mut code = Code::new();
    for (pc, r) in &p.code {
        code.insert(*pc, r.clone());
    }
    let entry = p.entry;
    let keep = loops(&mut code);
    let mut nid = code.map.values().flatten().flat_map(|r| r.ev.iter().map(|e| e.id)).max().unwrap_or(0).max(0);
    let succ: Succ = code.order.iter().map(|k| (*k, succ_of(&code, code.at(*k)))).collect();
    // which registers are shared with closures at the start of every instruction
    let mut inn: OMap<BTreeSet<i64>> = OMap::new();
    inn.insert(entry, BTreeSet::new());
    fn walk(rs: &Runs, st: &BTreeSet<i64>, mut emit: Option<&mut Id>) -> Vec<(Run, BTreeSet<i64>)> {
        let mut res = vec![];
        for run in rs {
            let mut o = st.clone();
            let mut ev = vec![];
            for e in &run.ev {
                match &e.k {
                    K::Clos(_, caps) => {
                        for c in caps {
                            if let O::Cell(b'c', k) = c {
                                if *k >= CELL && *k < 20000 && o.insert(*k - CELL) {
                                    if let Some(nid) = emit.as_deref_mut() {
                                        let r = *k - CELL;
                                        // the closure can capture the register it is stored in
                                        let own = run.ev.iter().any(|y| matches!(&y.k, K::Set(b'r', q, O::V(i, _)) if *q == r && *i == e.id));
                                        if own {
                                            *nid += 1;
                                            ev.push(Ev { id: *nid, k: K::New(b'c', *k, O::Nil) });
                                        } else {
                                            *nid += 2;
                                            ev.push(Ev { id: *nid - 1, k: K::Get(b'r', r) });
                                            ev.push(Ev { id: *nid, k: K::New(b'c', *k, O::V(*nid - 1, 0)) });
                                        }
                                    }
                                }
                            }
                        }
                        ev.push(e.clone());
                    }
                    K::Close(b) => {
                        let l: Vec<i64> = o.iter().filter(|q| *q >= b).copied().collect();
                        for r in l {
                            o.remove(&r);
                            if let Some(nid) = emit.as_deref_mut() {
                                *nid += 2;
                                ev.push(Ev { id: *nid - 1, k: K::Get(b'c', CELL + r) });
                                ev.push(Ev { id: *nid, k: K::Set(b'r', r, O::V(*nid - 1, 0)) });
                            }
                        }
                    }
                    K::Get(b'r', r) if o.contains(r) => ev.push(Ev { id: e.id, k: K::Get(b'c', CELL + r) }),
                    K::Set(b'r', r, v) if o.contains(r) => ev.push(Ev { id: e.id, k: K::Set(b'c', CELL + r, v.clone()) }),
                    _ => ev.push(e.clone()),
                }
            }
            res.push((Run { dec: run.dec.clone(), ev, x: run.x.clone() }, o));
        }
        res
    }
    let mut work = vec![entry];
    while let Some(pc) = work.pop() {
        for (r, o) in walk(code.at(pc), inn.at(pc), None) {
            for t in r.x.targets() {
                if code.has(t) {
                    match inn.map.get_mut(&t) {
                        None => {
                            inn.insert(t, o.clone());
                            work.push(t);
                        }
                        Some(n) => {
                            let k = n.len();
                            n.extend(&o);
                            if n.len() != k {
                                work.push(t);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut done: Vec<(i64, Vec<(Run, BTreeSet<i64>)>)> = vec![];
    for pc in inn.keys() {
        done.push((pc, walk(code.at(pc), inn.at(pc), Some(&mut nid))));
    }
    // captured variables that are still needed
    let (mut using, mut kill): (HashMap<i64, HashSet<i64>>, HashMap<i64, HashSet<i64>>) = Default::default();
    for (pc, rs) in &done {
        let mut u = HashSet::new();
        let mut k: Option<HashSet<i64>> = None;
        for (r, _) in rs {
            let mut kk = HashSet::new();
            for e in &r.ev {
                match &e.k {
                    K::New(_, c, _) => {
                        kk.insert(*c);
                    }
                    K::Get(b'c', c) | K::Set(b'c', c, _) if !kk.contains(c) => {
                        u.insert(*c);
                    }
                    K::Clos(_, l) => {
                        for c in l {
                            if let O::Cell(b'c', c) = c {
                                if !kk.contains(c) {
                                    u.insert(*c);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            k = Some(match k {
                None => kk,
                Some(k) => k.intersection(&kk).copied().collect(),
            });
        }
        using.insert(*pc, u);
        kill.insert(*pc, k.unwrap_or_default());
    }
    let mut live = using.clone();
    let mut pred: HashMap<i64, Vec<i64>> = HashMap::new();
    for (pc, _) in &done {
        for t in &succ[pc] {
            pred.entry(*t).or_default().push(*pc);
        }
    }
    let mut work: Vec<i64> = done.iter().map(|x| x.0).collect();
    while let Some(k) = work.pop() {
        let mut n = using[&k].clone();
        for t in &succ[&k] {
            if let Some(l) = live.get(t) {
                n.extend(l.difference(&kill[&k]));
            }
        }
        if n != live[&k] {
            live.insert(k, n);
            if let Some(p) = pred.get(&k) {
                work.extend(p);
            }
        }
    }
    let mut va = false;
    let mut out = Code::new();
    for (pc, rs) in done {
        let mut l = vec![];
        for (mut r, o) in rs {
            if let Exit::Next(t) = r.x {
                if let Some(s) = inn.get(t) {
                    for q in s.difference(&o) {
                        if live[&t].contains(&(CELL + q)) {
                            nid += 2;
                            r.ev.push(Ev { id: nid - 1, k: K::Get(b'r', *q) });
                            r.ev.push(Ev { id: nid, k: K::New(b'c', CELL + q, O::V(nid - 1, 0)) });
                        }
                    }
                }
            }
            for e in &r.ev {
                each_op(&e.k, &mut |o| va |= matches!(o, O::Va(_)));
            }
            if let Exit::Ret(x) = &r.x {
                va |= x.iter().any(|o| matches!(o, O::Va(_)));
            }
            if r.x == Exit::Err {
                r.x = Exit::Trap;
            }
            l.push(r);
        }
        out.insert(pc, l);
    }
    for pc in out.keys() {
        let rs = out.at_mut(pc);
        for run in rs.iter_mut() {
            let mut g: HashMap<Id, K> = run.ev.iter().filter(|e| matches!(e.k, K::Bin("==" | "~=", ..))).map(|e| (e.id, e.k.clone())).collect();
            for e in &mut run.ev {
                let n = match &e.k {
                    K::Un("not ", O::V(i, 0)) => match g.get(i) {
                        Some(K::Bin(op, a, b)) => Some(K::Bin(if *op == "~=" { "==" } else { "~=" }, a.clone(), b.clone())),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(k) = n {
                    g.insert(e.id, k.clone());
                    e.k = k;
                }
            }
        }
        sameids(rs);
        truth(rs);
        flag(rs);
        hoist(rs);
    }
    constants(&mut out, entry, &keep);
    dead(&mut out);
    merge(&mut out, entry, &keep);
    dead(&mut out);
    let mut order = vec![entry];
    order.extend(out.order.iter().filter(|x| **x != entry));
    let code = order.into_iter().map(|k| (k, out.map.remove(&k).unwrap())).collect();
    Proto { id: p.id, n: p.n, base: p.base, vararg: va, params: (0..p.n).map(|i| p.base + i).collect(), entry, code }
}

fn closures(p: &Proto) -> BTreeMap<Id, u32> {
    p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev).filter_map(|e| if let K::Clos(n, _) = e.k { Some((e.id, n)) } else { None }).collect()
}

/// (number of the protected function, function that builds it)
pub fn split(ps: &[Proto]) -> Option<(u32, u32)> {
    let by: HashMap<u32, &Proto> = ps.iter().map(|p| (p.id, p)).collect();
    fn returned(p: &Proto) -> Option<u32> {
        let cl = closures(p);
        let mut regs: HashMap<i64, BTreeSet<u32>> = HashMap::new();
        for e in p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
            if let K::Set(b'r', r, O::V(i, _)) = &e.k {
                if let Some(c) = cl.get(i) {
                    regs.entry(*r).or_default().insert(*c);
                }
            }
        }
        let mut res = BTreeSet::new();
        for r in p.code.iter().flat_map(|c| &c.1) {
            if let Exit::Ret(l) = &r.x {
                let i = match &l[..] {
                    [O::V(i, _)] => i,
                    _ => return None,
                };
                if let Some(c) = cl.get(i) {
                    res.insert(*c);
                    continue;
                }
                match r.ev.iter().find(|e| e.id == *i).map(|e| &e.k) {
                    Some(K::Get(b'r', q)) if regs.get(q).map(|x| x.len()) == Some(1) => res.extend(&regs[q]),
                    _ => return None,
                }
            }
        }
        if res.len() == 1 {
            res.into_iter().next()
        } else {
            None
        }
    }
    let m = &ps[0];
    if !m.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev).any(|e| matches!(&e.k, K::Getg(O::Str(s)) if &s[..] == b"pcall")) {
        return None;
    }
    let mut seen = vec![];
    for c in m.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
        if let K::Clos(n, _) = c.k {
            if !seen.contains(&n) {
                seen.push(n);
            }
        }
    }
    let mut last = None;
    for i in seen {
        if let Some(p) = by.get(&i) {
            if p.n == 0 {
                if let Some(r) = returned(p) {
                    if by.contains_key(&r) {
                        last = Some((r, i));
                    }
                }
            }
        }
    }
    last
}

/// a function and everything that is created inside it
pub fn closure_of(ps: &[Proto], root: u32) -> Vec<Proto> {
    let by: HashMap<u32, &Proto> = ps.iter().map(|p| (p.id, p)).collect();
    let mut r: Vec<Proto> = vec![];
    let mut w = vec![root];
    while let Some(i) = w.pop() {
        if let Some(p) = by.get(&i) {
            if !r.iter().any(|x| x.id == i) {
                r.push((*p).clone());
                w.extend(p.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev).filter_map(|e| if let K::Clos(n, _) = e.k { Some(n) } else { None }));
            }
        }
    }
    r
}
