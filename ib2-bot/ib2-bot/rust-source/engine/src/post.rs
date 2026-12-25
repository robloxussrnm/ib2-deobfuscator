//! clean-up of structured statements: loops, copies, and/or, declarations
use crate::expr::*;
use crate::func::Func;
use crate::ir::Num;
use std::collections::{BTreeMap, HashMap, HashSet};

type Count = HashMap<V, i32>;

pub struct Post<'a> {
    f: &'a mut Func,
    p: &'a mut Prog,
    /// the statements as they were at the start, for counting uses
    body: Vec<S>,
    cnt: Count,
}

fn num_const(e: &E) -> Option<&Num> {
    if let X::Num(n) = &e.k {
        Some(n)
    } else {
        None
    }
}

fn var(e: &E) -> Option<V> {
    if let X::Var(v) = e.k {
        Some(v)
    } else {
        None
    }
}

fn lvar(l: &L) -> Option<V> {
    if let L::Var(v) = l {
        Some(*v)
    } else {
        None
    }
}

/// single assignment to a variable
fn one(s: &S) -> Option<(V, &E)> {
    match s {
        S::Assign(l, r, _) if l.len() == 1 && r.len() == 1 => lvar(&l[0]).map(|v| (v, &r[0])),
        _ => None,
    }
}

fn set(v: V, e: E) -> S {
    S::Assign(vec![L::Var(v)], vec![e], false)
}

pub fn visit<'b>(l: &'b [S], f: &mut dyn FnMut(&'b S)) {
    for s in l {
        f(s);
        match s {
            S::If(_, a, b) | S::ForTest(_, a, b) => {
                visit(a, f);
                visit(b, f);
            }
            S::Loop(a) | S::While(a, _) | S::Repeat(a, _) | S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => visit(a, f),
            _ => {}
        }
    }
}

fn raw_vars(e: &E, acc: &mut Vec<V>) {
    match &e.k {
        X::Var(v) => acc.push(*v),
        X::Func(_, c) => acc.extend(c.borrow().iter()),
        k => kids(k).into_iter().for_each(|x| raw_vars(x, acc)),
    }
}

/// expressions in the head of a statement (not in nested bodies; repeat conditions are separate)
fn heads(s: &S) -> Vec<&E> {
    match s {
        S::Local(_, r) => r.iter().collect(),
        S::Assign(l, r, _) => {
            let mut a = vec![];
            for x in l {
                match x {
                    L::Idx(o, k) => a.extend([o, k]),
                    L::GlobX(k) => a.push(k),
                    _ => {}
                }
            }
            a.extend(r);
            a
        }
        S::Call(e) | S::If(e, ..) | S::While(_, e) => vec![e],
        S::Return(r, _) | S::ForIn(_, r, _) => r.iter().collect(),
        S::ForNum(_, a, b, c, _) => [a, b].into_iter().chain(c).collect(),
        _ => vec![],
    }
}

/// variables in the head of a statement
fn svars(p: &Prog, s: &S) -> Vec<V> {
    let mut a = vec![];
    match s {
        S::Local(l, _) => a.extend(l),
        S::Assign(l, ..) => a.extend(l.iter().filter_map(lvar)),
        S::ForTest(v, ..) => a.extend(v),
        _ => {}
    }
    for e in heads(s) {
        raw_vars(e, &mut a);
    }
    a.iter().map(|v| p.rep(*v)).collect()
}

fn evars(p: &Prog, e: &E) -> Vec<V> {
    let mut a = vec![];
    raw_vars(e, &mut a);
    a.iter().map(|v| p.rep(*v)).collect()
}

fn allvars(p: &Prog, s: &S) -> Vec<V> {
    let mut a = svars(p, s);
    if let S::Repeat(_, e) = s {
        a.extend(evars(p, e));
    }
    a
}

fn count(p: &Prog, l: &[S]) -> Count {
    let mut c = Count::new();
    visit(l, &mut |s| {
        for v in allvars(p, s) {
            *c.entry(v).or_insert(0) += 1;
        }
    });
    c
}

fn refs(p: &Prog, l: &[S], v: V) -> i32 {
    let mut n = 0;
    visit(l, &mut |s| n += allvars(p, s).iter().filter(|x| **x == v).count() as i32);
    n
}

fn writes(l: &[S]) -> HashSet<V> {
    let mut w = HashSet::new();
    visit(l, &mut |s| {
        if let S::Assign(l, ..) = s {
            w.extend(l.iter().filter_map(lvar));
        }
    });
    w
}

fn reads(p: &Prog, l: &[S]) -> HashSet<V> {
    let mut r = HashSet::new();
    visit(l, &mut |s| r.extend(allvars(p, s)));
    r
}

/// variables whose value is read
fn usedin(p: &Prog, l: &[S]) -> HashSet<V> {
    let mut r = HashSet::new();
    visit(l, &mut |s| match s {
        S::Assign(..) => heads(s).into_iter().for_each(|e| r.extend(evars(p, e))),
        _ => r.extend(allvars(p, s)),
    });
    r
}

fn defcount(p: &Prog, l: &[S]) -> Count {
    let mut n = Count::new();
    let mut add = |v: V, k: i32| *n.entry(p.rep(v)).or_insert(0) += k;
    visit(l, &mut |s| match s {
        S::Assign(l, ..) => l.iter().filter_map(lvar).for_each(|v| add(v, 1)),
        S::Local(l, _) => l.iter().for_each(|v| add(*v, 1)),
        S::ForNum(v, ..) => add(*v, 5),
        S::ForIn(l, ..) => l.iter().for_each(|v| add(*v, 5)),
        _ => {}
    });
    n
}

fn ends(l: &[S]) -> bool {
    match l.last() {
        Some(S::Return(..) | S::Break | S::Continue | S::Trap) => true,
        Some(S::If(_, a, b)) => ends(a) && ends(b),
        Some(S::Loop(a)) => !hasbreak(a),
        _ => false,
    }
}

fn hasbreak(l: &[S]) -> bool {
    l.iter().any(|s| match s {
        S::Break => true,
        S::If(_, a, b) | S::ForTest(_, a, b) => hasbreak(a) || hasbreak(b),
        _ => false,
    })
}

fn hascont(l: &[S]) -> bool {
    l.iter().any(|s| match s {
        S::Continue => true,
        S::If(_, a, b) | S::ForTest(_, a, b) => hascont(a) || hascont(b),
        _ => false,
    })
}

/// are these variables written only right before the loop is left?
fn onlybreak(l: &[S], vs: &HashSet<V>) -> bool {
    for (i, s) in l.iter().enumerate() {
        match s {
            S::If(_, a, b) | S::ForTest(_, a, b) => {
                if !onlybreak(a, vs) || !onlybreak(b, vs) {
                    return false;
                }
            }
            s => {
                if writes(std::slice::from_ref(s)).iter().any(|v| vs.contains(v)) {
                    let r = &l[i + 1..];
                    if !matches!(r.last(), Some(S::Break | S::Return(..))) || r[..r.len() - 1].iter().any(|x| !matches!(x, S::Assign(..) | S::Local(..))) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

impl<'a> Post<'a> {
    pub fn run(f: &'a mut Func, p: &'a mut Prog, body: Vec<S>) -> Vec<S> {
        let cnt = count(p, &body);
        let mut s = Post { f, p, body: body.clone(), cnt };
        let b = s.clean(body, false);
        let b = s.peephole(b);
        let b = s.loops(b);
        let b = s.clean(b, false);
        let b = s.peephole(b);
        let b = s.copies(b);
        let b = s.aliases(b);
        let mut b = s.copies(b);
        for _ in 0..4 {
            b = s.logic(b);
            b = s.copies(b);
        }
        if s.p.steady {
            b = s.tidy(b);
        }
        let mut b = s.clean(b, false);
        if matches!(b.last(), Some(S::Return(r, _)) if r.is_empty()) {
            b.pop();
        }
        s.declare(&mut b);
        s.pretty(&mut b);
        s.spill(&mut b);
        if s.p.steady {
            s.idle(&b);
        }
        b
    }

    fn mine(&self, v: V) -> bool {
        self.p.v(v).owner == self.f.serial
    }

    fn temp(&mut self, hint: Option<&str>) -> V {
        let v = self.p.var(b't', None, self.f.serial);
        self.p.vm(v).hint = hint.map(|x| x.to_string());
        v
    }

    /// tail: falling off the end continues the enclosing loop
    fn clean(&mut self, l: Vec<S>, tail: bool) -> Vec<S> {
        let mut out: Vec<S> = vec![];
        let n = l.len();
        for (i, s) in l.into_iter().enumerate() {
            let last = i == n - 1;
            match s {
                S::Trap => break,
                S::If(c, x, y) => {
                    let (x, y) = (self.clean(x, tail && last), self.clean(y, tail && last));
                    let (ex, ey) = (ends(&x), ends(&y));
                    if !x.is_empty() && ex && !y.is_empty() && !(ey && y.len() < x.len() && y.len() <= 1) {
                        out.push(S::If(c, x, vec![]));
                        out.extend(y);
                        if ey {
                            break;
                        }
                        continue;
                    }
                    if !y.is_empty() && ey && !x.is_empty() {
                        out.push(S::If(neg(&c), y, vec![]));
                        out.extend(x);
                        if ex {
                            break;
                        }
                        continue;
                    }
                    if x.is_empty() && y.is_empty() {
                        if c.side {
                            let t = self.temp(Some("_"));
                            self.p.vm(t).defs = 1;
                            out.push(S::Local(vec![t], vec![c]));
                        }
                        continue;
                    }
                    if x.is_empty() {
                        out.push(S::If(neg(&c), y, vec![]));
                    } else {
                        out.push(S::If(c, x, y));
                    }
                }
                S::ForTest(v, x, y) => {
                    let (x, y) = (self.clean(x, tail && last), self.clean(y, tail && last));
                    out.push(S::ForTest(v, x, y));
                }
                S::Loop(a) => out.push(S::Loop(self.inner(a))),
                S::While(a, c) => out.push(S::While(self.inner(a), c)),
                S::Repeat(a, c) => out.push(S::Repeat(self.inner(a), c)),
                S::ForNum(v, a, b, c, d) => out.push(S::ForNum(v, a, b, c, self.inner(d))),
                S::ForIn(v, e, d) => out.push(S::ForIn(v, e, self.inner(d))),
                s => {
                    let stop = matches!(s, S::Return(..) | S::Break | S::Continue);
                    out.push(s);
                    if stop {
                        break;
                    }
                }
            }
        }
        if tail && matches!(out.last(), Some(S::Continue)) {
            out.pop();
        }
        out
    }

    fn inner(&mut self, l: Vec<S>) -> Vec<S> {
        let mut l = self.clean(l, true);
        while matches!(l.last(), Some(S::Continue)) {
            l.pop();
        }
        l
    }

    fn nested(&mut self, s: S, f: &mut dyn FnMut(&mut Self, Vec<S>) -> Vec<S>) -> S {
        match s {
            S::If(c, a, b) => {
                let a = f(self, a);
                S::If(c, a, f(self, b))
            }
            S::ForTest(v, a, b) => {
                let a = f(self, a);
                S::ForTest(v, a, f(self, b))
            }
            S::Loop(a) => S::Loop(f(self, a)),
            S::While(a, c) => S::While(f(self, a), c),
            S::Repeat(a, c) => S::Repeat(f(self, a), c),
            S::ForNum(v, a, b, c, d) => S::ForNum(v, a, b, c, f(self, d)),
            S::ForIn(v, e, d) => S::ForIn(v, e, f(self, d)),
            s => s,
        }
    }

    fn peephole(&mut self, l: Vec<S>) -> Vec<S> {
        let l: Vec<S> = l.into_iter().map(|s| self.nested(s, &mut |s, l| s.peephole(l))).collect();
        let mut out = vec![];
        let mut i = 0;
        while i < l.len() {
            // local t1,t2 = f(); a = t1; b = t2
            if let S::Local(ts, r) = &l[i] {
                if !ts.is_empty() && r.len() == 1 && ts.iter().all(|t| self.p.v(*t).kind == b't') {
                    let mut tg: Vec<(V, V)> = vec![];
                    let mut j = i + 1;
                    while tg.len() < ts.len() {
                        match l.get(j) {
                            Some(S::Assign(a, b, false))
                                if a.len() == b.len() && a.iter().all(|x| lvar(x).is_some()) && b.iter().all(|y| var(y).map_or(false, |y| ts.contains(&y) && !tg.iter().any(|t| t.0 == y))) =>
                            {
                                for (x, y) in a.iter().zip(b) {
                                    let y = var(y).unwrap();
                                    match tg.iter_mut().find(|t| t.0 == y) {
                                        Some(t) => t.1 = lvar(x).unwrap(),
                                        None => tg.push((y, lvar(x).unwrap())),
                                    }
                                }
                                j += 1;
                            }
                            _ => break,
                        }
                    }
                    let distinct: HashSet<V> = tg.iter().map(|t| t.1).collect();
                    if tg.len() == ts.len() && distinct.len() == ts.len() && ts.iter().all(|t| self.cnt.get(t).copied().unwrap_or(0) - 1 == 1) {
                        out.push(S::Assign(ts.iter().map(|t| L::Var(tg.iter().find(|x| x.0 == *t).unwrap().1)).collect(), r.clone(), false));
                        i = j;
                        continue;
                    }
                }
            }
            // a = (first of ...); b = (second of ...)
            let sel = |s: &S| match s {
                S::Assign(a, b, false) if a.len() == 1 => match (lvar(&a[0]), &b[0].k) {
                    (Some(v), X::Sel(n)) => Some((*n, v)),
                    _ => None,
                },
                _ => None,
            };
            if sel(&l[i]).is_some() {
                let mut d: BTreeMap<i32, V> = BTreeMap::new();
                let mut j = i;
                while let Some((n, v)) = l.get(j).and_then(sel) {
                    if d.contains_key(&n) {
                        break;
                    }
                    d.insert(n, v);
                    j += 1;
                }
                let distinct: HashSet<V> = d.values().copied().collect();
                if d.keys().copied().eq(1..=d.len() as i32) && distinct.len() == d.len() {
                    out.push(S::Assign(d.values().map(|v| L::Var(*v)).collect(), vec![mk(X::Dots)], false));
                    i = j;
                    continue;
                }
            }
            out.push(l[i].clone());
            i += 1;
        }
        out
    }

    // ---- loops
    fn loops(&mut self, l: Vec<S>) -> Vec<S> {
        let mut out = vec![];
        for s in l {
            match s {
                S::If(c, a, b) => {
                    let a = self.loops(a);
                    let b = self.loops(b);
                    out.push(S::If(c, a, b));
                }
                S::ForTest(v, a, b) => {
                    let c = self.forcond(v, &out);
                    let a = self.loops(a);
                    let b = self.loops(b);
                    let x = self.clean(vec![S::If(c, a, b)], false);
                    out.extend(x);
                }
                S::Loop(b) => self.oneloop(b, &mut out),
                s => out.push(s),
            }
        }
        out
    }

    fn forcond(&self, v: [V; 3], out: &[S]) -> E {
        let [i, lim, st] = v;
        let mut step: Option<&E> = None;
        for q in out[out.len().saturating_sub(4)..].iter().rev() {
            if let S::Assign(a, b, _) = q {
                for (x, y) in a.iter().zip(b) {
                    if lvar(x) == Some(st) {
                        step = Some(y);
                    }
                }
            }
        }
        let c2 = mk(X::Bin("<=", evar(i), evar(lim)));
        let c4 = mk(X::Bin(">=", evar(i), evar(lim)));
        if let Some(n) = step.and_then(num_const).and_then(|n| n.val()) {
            return if n >= 0.0 { c2 } else { c4 };
        }
        let z = enum_(0);
        let c1 = mk(X::Bin(">=", evar(st), z.clone()));
        let c3 = mk(X::Bin("<", evar(st), z));
        mk(X::Or(mk(X::And(c1, c2)), mk(X::And(c3, c4))))
    }

    fn oneloop(&mut self, b: Vec<S>, out: &mut Vec<S>) {
        let orig = b.clone();
        let mut b = b;
        // numeric for
        if let Some(S::ForTest(v, x, ex)) = b.first().cloned() {
            let [i, lim, st] = v;
            if matches!(ex[..], [S::Break]) {
                let mut body = x.clone();
                body.extend_from_slice(&b[1..]);
                if matches!(body.last(), Some(S::Continue)) {
                    body.pop();
                }
                let mut ok = false;
                if let Some(z) = body.last() {
                    if let Some((q, e)) = one(z) {
                        if let (true, X::Bin("+", a, c)) = (q == i, &e.k) {
                            let (a, c) = (var(a), var(c));
                            ok = a == Some(i) && c == Some(st) || c == Some(i) && a == Some(st);
                        }
                    }
                }
                if ok {
                    body.pop();
                    let w = writes(&body);
                    let body2 = self.clean(body, true);
                    body = self.loops(body2);
                    ok = !w.contains(&i) && !w.contains(&lim) && !w.contains(&st);
                }
                if ok {
                    let mut init: Vec<(V, E)> = vec![];
                    let mut j = out.len();
                    while j > 0 && init.len() < 3 {
                        match &out[j - 1] {
                            S::Assign(a, r, _) if a.len() == r.len() && a.iter().all(|x| lvar(x).map_or(false, |v| [i, lim, st].contains(&v) && !init.iter().any(|q| q.0 == v))) => {
                                for (x, y) in a.iter().zip(r) {
                                    let v = lvar(x).unwrap();
                                    init.retain(|q| q.0 != v);
                                    init.push((v, y.clone()));
                                }
                                j -= 1;
                            }
                            _ => break,
                        }
                    }
                    let whole = [S::Loop(orig.clone())];
                    let inside = refs(self.p, &whole, i) + 1;
                    let get = |v: V| init.iter().find(|q| q.0 == v).map(|q| q.1.clone());
                    if init.len() == 3 && self.cnt.get(&i).copied().unwrap_or(0) == inside && !init.iter().any(|q| [i, lim, st].iter().any(|v| q.1.reads.contains(v))) {
                        out.truncate(j);
                        let (a, bb, c) = (get(i).unwrap(), get(lim).unwrap(), get(st).unwrap());
                        let mut lv = i;
                        self.p.vm(lv).loopvar = true;
                        let c = if num_const(&c).map_or(false, |n| n.is(1)) { None } else { Some(c) };
                        if let Some((x, e)) = body.first().and_then(one) {
                            if var(e) == Some(lv) && refs(self.p, &body[1..], lv) == 0 && self.mine(x) {
                                if self.p.v(x).isnew || refs(self.p, &whole, x) == self.cnt.get(&x).copied().unwrap_or(0) {
                                    lv = x;
                                    self.p.vm(lv).loopvar = true;
                                    body.remove(0);
                                }
                            }
                        }
                        out.push(S::ForNum(lv, a, bb, c, body));
                        return;
                    }
                    let lv = self.temp(Some("i"));
                    self.p.vm(lv).loopvar = true;
                    body.insert(0, set(i, evar(lv)));
                    out.push(S::ForNum(lv, evar(i), evar(lim), Some(evar(st)), body));
                    return;
                }
            }
            let c = self.forcond(v, out);
            let mut n = vec![S::If(c, x, ex)];
            n.extend(b.drain(1..));
            b = self.clean(n, true);
        }
        let mut b = self.loops(b);
        // generic for:  a,b = f(s,c); if a == nil then break; c = a
        if let Some(g) = self.generic(&b, out) {
            out.push(g);
            return;
        }
        if let Some(S::If(c, x, y)) = b.first() {
            if matches!(x[..], [S::Break]) && y.is_empty() {
                let c = neg(c);
                b.remove(0);
                out.push(S::While(b, c));
                return;
            }
        }
        if let Some(S::If(c, x, y)) = b.last() {
            if matches!(x[..], [S::Break]) && y.is_empty() && !hascont(&b[..b.len() - 1]) {
                let c = c.clone();
                b.pop();
                out.push(S::Repeat(b, c));
                return;
            }
        }
        if b.len() >= 2 && matches!(b.last(), Some(S::Break)) {
            let k = b.len() - 2;
            if let S::If(c, x, y) = &b[k] {
                if y.is_empty() && matches!(x.last(), Some(S::Continue)) {
                    let (c, x) = (c.clone(), x[..x.len() - 1].to_vec());
                    if x.is_empty() && !hascont(&b[..k]) {
                        b.truncate(k);
                        out.push(S::Repeat(b, neg(&c)));
                        return;
                    }
                    if k == 0 {
                        out.push(S::While(x, c));
                        return;
                    }
                }
            }
        }
        out.push(S::Loop(b));
    }

    fn generic(&mut self, b: &[S], out: &mut Vec<S>) -> Option<S> {
        let b: Vec<S> = b.iter().filter(|x| !matches!(one(x), Some((v, e)) if var(e) == Some(v))).cloned().collect();
        if b.len() < 2 {
            return None;
        }
        let (lhs, call): (Vec<V>, &E) = match &b[0] {
            S::Local(l, r) if r.len() == 1 => (l.clone(), &r[0]),
            S::Assign(l, r, _) if r.len() == 1 => (l.iter().map(lvar).collect::<Option<Vec<V>>>()?, &r[0]),
            _ => return None,
        };
        let call = if let X::One(c) = &call.k { c } else { call };
        let (fv, sv, cv) = match &call.k {
            X::Call(f, a, false) if a.len() == 2 => (var(f)?, var(&a[0])?, var(&a[1])?),
            _ => return None,
        };
        let mut j = 1;
        let mut ren: Vec<(V, V)> = vec![];
        // copies of results into registers
        while let Some(S::Assign(a, r, _)) = b.get(j) {
            if a.len() != r.len() || !a.iter().all(|x| lvar(x).is_some()) || !r.iter().all(|y| var(y).map_or(false, |y| lhs.contains(&y))) {
                break;
            }
            for (x, y) in a.iter().zip(r) {
                ren.push((var(y).unwrap(), lvar(x).unwrap()));
            }
            j += 1;
        }
        let isren = |v: V, ren: &[(V, V)]| ren.iter().any(|r| r.0 == lhs[0] && r.1 == v);
        let (c, early) = match b.get(j) {
            Some(S::If(c, x, y)) if y.is_empty() && matches!(x.last(), Some(S::Break)) => (c.clone(), x[..x.len() - 1].to_vec()),
            _ => return None,
        };
        if !early.is_empty() {
            let mut tv = HashSet::new();
            for x in &early {
                match x {
                    S::Assign(a, r, _) if a.len() == r.len() && r.iter().all(|y| y.is_const()) => {
                        for y in a {
                            tv.insert(lvar(y)?);
                        }
                    }
                    _ => return None,
                }
            }
            let u = usedin(self.p, &b[j + 1..]);
            if tv.iter().any(|v| u.contains(v) || [fv, sv, cv].contains(v) || lhs.contains(v)) || !onlybreak(&b[j + 1..], &tv) {
                return None;
            }
        }
        let first = match &c.k {
            X::Un("not ", a) => var(a)?,
            X::Bin("==", a, n) if matches!(n.k, X::Nil) => var(a)?,
            _ => return None,
        };
        if first != lhs[0] && !isren(first, &ren) {
            return None;
        }
        let mut rest: Vec<S> = b[j + 1..].to_vec();
        let mut k = 0;
        let mut upd = isren(cv, &ren);
        let mut pre: Vec<S> = vec![];
        while let Some((x, e)) = rest.get(k).and_then(one) {
            let y = match var(e) {
                Some(y) if y == first || lhs.contains(&y) || isren(y, &ren) => y,
                _ => break,
            };
            if x == cv {
                upd = true;
            } else {
                if y == cv {
                    rest[k] = set(x, evar(lhs[0]));
                }
                pre.push(rest[k].clone());
            }
            k += 1;
        }
        if !upd && !hascont(&rest) {
            let mut q = rest.len();
            let mut hit = None;
            while q > 0 {
                match &rest[q - 1] {
                    S::Assign(a, ..) if a.iter().all(|x| lvar(x).is_some()) => {
                        if a.len() == 1 && lvar(&a[0]) == Some(cv) {
                            hit = Some(q - 1);
                            break;
                        }
                    }
                    _ => break,
                }
                q -= 1;
            }
            if let Some(q) = hit {
                let y = if let S::Assign(_, r, _) = &rest[q] { var(&r[0]) } else { None };
                if let Some(y) = y {
                    if y == lhs[0] || isren(y, &ren) || pre.iter().any(|x| matches!(one(x), Some((v, e)) if v == y && var(e) == Some(lhs[0]))) {
                        rest.remove(q);
                        if !reads(self.p, &rest).contains(&cv) && !writes(&rest[k.min(rest.len())..]).contains(&y) {
                            upd = true;
                        }
                    }
                }
            }
        }
        if !upd {
            return None;
        }
        let rest: Vec<S> = rest[k.min(rest.len())..].to_vec();
        let mut vs: Vec<V> = vec![];
        for v in &lhs {
            let r: Vec<V> = ren.iter().filter(|x| x.0 == *v && x.1 != cv).map(|x| x.1).collect();
            if r.len() == 1 && self.p.v(*v).kind == b't' && refs(self.p, &rest, *v) == 0 && refs(self.p, &self.body, r[0]) == refs(self.p, &b, r[0]) {
                vs.push(r[0]);
            } else {
                for x in r {
                    pre.push(set(x, evar(*v)));
                }
                vs.push(*v);
            }
        }
        let w = writes(&rest);
        if w.contains(&fv) || w.contains(&sv) {
            return None;
        }
        if reads(self.p, &rest).contains(&cv) {
            pre.push(set(cv, evar(vs[0])));
        }
        // hoist initial values
        let mut init: Vec<(V, Option<E>)> = vec![];
        let mut q = out.len();
        while q > 0 && init.len() < 3 {
            let (l, r): (Vec<Option<V>>, &Vec<E>) = match &out[q - 1] {
                S::Local(l, r) => (l.iter().map(|x| Some(*x)).collect(), r),
                S::Assign(l, r, _) => (l.iter().map(lvar).collect(), r),
                _ => break,
            };
            if !l.iter().all(|x| x.map_or(false, |x| [fv, sv, cv].contains(&x) && !init.iter().any(|i| i.0 == x))) {
                break;
            }
            let l: Vec<V> = l.into_iter().flatten().collect();
            if r.len() == l.len() {
                for (x, y) in l.iter().zip(r) {
                    init.retain(|i| i.0 != *x);
                    init.push((*x, Some(y.clone())));
                }
            } else if r.len() == 1 && l == [fv, sv, cv] {
                init = vec![(fv, Some(r[0].clone())), (sv, None), (cv, None)];
            } else {
                break;
            }
            q -= 1;
        }
        let mut used: Vec<(V, V)> = vec![];
        let mut k = 0;
        while k < pre.len() {
            if let Some((x, y)) = one(&pre[k]).and_then(|(x, e)| var(e).map(|y| (x, y))) {
                if vs.contains(&y)
                    && self.p.v(y).kind == b't'
                    && x != cv
                    && !vs.contains(&x)
                    && !used.iter().any(|u| u.0 == y)
                    && refs(self.p, &rest, y) == 0
                    && refs(self.p, &self.body, x) == refs(self.p, &b, x)
                {
                    used.push((y, x));
                    let n = vs.iter().position(|v| *v == y).unwrap();
                    vs[n] = x;
                    pre.remove(k);
                    continue;
                }
                if let Some(u) = used.iter().find(|u| u.0 == y) {
                    pre[k] = set(x, evar(u.1));
                }
            }
            k += 1;
        }
        for v in &vs {
            self.p.vm(*v).loopvar = true;
        }
        let mut body = pre;
        body.extend(rest);
        let n = early.len();
        for (i, s) in early.into_iter().enumerate() {
            out.insert(q + i, s);
        }
        q += n;
        let get = |v: V| init.iter().find(|i| i.0 == v).map(|i| i.1.clone());
        if init.len() == 3 {
            if let Some(Some(f0)) = get(fv) {
                out.truncate(q);
                let mut e = vec![f0];
                if let (Some(Some(s)), Some(Some(c))) = (get(sv), get(cv)) {
                    e.push(s);
                    e.push(c);
                    while e.len() > 1 && matches!(e.last().unwrap().k, X::Nil) {
                        e.pop();
                    }
                }
                return Some(S::ForIn(vs, e, body));
            }
        }
        Some(S::ForIn(vs, vec![evar(fv), evar(sv), evar(cv)], body))
    }

    // ---- copies
    fn copies(&mut self, l: Vec<S>) -> Vec<S> {
        let nd = defcount(self.p, &l);
        self.cnt = count(self.p, &l);
        let mut nd = nd;
        self.copy1(l, &mut nd)
    }

    fn cn(&self, v: V) -> i32 {
        self.cnt.get(&v).copied().unwrap_or(0)
    }

    fn copy1(&mut self, l: Vec<S>, nd: &mut Count) -> Vec<S> {
        let mut l = l;
        let mut i = 0;
        while i < l.len() {
            let s = std::mem::replace(&mut l[i], S::Trap);
            let mut s = self.nested(s, &mut |s, b| s.copy1(b, nd));
            if let S::If(c, a, b) = &s {
                if let (Some(cv), [a], [b]) = (var(c), &a[..], &b[..]) {
                    if let (Some((v, x)), Some((w, y))) = (one(a), one(b)) {
                        if v == w {
                            let is = |e: &E| var(e).map_or(false, |e| self.p.rep(e) == self.p.rep(cv));
                            let z = if is(y) {
                                Some(mk(X::And(c.clone(), x.clone())))
                            } else if is(x) {
                                Some(mk(X::Or(c.clone(), y.clone())))
                            } else {
                                None
                            };
                            if let Some(z) = z {
                                let t = self.p.rep(v);
                                *nd.entry(t).or_insert(0) -= 1;
                                *self.cnt.entry(t).or_insert(0) -= 1;
                                *self.cnt.entry(self.p.rep(cv)).or_insert(0) -= 1;
                                s = set(v, z);
                            }
                        }
                    }
                }
            }
            l[i] = s;
            let cand = match &l[i] {
                S::Local(a, r) if a.len() == 1 && r.len() == 1 => Some((self.p.rep(a[0]), r[0].clone())),
                s => one(s).map(|(v, e)| (self.p.rep(v), e.clone())),
            };
            if let (Some((v, e)), true) = (cand, i + 1 < l.len()) {
                let x = self.p.v(v);
                if x.owner == self.f.serial && !x.param && !x.loopvar && nd.get(&v).copied().unwrap_or(0) == 1 && self.cn(v) == 2 && self.fits(&l[i + 1], v, &e) {
                    let n = l.remove(i + 1);
                    l[i] = self.subst(n, v, &e);
                    i = i.saturating_sub(1);
                    continue;
                }
            }
            i += 1;
        }
        l
    }

    /// can the only use of v in statement n be replaced by e?
    fn fits(&self, n: &S, v: V, e: &E) -> bool {
        if !matches!(n, S::If(..) | S::Assign(..) | S::Local(..) | S::Return(..) | S::Call(_)) {
            return false;
        }
        if svars(self.p, n).iter().filter(|x| **x == v).count() != 1 {
            return false;
        }
        fn caps(e: &E, p: &Prog, v: V) -> bool {
            match &e.k {
                X::Func(_, c) => c.borrow().iter().any(|x| p.rep(*x) == v),
                k => kids(k).into_iter().any(|x| caps(x, p, v)),
            }
        }
        if heads(n).into_iter().any(|x| caps(x, self.p, v)) {
            return false;
        }
        let first = self.leftmost(n, v);
        let logic = matches!(e.k, X::And(..) | X::Or(..));
        let mut ok = matches!(e.k, X::Var(_)) || first && self.p.v(v).kind == b't' && !matches!(e.k, X::Func(..) | X::Tab(..));
        if first && logic && !matches!(n, S::Call(_)) {
            ok = true;
        }
        if let S::Assign(l, ..) = n {
            if l.iter().any(|x| lvar(x).is_none()) {
                let simple = |e: &E| e.is_const() || matches!(e.k, X::Var(_));
                let tame = l.len() == 1
                    && match &l[0] {
                        L::Idx(a, b) => simple(a) && simple(b),
                        L::GlobX(a) => simple(a),
                        _ => true,
                    };
                if !(first && logic && tame) {
                    ok = false;
                }
            }
        }
        ok
    }

    fn leftmost(&self, s: &S, v: V) -> bool {
        let mut x = match s {
            S::If(e, ..) | S::Call(e) => Some(e),
            S::Assign(_, r, _) | S::Local(_, r) | S::Return(r, _) => r.first(),
            _ => None,
        };
        while let Some(e) = x {
            x = match &e.k {
                X::Var(w) => return self.p.rep(*w) == v,
                X::Bin(_, a, _) | X::Un(_, a) | X::And(a, _) | X::Or(a, _) | X::Idx(a, _) | X::Call(a, ..) | X::MCall(a, ..) | X::Ifx(a, ..) | X::One(a) => Some(a),
                _ => None,
            };
        }
        false
    }

    fn subst(&self, s: S, v: V, e: &E) -> S {
        let f = |x: V| if self.p.rep(x) == v { Some(e.clone()) } else { None };
        let g = |x: &E| replace(x, &f);
        match s {
            S::If(c, a, b) => S::If(g(&c), a, b),
            S::Assign(l, r, n) => S::Assign(l, r.iter().map(g).collect(), n),
            S::Local(l, r) => S::Local(l, r.iter().map(g).collect()),
            S::Return(r, o) => S::Return(r.iter().map(g).collect(), o),
            S::Call(c) => S::Call(g(&c)),
            s => s,
        }
    }

    /// v = x  if v then v = y end  ->  v = x and y   (and the same for or)
    fn logic(&mut self, l: Vec<S>) -> Vec<S> {
        fn single<'b>(p: &Prog, b: &'b [S]) -> Option<(V, &'b E)> {
            match b {
                [s] => one(s).map(|(v, e)| (p.rep(v), e)),
                _ => None,
            }
        }
        let mut out: Vec<S> = vec![];
        for s in l {
            let s = self.nested(s, &mut |s, b| s.logic(b));
            if let S::If(c, a, b) = &s {
                let (mut c, mut pos) = (c, true);
                while let X::Un("not ", x) = &c.k {
                    c = x;
                    pos = !pos;
                }
                if let Some(cv) = var(c).map(|v| self.p.rep(v)) {
                    let isv = |e: &E, v: V| var(e).map_or(false, |x| self.p.rep(x) == v);
                    let (va, vb) = (single(self.p, a), single(self.p, b));
                    if let (Some((v, y)), true, Some(prev)) = (va, b.is_empty(), out.last()) {
                        let t = match prev {
                            S::Local(l, r) if l.len() == 1 && r.len() == 1 => Some((self.p.rep(l[0]), r[0].clone())),
                            s => one(s).map(|(v, e)| (self.p.rep(v), e.clone())),
                        };
                        if let Some((t, x0)) = t {
                            fn caps(e: &E, p: &Prog, v: V) -> bool {
                                match &e.k {
                                    X::Func(_, c) => c.borrow().iter().any(|x| p.rep(*x) == v),
                                    k => kids(k).into_iter().any(|x| caps(x, p, v)),
                                }
                            }
                            if t == v && (cv == v || isv(&x0, cv)) && self.mine(v) && !caps(y, self.p, v) && !x0.is_const() {
                                let mut y = y.clone();
                                if y.reads.iter().any(|q| self.p.rep(*q) == v) && matches!(x0.k, X::Var(_)) {
                                    y = replace(&y, &|x| if self.p.rep(x) == v { Some(x0.clone()) } else { None });
                                }
                                if !evars(self.p, &y).contains(&v) {
                                    let z = if pos { mk(X::And(x0, y)) } else { mk(X::Or(x0, y)) };
                                    match out.last_mut().unwrap() {
                                        S::Local(_, r) | S::Assign(_, r, _) => *r = vec![z],
                                        _ => {}
                                    }
                                    if let Some(S::Assign(_, _, n)) = out.last_mut() {
                                        *n = false;
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    if let (Some((v, y)), Some((w, x))) = (va, vb) {
                        if v == w && v != cv {
                            // c: v = y  else v = x
                            let (y, x) = if pos { (y, x) } else { (x, y) };
                            let z = if isv(x, cv) {
                                Some(mk(X::And(c.clone(), y.clone())))
                            } else if isv(y, cv) {
                                Some(mk(X::Or(c.clone(), x.clone())))
                            } else {
                                None
                            };
                            if let Some(z) = z {
                                out.push(set(v, z));
                                continue;
                            }
                        }
                    }
                }
            }
            out.push(s);
        }
        out
    }

    /// simpler conditions and shorter forms
    fn tidy(&mut self, l: Vec<S>) -> Vec<S> {
        let mut out: Vec<S> = vec![];
        for s in l {
            let s = self.nested(s, &mut |s, b| s.tidy(b));
            match s {
                S::If(c, a, mut b) => {
                    let c = simple(&c);
                    // local v ... else v = nil end
                    if let (Some(S::Local(vs, e)), [x]) = (out.last(), &b[..]) {
                        if let (true, Some((w, X::Nil))) = (e.is_empty(), one(x).map(|(w, e)| (w, &e.k))) {
                            if vs.iter().any(|v| self.p.rep(*v) == self.p.rep(w)) {
                                b.clear();
                            }
                        }
                    }
                    // nothing to decide
                    if let X::Bool(v) = c.k {
                        let l = if v { a } else { b };
                        let stop = ends(&l);
                        out.extend(l);
                        if stop {
                            return out;
                        }
                        continue;
                    }
                    if b.is_empty() {
                        // if a then if b then ... end end
                        if let [S::If(d, x, y)] = &a[..] {
                            if y.is_empty() {
                                let (d, x) = (d.clone(), x.clone());
                                out.push(S::If(mk(X::And(c, d)), x, vec![]));
                                continue;
                            }
                        }
                        // if not v then v = default end
                        if let (X::Un("not ", v), [s]) = (&c.k, &a[..]) {
                            if let (Some(v), Some((w, e))) = (var(v), one(s)) {
                                let plain = matches!(e.k, X::Num(_) | X::Str(_) | X::Bool(true)) || matches!(&e.k, X::Tab(l, _) if l.is_empty());
                                if self.p.rep(v) == self.p.rep(w) && plain {
                                    out.push(set(w, mk(X::Or(evar(v), e.clone()))));
                                    continue;
                                }
                            }
                        }
                    }
                    out.push(S::If(c, a, b));
                }
                S::While(a, c) => out.push(S::While(a, simple(&c))),
                S::Repeat(a, c) => out.push(S::Repeat(a, simple(&c))),
                s => out.push(s),
            }
        }
        out
    }

    /// loop variables that nobody reads
    fn idle(&mut self, l: &[S]) {
        let mut v = vec![];
        visit(l, &mut |s| {
            if let S::ForIn(vs, _, b) = s {
                v.extend(vs.iter().copied().filter(|x| refs(self.p, b, *x) == 0));
            }
        });
        for x in v {
            self.p.vm(x).hint = Some("_".into());
        }
    }

    /// variables that a nested function assigns
    fn childsets(&mut self, l: &[S]) -> HashSet<V> {
        let mut fs: Vec<(u32, Vec<V>)> = vec![];
        fn go(e: &E, fs: &mut Vec<(u32, Vec<V>)>) {
            match &e.k {
                X::Func(p, c) => fs.push((*p, c.borrow().clone())),
                k => kids(k).into_iter().for_each(|x| go(x, fs)),
            }
        }
        visit(l, &mut |s| {
            heads(s).into_iter().for_each(|e| go(e, &mut fs));
            if let S::Repeat(_, e) = s {
                go(e, &mut fs);
            }
        });
        let mut r = HashSet::new();
        for (pid, c) in fs {
            for (j, v) in c.iter().enumerate() {
                if self.p.sets(pid, j as i64 + 1) {
                    r.insert(self.p.rep(*v));
                }
            }
        }
        r
    }

    /// local a = f(); local b = a   ->   one variable, when neither changes later
    fn aliases(&mut self, l: Vec<S>) -> Vec<S> {
        let mut l = l;
        let sets = self.childsets(&l);
        for _ in 0..12 {
            self.cnt = count(self.p, &l);
            let n = defcount(self.p, &l);
            let mut hit = false;
            self.alias1(&mut l, false, &n, &sets, &mut hit);
            if !hit {
                break;
            }
        }
        self.settle(&l, &mut vec![]);
        self.resolve(l)
    }

    fn alias1(&mut self, l: &mut Vec<S>, lp: bool, n: &Count, sets: &HashSet<V>, hit: &mut bool) {
        let mut i = 0;
        while i < l.len() {
            if matches!(l[i], S::Assign(..) | S::Local(..)) && i + 1 < l.len() && self.carry(l, i, n, sets) {
                *hit = true;
                continue;
            }
            match &mut l[i] {
                S::If(_, a, b) | S::ForTest(_, a, b) => {
                    self.alias1(a, lp, n, sets, hit);
                    self.alias1(b, lp, n, sets, hit);
                }
                S::Loop(a) | S::While(a, _) | S::Repeat(a, _) | S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => self.alias1(a, true, n, sets, hit),
                _ => {}
            }
            let pair = match &l[i] {
                S::Local(a, r) if a.len() == 1 && r.len() == 1 => var(&r[0]).map(|y| (Some(self.p.rep(a[0])), self.p.rep(y))),
                S::Assign(a, r, _) if a.len() == 1 && r.len() == 1 => var(&r[0]).map(|y| (lvar(&a[0]).map(|x| self.p.rep(x)), self.p.rep(y))),
                _ => None,
            };
            if let Some((x, y)) = pair {
                if x == Some(y) {
                    l.remove(i);
                    *self.cnt.entry(y).or_insert(0) -= 2;
                    *hit = true;
                    continue;
                }
                if let Some(x) = x {
                    if self.aliasok(x, y, n, sets)
                        && refs(self.p, &l[i + 1..], x) + 1 == self.cn(x)
                        && !(lp && self.p.v(x).captured && !self.p.v(y).param && !(self.p.steady && self.p.v(y).loopvar) && refs(self.p, l, y) != self.cn(y))
                    {
                        l.remove(i);
                        self.join(x, y);
                        if self.p.v(x).captured {
                            self.p.vm(y).captured = true;
                        }
                        self.hint(y, x);
                        *hit = true;
                        continue;
                    }
                }
            }
            i += 1;
        }
    }

    /// every use of a becomes b, one statement with both is gone
    fn join(&mut self, a: V, b: V) {
        let c = self.cn(a) + self.cn(b) - 2;
        self.cnt.insert(b, c);
        self.cnt.remove(&a);
        self.p.vm(a).alias = Some(b);
    }

    fn hint(&mut self, to: V, from: V) {
        if self.p.v(to).hint.is_none() {
            self.p.vm(to).hint = self.p.v(from).hint.clone();
        }
    }

    /// local a = f(); b = a; use(a); use(b)   ->   b = f(); use(b)
    fn carry(&mut self, l: &mut Vec<S>, i: usize, n: &Count, sets: &HashSet<V>) -> bool {
        let (y, e) = match &l[i] {
            S::Local(a, r) if a.len() == 1 && r.len() == 1 => (self.p.rep(a[0]), r[0].clone()),
            s => match one(s) {
                Some((v, e)) => (self.p.rep(v), e.clone()),
                None => return false,
            },
        };
        let x = match one(&l[i + 1]) {
            Some((x, e)) if var(e).map(|v| self.p.rep(v)) == Some(y) => self.p.rep(x),
            _ => return false,
        };
        let yv = self.p.v(y);
        if x == y || n.get(&y).copied().unwrap_or(0) != 1 || yv.captured || yv.param || yv.loopvar || yv.up != Up::No || sets.contains(&y) || !self.mine(y) {
            return false;
        }
        let xv = self.p.v(x);
        if !self.mine(x) || xv.loopvar || xv.up != Up::No || sets.contains(&x) || !self.p.steady && evars(self.p, &e).contains(&x) {
            return false;
        }
        if refs(self.p, &l[i + 1..], y) + 1 != self.cn(y) {
            return false;
        }
        let mut last = i + 1;
        for j in i + 2..l.len() {
            if refs(self.p, std::slice::from_ref(&l[j]), y) != 0 {
                last = j;
            }
        }
        if last >= i + 2 && writes(&l[i + 2..=last]).iter().any(|v| self.p.rep(*v) == x) {
            return false;
        }
        l[i] = set(x, e);
        self.hint(x, y);
        l.remove(i + 1);
        self.join(y, x);
        true
    }

    fn aliasok(&self, x: V, y: V, n: &Count, sets: &HashSet<V>) -> bool {
        let (a, b) = (self.p.v(x), self.p.v(y));
        if !self.mine(x) || !self.mine(y) || a.up != Up::No || b.up != Up::No || a.param || a.loopvar || sets.contains(&x) || sets.contains(&y) {
            return false;
        }
        let (nx, ny) = (n.get(&x).copied().unwrap_or(0), n.get(&y).copied().unwrap_or(0));
        nx == 1 && (ny == 1 || b.param && ny == 0 || b.loopvar && ny == 5) && !a.sticky && !b.sticky
    }

    /// closures refer to the joined variables directly
    fn settle(&self, l: &[S], _seen: &mut Vec<u32>) {
        fn go(p: &Prog, e: &E) {
            match &e.k {
                X::Func(_, c) => c.borrow_mut().iter_mut().for_each(|v| *v = p.rep(*v)),
                k => kids(k).into_iter().for_each(|x| go(p, x)),
            }
        }
        visit(l, &mut |s| {
            heads(s).into_iter().for_each(|e| go(self.p, e));
            if let S::Repeat(_, e) = s {
                go(self.p, e);
            }
        });
    }

    fn resolve(&self, l: Vec<S>) -> Vec<S> {
        let p = &*self.p;
        let f = |v: V| if p.v(v).alias.is_some() { Some(evar(p.rep(v))) } else { None };
        let g = |e: &E| replace(e, &f);
        let many = |r: &Vec<E>| r.iter().map(g).collect::<Vec<E>>();
        let vs = |l: &Vec<V>| l.iter().map(|v| p.rep(*v)).collect::<Vec<V>>();
        l.into_iter()
            .map(|s| match s {
                S::Local(l, r) => S::Local(vs(&l), many(&r)),
                S::Assign(l, r, n) => S::Assign(
                    l.into_iter()
                        .map(|x| match x {
                            L::Var(v) => L::Var(p.rep(v)),
                            L::GlobX(e) => L::GlobX(g(&e)),
                            L::Idx(a, b) => L::Idx(g(&a), g(&b)),
                            x => x,
                        })
                        .collect(),
                    many(&r),
                    n,
                ),
                S::Call(e) => S::Call(g(&e)),
                S::Return(r, o) => S::Return(many(&r), o),
                S::If(c, a, b) => S::If(g(&c), self.resolve(a), self.resolve(b)),
                S::Loop(a) => S::Loop(self.resolve(a)),
                S::While(a, c) => S::While(self.resolve(a), g(&c)),
                S::Repeat(a, c) => S::Repeat(self.resolve(a), g(&c)),
                S::ForNum(v, a, b, c, d) => S::ForNum(p.rep(v), g(&a), g(&b), c.as_ref().map(g), self.resolve(d)),
                S::ForIn(v, e, d) => S::ForIn(vs(&v), many(&e), self.resolve(d)),
                s => s,
            })
            .collect()
    }

    // ---- declarations
    fn declare(&mut self, body: &mut Vec<S>) {
        type Path = Vec<(usize, u8)>;
        struct Info {
            paths: Vec<(V, Path)>,
            at: HashMap<V, usize>,
            loops: HashMap<Path, Vec<Path>>,
            lists: Vec<Path>,
            nodecl: Vec<V>,
        }
        impl Info {
            fn note(&mut self, v: V, p: &Path) {
                match self.at.get(&v) {
                    Some(i) => {
                        let q = &mut self.paths[*i].1;
                        let n = q.iter().zip(p).take_while(|(a, b)| a == b).count();
                        q.truncate(n);
                    }
                    None => {
                        self.at.insert(v, self.paths.len());
                        self.paths.push((v, p.clone()));
                    }
                }
            }
            fn go(&mut self, pr: &Prog, l: &[S], path: Path, loops: Vec<Path>) {
                self.lists.push(path.clone());
                self.loops.insert(path.clone(), loops.clone());
                for (n, s) in l.iter().enumerate() {
                    for v in svars(pr, s) {
                        self.note(v, &path);
                    }
                    let sub = |k: u8| {
                        let mut p = path.clone();
                        p.push((n, k));
                        p
                    };
                    match s {
                        S::If(_, a, b) | S::ForTest(_, a, b) => {
                            self.go(pr, a, sub(0), loops.clone());
                            self.go(pr, b, sub(1), loops.clone());
                        }
                        S::Loop(a) | S::While(a, _) | S::Repeat(a, _) | S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => {
                            let p = sub(0);
                            match s {
                                S::Repeat(_, e) => evars(pr, e).into_iter().for_each(|v| self.note(v, &p)),
                                S::ForNum(v, ..) => self.nodecl.push(*v),
                                S::ForIn(v, ..) => self.nodecl.extend(v),
                                _ => {}
                            }
                            let mut l = loops.clone();
                            l.push(p.clone());
                            self.go(pr, a, p, l);
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut inf = Info { paths: vec![], at: HashMap::new(), loops: HashMap::new(), lists: vec![], nodecl: vec![] };
        inf.go(self.p, body, vec![], vec![]);
        for v in &inf.nodecl {
            self.p.vm(*v).nodecl = true;
        }
        let mut paths = inf.paths;
        let mut top: HashMap<Path, usize> = HashMap::new();
        for (v, p) in &paths {
            let x = self.p.v(*v);
            if self.mine(*v) && x.up == Up::No && !x.nodecl {
                *top.entry(p.clone()).or_insert(0) += 1;
            }
        }
        if top.keys().any(|p| (0..=p.len()).map(|n| top.get(&p[..n]).copied().unwrap_or(0)).sum::<usize>() > 140) {
            self.mergeregs(&mut paths, None);
        } else {
            let c = count(self.p, body);
            let n = defcount(self.p, body);
            let only: HashSet<V> = paths.iter().map(|x| x.0).filter(|v| c.get(v) == n.get(v)).collect();
            self.mergeregs(&mut paths, Some(only));
        }
        let carried = self.carried(body, &inf.lists);
        let mut need: Vec<(Path, Vec<V>)> = vec![];
        for (v, p) in &paths {
            let x = self.p.v(*v);
            if x.param || x.up != Up::No || x.nodecl || !self.mine(*v) {
                continue;
            }
            let mut p = p.clone();
            if self.f.forcetop {
                p = vec![];
            } else {
                let mut hop = 0;
                for lp in inf.loops[&p].iter().rev() {
                    let up = lp[..lp.len() - 1].to_vec();
                    if x.sticky && (!x.closed || hop == 0) {
                        p = up;
                        hop += 1;
                    } else if carried.contains(&(*v, lp.clone())) || x.captured && !x.isnew && x.kind == b'r' && self.f.undef.contains(v) {
                        p = up;
                    } else {
                        break;
                    }
                }
            }
            match need.iter_mut().find(|n| n.0 == p) {
                Some(n) => n.1.push(*v),
                None => need.push((p, vec![*v])),
            }
        }
        // insert deepest first so indexes stay valid
        need.sort_by_key(|x| std::cmp::Reverse(x.0.len()));
        for (path, vs) in need {
            let mut first: HashMap<V, usize> = HashMap::new();
            {
                let l = at(body, &path);
                for (n, s) in l.iter().enumerate() {
                    visit(std::slice::from_ref(s), &mut |x| {
                        for v in allvars(self.p, x) {
                            first.entry(v).or_insert(n);
                        }
                    });
                }
            }
            let mut byn: BTreeMap<usize, Vec<V>> = BTreeMap::new();
            for v in vs {
                byn.entry(first.get(&v).copied().unwrap_or(0)).or_default().push(v);
            }
            let l = at(body, &path);
            for (n, group) in byn.into_iter().rev() {
                match l.get(n) {
                    Some(S::Local(a, _)) => {
                        let g: Vec<V> = group.into_iter().filter(|v| !a.contains(v)).collect();
                        if !g.is_empty() {
                            l.insert(n, S::Local(g, vec![]));
                        }
                        continue;
                    }
                    Some(S::Assign(a, r, _)) if a.iter().all(|x| lvar(x).is_some()) => {
                        let lv: Vec<V> = a.iter().map(|x| self.p.rep(lvar(x).unwrap())).collect();
                        let rd: Vec<V> = r.iter().flat_map(|e| evars(self.p, e)).collect();
                        let distinct: HashSet<V> = lv.iter().copied().collect();
                        if lv.iter().all(|v| group.contains(v)) && distinct.len() == lv.len() {
                            let new = if !lv.iter().any(|v| rd.contains(v)) {
                                Some(S::Local(lv.clone(), r.clone()))
                            } else if lv.len() == 1 && matches!(r[0].k, X::Func(..)) {
                                Some(S::LocalFunc(lv[0], r[0].clone()))
                            } else {
                                None
                            };
                            if let Some(s) = new {
                                l[n] = s;
                                let g: Vec<V> = group.into_iter().filter(|v| !lv.contains(v)).collect();
                                if !g.is_empty() {
                                    l.insert(n, S::Local(g, vec![]));
                                }
                                continue;
                            }
                        }
                        l.insert(n, S::Local(group, vec![]));
                    }
                    _ => {
                        let n = n.min(l.len());
                        l.insert(n, S::Local(group, vec![]));
                    }
                }
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn mergeregs(&mut self, paths: &mut Vec<(V, Vec<(usize, u8)>)>, only: Option<HashSet<V>>) {
        for v in &self.f.params {
            if !paths.iter().any(|x| x.0 == *v) {
                paths.push((*v, vec![]));
            }
        }
        let pos: HashMap<V, i64> = paths.iter().enumerate().map(|(n, x)| (x.0, if self.p.v(x.0).param { -1 } else { n as i64 })).collect();
        let mut by: Vec<((u8, i64), Vec<(V, Vec<(usize, u8)>)>)> = vec![];
        let mut ix: HashMap<(u8, i64), usize> = HashMap::new();
        for (v, p) in paths.iter() {
            let x = self.p.v(*v);
            if self.mine(*v) && x.kind == b'r' && !x.isnew && !x.captured && x.up == Up::No && !x.nodecl {
                if let Some(k) = x.key {
                    let i = *ix.entry(k).or_insert_with(|| {
                        by.push((k, vec![]));
                        by.len() - 1
                    });
                    by[i].1.push((*v, p.clone()));
                }
            }
        }
        for (_, mut l) in by {
            l.sort_by_key(|x| (!self.p.v(x.0).param, x.1.len(), pos[&x.0]));
            let mut keep: Vec<(V, Vec<(usize, u8)>)> = vec![];
            for (v, p) in l {
                let mut found = None;
                if only.as_ref().map_or(true, |o| o.contains(&v)) {
                    found = keep.iter().rev().find(|(w, q)| p.starts_with(q) && pos[w] < pos[&v]).map(|x| x.0);
                }
                match found {
                    Some(w) => {
                        self.p.vm(v).alias = Some(w);
                        let (d, c) = (self.p.v(v).defs, self.p.v(v).captured);
                        let x = self.p.vm(w);
                        x.defs += d;
                        x.captured |= c;
                        if self.f.undef.contains(&v) {
                            self.f.undef.insert(w);
                        }
                        self.hint(w, v);
                    }
                    None => keep.push((v, p)),
                }
            }
        }
        paths.retain(|x| self.p.v(x.0).alias.is_none());
    }

    /// variables whose value flows around a loop: read before written in the body
    #[allow(clippy::type_complexity)]
    fn carried(&self, body: &mut Vec<S>, lists: &[Vec<(usize, u8)>]) -> HashSet<(V, Vec<(usize, u8)>)> {
        let mut res = HashSet::new();
        for p in lists {
            let (last, up) = match p.split_last() {
                Some(x) => x,
                None => continue,
            };
            let s = &at(body, up)[last.0];
            let (d, l): (HashSet<V>, &Vec<S>) = match s {
                S::Loop(a) | S::While(a, _) | S::Repeat(a, _) => (HashSet::new(), a),
                S::ForNum(v, _, _, _, a) => (HashSet::from([*v]), a),
                S::ForIn(v, _, a) => (v.iter().copied().collect(), a),
                _ => continue,
            };
            let mut bad = HashSet::new();
            let r = self.scan(l, d, &mut bad);
            if let S::Repeat(_, e) = s {
                self.using(e, &r.unwrap_or_default(), &mut bad, None);
            }
            for v in bad {
                res.insert((v, p.clone()));
            }
        }
        res
    }

    fn using(&self, e: &E, d: &HashSet<V>, bad: &mut HashSet<V>, okself: Option<&HashSet<V>>) {
        for v in evars(self.p, e) {
            if !d.contains(&v) && !okself.map_or(false, |o| o.contains(&v)) {
                bad.insert(v);
            }
        }
    }

    /// d: definitely assigned variables; None when flow leaves
    fn scan(&self, l: &[S], d: HashSet<V>, bad: &mut HashSet<V>) -> Option<HashSet<V>> {
        let mut d = d;
        for s in l {
            match s {
                S::Local(v, r) => {
                    r.iter().for_each(|e| self.using(e, &d, bad, None));
                    d.extend(v);
                }
                S::Assign(a, r, _) => {
                    for x in a {
                        match x {
                            L::Idx(o, k) => {
                                self.using(o, &d, bad, None);
                                self.using(k, &d, bad, None);
                            }
                            L::GlobX(k) => self.using(k, &d, bad, None),
                            _ => {}
                        }
                    }
                    let own: HashSet<V> = a.iter().filter_map(lvar).map(|v| self.p.rep(v)).collect();
                    for e in r {
                        self.using(e, &d, bad, if matches!(e.k, X::Func(..)) { Some(&own) } else { None });
                    }
                    d.extend(own);
                }
                S::Call(e) => self.using(e, &d, bad, None),
                S::Return(r, _) => {
                    r.iter().for_each(|e| self.using(e, &d, bad, None));
                    return None;
                }
                S::Break | S::Continue | S::Trap => return None,
                S::If(..) | S::ForTest(..) => {
                    let (a, b) = match s {
                        S::If(c, a, b) => {
                            self.using(c, &d, bad, None);
                            (a, b)
                        }
                        S::ForTest(v, a, b) => {
                            bad.extend(v.iter().map(|v| self.p.rep(*v)).filter(|v| !d.contains(v)));
                            (a, b)
                        }
                        _ => unreachable!(),
                    };
                    d = match (self.scan(a, d.clone(), bad), self.scan(b, d.clone(), bad)) {
                        (None, None) => return None,
                        (Some(a), None) => a,
                        (None, Some(b)) => b,
                        (Some(a), Some(b)) => a.intersection(&b).copied().collect(),
                    };
                }
                S::While(a, c) => {
                    self.using(c, &d, bad, None);
                    self.scan(a, d.clone(), bad);
                }
                S::Loop(a) => {
                    self.scan(a, d.clone(), bad);
                    if !hasbreak(a) {
                        return None;
                    }
                }
                S::Repeat(a, c) => {
                    let x = self.scan(a, d.clone(), bad);
                    self.using(c, x.as_ref().unwrap_or(&d), bad, None);
                    if let (Some(x), false) = (x, hasbreak(a)) {
                        d = x;
                    }
                }
                S::ForNum(v, a, b, c, l) => {
                    [a, b].into_iter().chain(c).for_each(|e| self.using(e, &d, bad, None));
                    let mut q = d.clone();
                    q.insert(*v);
                    self.scan(l, q, bad);
                }
                S::ForIn(v, r, l) => {
                    r.iter().for_each(|e| self.using(e, &d, bad, None));
                    let mut q = d.clone();
                    q.extend(v);
                    self.scan(l, q, bad);
                }
                S::LocalFunc(..) => {}
            }
        }
        Some(d)
    }

    /// local x  x = 1   ->   local x = 1
    fn pretty(&mut self, l: &mut Vec<S>) {
        let mut i = 0;
        while i < l.len() {
            match &mut l[i] {
                S::If(_, a, b) | S::ForTest(_, a, b) => {
                    self.pretty(a);
                    self.pretty(b);
                }
                S::Loop(a) | S::While(a, _) | S::Repeat(a, _) | S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => self.pretty(a),
                _ => {}
            }
            let v = match &l[i] {
                S::Local(a, r) if a.len() == 1 && (r.is_empty() || r.len() == 1 && matches!(r[0].k, X::Nil)) => Some(self.p.rep(a[0])),
                _ => None,
            };
            if let Some(v) = v {
                let new = match l.get(i + 1).and_then(one) {
                    Some((x, e)) if self.p.rep(x) == v => {
                        if matches!(e.k, X::Func(..)) {
                            Some(S::LocalFunc(v, e.clone()))
                        } else if !evars(self.p, e).contains(&v) {
                            Some(S::Local(vec![v], vec![e.clone()]))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(s) = new {
                    l[i] = s;
                    l.remove(i + 1);
                    continue;
                }
                if let S::Local(_, r) = &mut l[i] {
                    r.clear();
                }
            }
            i += 1;
        }
    }

    /// Luau allows 200 locals: the ones that do not fit live in a table
    fn spill(&mut self, body: &mut Vec<S>) {
        let n = self.f.params.len() + 1;
        self.spill1(body, n, false);
        if let Some(v) = self.f.spilled {
            body.insert(0, S::Local(vec![v], vec![mk(X::Tab(vec![], false))]));
        }
    }

    fn spill1(&mut self, l: &mut [S], n: usize, lp: bool) {
        let mut n = n;
        for s in l {
            let vs = match s {
                S::Local(v, _) => v.clone(),
                S::LocalFunc(v, _) => vec![*v],
                S::If(_, a, b) => {
                    self.spill1(a, n, lp);
                    self.spill1(b, n, lp);
                    continue;
                }
                S::Loop(a) | S::While(a, _) | S::Repeat(a, _) => {
                    self.spill1(a, n, true);
                    continue;
                }
                S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => {
                    self.spill1(a, n + 4, true);
                    continue;
                }
                _ => continue,
            };
            if n + vs.len() > 150 && !lp {
                let home = match self.f.spilled {
                    Some(h) => h,
                    None => {
                        let h = self.p.var(b't', None, 0);
                        self.p.vm(h).hint = Some("store".into());
                        self.f.spilled = Some(h);
                        h
                    }
                };
                for v in &vs {
                    let v = self.p.rep(*v);
                    self.p.vm(v).up = Up::In(home);
                }
                let r = match s {
                    S::Local(_, r) if !r.is_empty() => r.clone(),
                    S::LocalFunc(_, e) => vec![e.clone()],
                    _ => vec![mk(X::Nil)],
                };
                *s = S::Assign(vs.into_iter().map(L::Var).collect(), r, false);
            } else {
                n += vs.len();
            }
        }
    }
}

fn nots(e: &E) -> i32 {
    matches!(e.k, X::Un("not ", _)) as i32 + kids(&e.k).into_iter().map(nots).sum::<i32>()
}

/// the same condition with fewer brackets and nots
fn simple(e: &E) -> E {
    match &e.k {
        X::Un("not ", a) => {
            let a = simple(a);
            match &a.k {
                X::And(x, y) | X::Or(x, y) => {
                    let (x, y) = (simple(&neg(x)), simple(&neg(y)));
                    let r = if matches!(a.k, X::And(..)) { mk(X::Or(x, y)) } else { mk(X::And(x, y)) };
                    if nots(&r) <= nots(&a) {
                        return r;
                    }
                    mk(X::Un("not ", a))
                }
                _ => neg(&a),
            }
        }
        X::And(a, b) => mk(X::And(simple(a), simple(b))),
        X::Or(a, b) => mk(X::Or(simple(a), simple(b))),
        X::Bin(op @ ("==" | "~="), a, b) => {
            let same = match (&a.k, &b.k) {
                (X::Str(x), X::Str(y)) => x == y,
                (X::Num(x), X::Num(y)) if x.val().is_some() && y.val().is_some() => x == y,
                _ => return e.clone(),
            };
            mk(X::Bool(same == (*op == "==")))
        }
        _ => e.clone(),
    }
}

/// the statement list at a path
fn at<'b>(l: &'b mut Vec<S>, p: &[(usize, u8)]) -> &'b mut Vec<S> {
    let mut l = l;
    for (n, k) in p {
        l = match &mut l[*n] {
            S::If(_, a, b) | S::ForTest(_, a, b) => {
                if *k == 0 {
                    a
                } else {
                    b
                }
            }
            S::Loop(a) | S::While(a, _) | S::Repeat(a, _) | S::ForNum(_, _, _, _, a) | S::ForIn(_, _, a) => a,
            _ => unreachable!(),
        };
    }
    l
}
