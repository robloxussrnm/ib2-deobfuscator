//! one function: basic blocks -> expressions -> structured statements
use crate::expr::*;
use crate::flow::{each_op, map_ops};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub const NRES: i32 = 8;
pub const NVA: i32 = 20;

pub type Key = (u8, i64);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ref {
    Entry(Key),
    G(Id),
    S(Id),
    U(Id, usize),
    T(i64, u8),
}

#[derive(Clone, Copy, PartialEq)]
enum Occ {
    Use,
    Def,
    New,
    CSet,
    Cap,
}

#[derive(Clone, PartialEq)]
pub enum Term {
    Trap,
    Ret(Vec<O>),
    Jmp(usize),
    Br(O, usize, usize),
    For([Key; 3], usize, usize, i64),
}

#[derive(Clone)]
pub struct Edge {
    pub to: i64,
    pub args: Vec<(i32, O)>,
}

impl Edge {
    fn get(&self, i: i32) -> Option<&O> {
        self.args.iter().find(|x| x.0 == i).map(|x| &x.1)
    }
    fn set(&mut self, i: i32, o: O) {
        match self.args.iter_mut().find(|x| x.0 == i) {
            Some(x) => x.1 = o,
            None => self.args.push((i, o)),
        }
    }
}

pub struct Block {
    pub ins: Vec<Ev>,
    pub term: Term,
    pub params: Vec<(i32, Id)>,
    pub preds: Vec<(i64, usize)>,
    pub stmts: Vec<S>,
    pub cond: Option<E>,
    pub left: Vec<(i32, E)>,
}

/// how a finished condition is put together once its left operand is known
#[derive(Clone)]
enum Tree {
    Cond(bool, E),
    /// None stands for the tested value itself
    Val(Option<E>, Option<E>),
    Three(E, E, bool),
}

type Tk = (Id, i32);
const OPEN: i32 = -1;

#[derive(Clone)]
enum Tmp {
    Var(V),
    Ex(E),
}

pub struct Func {
    pub serial: u32,
    pub d: Rc<Proto>,
    alias: HashMap<Tk, O>,
    pub blocks: OMap<Block>,
    pub es: Vec<Edge>,
    nb: i64,
    tmp: HashMap<Tk, Tmp>,
    log: Option<Vec<(Tk, Option<Tmp>)>>,
    trees: Vec<Tree>,
    pub ups: Vec<V>,
    pub entry: i64,
    pub webof: HashMap<Ref, V>,
    pub params: Vec<V>,
    pub undef: HashSet<V>,
    u: HashMap<Tk, i32>,
    openc: HashSet<Id>,
    mres: HashMap<Id, i32>,
    selfof: HashMap<Id, O>,
    selfname: HashMap<Id, String>,
    joined: HashMap<Id, Id>,
    phivar: HashMap<Id, V>,
    crossed: HashSet<Tk>,
    multi: HashSet<Id>,
    order: Vec<i64>,
    idx: HashMap<i64, usize>,
    kids: HashMap<i64, Vec<i64>>,
    tin: HashMap<i64, i32>,
    tout: HashMap<i64, i32>,
    looped: HashMap<i64, HashSet<i64>>,
    exitof: HashMap<i64, Option<i64>>,
    fwd: HashMap<i64, usize>,
    budget: i64,
    pub forcetop: bool,
    /// the return at the very end that the compiler adds
    end: Option<i64>,
    pub spilled: Option<V>,
    pub why: Option<String>,
}

fn key(kind: u8, k: i64) -> Key {
    if kind == b'c' {
        (b'r', k)
    } else {
        (kind, k)
    }
}

const BUILTIN: &str = " assert error getmetatable ipairs next pairs pcall print rawequal rawget rawlen rawset require select setmetatable tonumber tostring type typeof unpack warn xpcall loadstring newproxy gcinfo collectgarbage math string table coroutine bit32 utf8 os debug buffer vector task Vector3 Vector2 CFrame Color3 UDim UDim2 Instance Enum game workspace script wait spawn delay tick time TweenInfo Ray Rect NumberRange NumberSequence ColorSequence NumberSequenceKeypoint ColorSequenceKeypoint BrickColor Random Region3 RaycastParams OverlapParams DateTime Font Faces Axes ";
const LIBS: &str = " math string table coroutine bit32 utf8 os debug buffer vector task Vector3 Vector2 CFrame Color3 UDim UDim2 Instance TweenInfo Ray Rect NumberRange NumberSequence ColorSequence BrickColor Random Region3 RaycastParams OverlapParams DateTime Font ";

fn listed(l: &str, s: &str) -> bool {
    ident(s) && l.contains(&format!(" {} ", s))
}

fn pure(k: &K) -> bool {
    matches!(k, K::Get(..) | K::Un(..) | K::Clos(..) | K::Tab(..) | K::Bin(..))
}

struct Out {
    out: Vec<S>,
    pend: Vec<(Tk, E)>,
}

type Pred<'a> = &'a dyn Fn(&Func, &Prog, &E) -> bool;

impl Func {
    pub fn new(p: &mut Prog, pid: u32) -> Res<Func> {
        let d = p.protos.get(&pid).cloned().ok_or_else(|| format!("missing function {}", pid))?;
        p.serial += 1;
        Ok(Func {
            serial: p.serial,
            entry: d.entry,
            d,
            alias: HashMap::new(),
            blocks: OMap::new(),
            es: vec![],
            nb: 0,
            tmp: HashMap::new(),
            log: None,
            trees: vec![],
            ups: vec![],
            webof: HashMap::new(),
            params: vec![],
            undef: HashSet::new(),
            u: HashMap::new(),
            openc: HashSet::new(),
            mres: HashMap::new(),
            selfof: HashMap::new(),
            selfname: HashMap::new(),
            joined: HashMap::new(),
            phivar: HashMap::new(),
            crossed: HashSet::new(),
            multi: HashSet::new(),
            order: vec![],
            idx: HashMap::new(),
            kids: HashMap::new(),
            tin: HashMap::new(),
            tout: HashMap::new(),
            looped: HashMap::new(),
            exitof: HashMap::new(),
            fwd: HashMap::new(),
            budget: 0,
            forcetop: false,
            end: None,
            spilled: None,
            why: None,
        })
    }

    // ---- operands
    fn res(&self, o: &O) -> O {
        let mut o = o;
        while let O::V(i, n) = o {
            match self.alias.get(&(*i, *n)) {
                Some(x) => o = x,
                None => break,
            }
        }
        o.clone()
    }

    fn edge(&mut self, to: i64) -> usize {
        self.es.push(Edge { to, args: vec![] });
        self.es.len() - 1
    }

    // ---- build
    fn block(&mut self, id: Option<i64>) -> i64 {
        let id = id.unwrap_or_else(|| {
            self.nb += 1;
            -self.nb
        });
        self.blocks.insert(id, Block { ins: vec![], term: Term::Trap, params: vec![], preds: vec![], stmts: vec![], cond: None, left: vec![] });
        id
    }

    fn build(&mut self, p: &mut Prog) -> Res<()> {
        let d = self.d.clone();
        if let (true, Some((pc, r))) = (p.steady, d.code.iter().max_by_key(|c| c.0)) {
            if matches!(&r[..], [Run { ev, x: Exit::Ret(l), .. }] if ev.is_empty() && l.is_empty()) {
                self.end = Some(*pc);
            }
        }
        for (pc, runs) in &d.code {
            let b = self.block(Some(*pc));
            if let [Run { x: Exit::For(r, a, z), .. }] = &runs[..] {
                let (a, z) = (self.edge(*a), self.edge(*z));
                self.blocks.at_mut(b).term = Term::For([(b'r', r[0]), (b'r', r[1]), (b'r', r[2])], a, z, b);
                continue;
            }
            let l: Vec<&Run> = runs.iter().collect();
            self.tree(p, b, &l, 0, 0, &HashMap::new())?;
        }
        Ok(())
    }

    fn conv(&mut self, b: i64, e: &Ev, m: &HashMap<Id, Id>) {
        let k = if m.is_empty() { e.k.clone() } else { map_ops(&e.k, &mut |o| mapped(o, m)) };
        self.blocks.at_mut(b).ins.push(Ev { id: e.id, k });
    }

    fn exit(&mut self, p: &mut Prog, b: i64, x: &Exit, m: &HashMap<Id, Id>) {
        let t = match x {
            Exit::Ret(l) => {
                if l.iter().any(|o| matches!(o, O::X(_))) {
                    Term::Trap
                } else {
                    Term::Ret(l.iter().map(|o| mapped(o, m)).collect())
                }
            }
            Exit::Next(t) => Term::Jmp(self.edge(*t)),
            _ if p.marktraps => {
                p.errors += 1;
                let (n, c) = (p.newid(), p.newid());
                let s = |t: &str| O::Str(t.as_bytes().into());
                let ins = &mut self.blocks.at_mut(b).ins;
                ins.push(Ev { id: n, k: K::Getg(s("error")) });
                ins.push(Ev { id: c, k: K::Call(O::V(n, 0), vec![s("this part of the script could not be recovered"), O::Num(Num::I(0))]) });
                Term::Ret(vec![])
            }
            _ => Term::Trap,
        };
        self.blocks.at_mut(b).term = t;
    }

    fn norm(runs: &[&Run], depth: usize, idx: usize) -> Vec<(Vec<bool>, Vec<K>, Exit)> {
        let mut out = vec![];
        for r in runs {
            let mut ids: HashMap<Id, Id> = HashMap::new();
            let mut n = 0;
            let mut o = vec![];
            let mut skip = None;
            for (i, e) in r.ev.iter().enumerate() {
                // numbers that no real value has
                let me = -(1i64 << 50) - n;
                n += 1;
                if i == idx && matches!(e.k, K::Br(..)) {
                    skip = Some(e.id);
                    ids.remove(&e.id);
                    continue;
                }
                ids.insert(e.id, me);
                o.push(map_ops(&e.k, &mut |x| mapped(x, &ids)));
            }
            let _ = skip;
            let x = match &r.x {
                Exit::Ret(l) => Exit::Ret(l.iter().map(|x| mapped(x, &ids)).collect()),
                x => x.clone(),
            };
            out.push((r.dec[(depth + 1).min(r.dec.len())..].to_vec(), o, x));
        }
        out
    }

    fn tree(&mut self, p: &mut Prog, b: i64, runs: &[&Run], depth: usize, idx: usize, m: &HashMap<Id, Id>) -> Res<()> {
        let r = runs[0];
        let mut i = idx;
        while i < r.ev.len() && !matches!(r.ev[i].k, K::Br(..)) {
            self.conv(b, &r.ev[i], m);
            i += 1;
        }
        if i >= r.ev.len() {
            self.exit(p, b, &r.x, m);
            return Ok(());
        }
        if runs.iter().any(|x| x.dec.len() <= depth) {
            return Err("branch list".into());
        }
        let ts: Vec<&Run> = runs.iter().copied().filter(|x| x.dec[depth]).collect();
        let fs: Vec<&Run> = runs.iter().copied().filter(|x| !x.dec[depth]).collect();
        let same = |a: &[&Run], c: &[&Run]| -> bool {
            let (x, mut y) = (Self::norm(a, depth, i), Self::norm(c, depth, i));
            x.len() == y.len()
                && x.iter().all(|q| match y.iter().position(|z| z == q) {
                    Some(k) => {
                        y.remove(k);
                        true
                    }
                    None => false,
                })
        };
        if ts.is_empty() || fs.is_empty() || same(&ts, &fs) {
            let (keep, drop) = if ts.is_empty() { (&fs, &ts) } else { (&ts, &fs) };
            for x in drop {
                if let Some(base) = keep.iter().find(|y| y.dec[depth + 1..] == x.dec[depth + 1..]) {
                    for (a, q) in base.ev.iter().zip(&x.ev) {
                        if a.id != q.id {
                            for z in 0..=NRES {
                                self.alias.insert((q.id, z), O::V(a.id, z));
                            }
                        }
                    }
                }
            }
            return self.tree(p, b, keep, depth + 1, i + 1, m);
        }
        let c = match &r.ev[i].k {
            K::Br(c, _) => mapped(c, m),
            _ => O::Nil,
        };
        let (t, f) = (self.block(None), self.block(None));
        let (et, ef) = (self.edge(t), self.edge(f));
        self.blocks.at_mut(b).term = Term::Br(c, et, ef);
        for (g, nb) in [(ts, t), (fs, f)] {
            let mut m2 = m.clone();
            if !std::ptr::eq(g[0], r) {
                for (a, q) in r.ev[..i].iter().zip(&g[0].ev[..i.min(g[0].ev.len())]) {
                    if a.id != q.id {
                        let v = *m.get(&a.id).unwrap_or(&a.id);
                        m2.insert(q.id, v);
                    }
                }
            }
            self.tree(p, nb, &g, depth + 1, i + 1, &m2)?;
        }
        Ok(())
    }

    // ---- cfg helpers
    pub fn edges(&self, b: i64) -> Vec<usize> {
        match &self.blocks.at(b).term {
            Term::Jmp(e) => vec![*e],
            Term::Br(_, a, c) | Term::For(_, a, c, _) => vec![*a, *c],
            _ => vec![],
        }
    }

    fn succ(&self, b: i64) -> Vec<i64> {
        self.edges(b).into_iter().map(|e| self.es[e].to).collect()
    }

    fn calcpreds(&mut self) {
        'again: loop {
            for b in self.blocks.map.values_mut() {
                b.preds.clear();
            }
            for b in self.blocks.keys() {
                for e in self.edges(b) {
                    let to = self.es[e].to;
                    if !self.blocks.has(to) {
                        self.block(Some(to));
                        continue 'again;
                    }
                    self.blocks.at_mut(to).preds.push((b, e));
                }
            }
            return;
        }
    }

    fn prune(&mut self) {
        let mut seen = HashSet::new();
        let mut st = vec![self.entry];
        while let Some(x) = st.pop() {
            if seen.insert(x) && self.blocks.has(x) {
                st.extend(self.succ(x));
            }
        }
        self.blocks.map.retain(|k, _| seen.contains(k));
        self.blocks.order.retain(|k| seen.contains(k));
    }

    fn untrap(&mut self) {
        loop {
            let mut ch = false;
            for b in self.blocks.keys() {
                let trap = |e: usize| self.blocks.get(self.es[e].to).map_or(true, |x| x.term == Term::Trap);
                let hit = match &self.blocks.at(b).term {
                    Term::Br(_, a, c) | Term::For(_, a, c, _) => trap(*a) && trap(*c),
                    Term::Jmp(e) => self.blocks.get(self.es[*e].to).map_or(true, |x| x.term == Term::Trap && x.ins.is_empty()),
                    _ => false,
                };
                if hit {
                    self.blocks.at_mut(b).term = Term::Trap;
                    ch = true;
                }
            }
            if !ch {
                return;
            }
        }
    }

    fn phis(&mut self) {
        loop {
            let mut ch = false;
            for b in self.blocks.keys() {
                for (i, id) in self.blocks.at(b).params.clone() {
                    if self.alias.contains_key(&(id, 0)) {
                        self.blocks.at_mut(b).params.retain(|x| x.0 != i);
                        continue;
                    }
                    let mut s: Option<Vec<O>> = Some(vec![]);
                    for (_, e) in &self.blocks.at(b).preds {
                        match self.es[*e].get(i) {
                            None => {
                                s = None;
                                break;
                            }
                            Some(a) => {
                                let a = self.res(a);
                                if a == O::V(id, 0) {
                                    continue;
                                }
                                let l = s.as_mut().unwrap();
                                if !l.contains(&a) {
                                    l.push(a);
                                }
                            }
                        }
                    }
                    if let Some(mut s) = s {
                        if s.len() == 1 {
                            self.alias.insert((id, 0), s.pop().unwrap());
                            self.blocks.at_mut(b).params.retain(|x| x.0 != i);
                            ch = true;
                        }
                    }
                }
            }
            if !ch {
                return;
            }
        }
    }

    /// operands that count as reads
    fn operands(k: &K) -> Vec<O> {
        let mut r = vec![];
        each_op(k, &mut |o| r.push(o.clone()));
        r
    }

    fn edge_args(&self, e: usize) -> Vec<&O> {
        let e = &self.es[e];
        match self.blocks.get(e.to) {
            Some(t) => e.args.iter().filter(|a| t.params.iter().any(|x| x.0 == a.0)).map(|a| &a.1).collect(),
            None => vec![],
        }
    }

    /// every operand read by the end of a block: return values, condition, edge values
    fn endops(&self, b: i64) -> Vec<O> {
        let mut r = match &self.blocks.at(b).term {
            Term::Ret(l) => l.clone(),
            Term::Br(o, ..) => vec![o.clone()],
            _ => vec![],
        };
        for e in self.edges(b) {
            r.extend(self.edge_args(e).into_iter().cloned());
        }
        r
    }

    fn uses(&self) -> HashMap<Tk, i32> {
        let mut u = HashMap::new();
        for b in &self.blocks.order {
            let mut f = |o: &O| {
                if let O::V(i, n) = self.res(o) {
                    *u.entry((i, n)).or_insert(0) += 1;
                }
            };
            for i in &self.blocks.at(*b).ins {
                each_op(&i.k, &mut f);
            }
            self.endops(*b).iter().for_each(&mut f);
        }
        u
    }

    fn dce(&mut self) {
        self.calcpreds();
        let mut live: HashSet<Id> = HashSet::new();
        let mut work: Vec<Id> = vec![];
        {
            let mut home: HashMap<Id, &K> = HashMap::new();
            let mut owner: HashMap<Id, (i64, i32)> = HashMap::new();
            for (id, b) in &self.blocks.map {
                for i in &b.ins {
                    home.insert(i.id, &i.k);
                }
                for (i, p) in &b.params {
                    owner.insert(*p, (*id, *i));
                }
            }
            let mut mark = |o: &O, work: &mut Vec<Id>| {
                if let O::V(i, _) = self.res(o) {
                    if live.insert(i) {
                        work.push(i);
                    }
                }
            };
            for b in self.blocks.map.values() {
                for i in &b.ins {
                    if !pure(&i.k) {
                        each_op(&i.k, &mut |o| mark(o, &mut work));
                    }
                }
                match &b.term {
                    Term::Ret(l) => l.iter().for_each(|o| mark(o, &mut work)),
                    Term::Br(o, ..) => mark(o, &mut work),
                    _ => {}
                }
            }
            while let Some(x) = work.pop() {
                if let Some(k) = home.get(&x) {
                    if pure(k) {
                        each_op(k, &mut |o| mark(o, &mut work));
                    }
                } else if let Some((b, i)) = owner.get(&x) {
                    for (_, e) in &self.blocks.at(*b).preds {
                        if let Some(o) = self.es[*e].get(*i) {
                            mark(o, &mut work);
                        }
                    }
                }
            }
        }
        for b in self.blocks.map.values_mut() {
            b.ins.retain(|i| !pure(&i.k) || live.contains(&i.id));
            b.params.retain(|x| live.contains(&x.1));
        }
    }

    // ---- registers
    fn hidden(&self, p: &Prog, k: &K) -> Vec<i64> {
        // registers read by the finished expressions inside a condition
        let mut r = vec![];
        if let K::Tree(_, t) = k {
            let mut f = |x: &E| {
                for v in x.reads.iter() {
                    let v = p.v(*v);
                    if v.kind == b'r' {
                        if let Some((b'r', k)) = v.key {
                            r.push(k);
                        }
                    }
                }
            };
            match &self.trees[*t] {
                Tree::Cond(_, x) => f(x),
                Tree::Val(a, b) => a.iter().chain(b).for_each(f),
                Tree::Three(x, y, _) => {
                    f(x);
                    f(y)
                }
            }
        }
        r
    }

    /// registers that are still read after the start of every block
    fn reglive(&self, p: &Prog) -> (Vec<i64>, HashMap<i64, usize>, HashMap<i64, BTreeSet<i64>>) {
        let order = self.rpo();
        let idx = order.iter().enumerate().map(|(i, b)| (*b, i)).collect();
        let (mut using, mut kill) = (HashMap::new(), HashMap::new());
        for (id, b) in &self.blocks.map {
            let (mut u, mut k) = (BTreeSet::new(), HashSet::new());
            for i in &b.ins {
                match i.k {
                    K::Get(b'r', r) => {
                        if !k.contains(&r) {
                            u.insert(r);
                        }
                    }
                    K::Set(b'r', r, _) => {
                        k.insert(r);
                    }
                    K::Tree(..) => u.extend(self.hidden(p, &i.k).into_iter().filter(|x| !k.contains(x))),
                    _ => {}
                }
            }
            if let Term::For(q, ..) = &b.term {
                u.extend(q.iter().map(|x| x.1).filter(|x| !k.contains(x)));
            }
            using.insert(*id, u);
            kill.insert(*id, k);
        }
        let mut live: HashMap<i64, BTreeSet<i64>> = using.clone();
        loop {
            let mut ch = false;
            for b in order.iter().rev() {
                let mut n = using[b].clone();
                for t in self.succ(*b) {
                    n.extend(live[&t].iter().filter(|x| !kill[b].contains(x)));
                }
                if n != live[b] {
                    live.insert(*b, n);
                    ch = true;
                }
            }
            if !ch {
                return (order, idx, live);
            }
        }
    }

    /// after blocks were joined: use values directly again, drop writes that nobody reads
    fn forward(&mut self, p: &Prog) {
        let (_, _, live) = self.reglive(p);
        let mut fors: HashSet<V> = HashSet::new();
        for b in self.blocks.map.values() {
            if let Term::For(_, _, _, t) = b.term {
                fors.extend((0..3).map(|j| self.webof[&Ref::T(t, j)]));
            }
        }
        for b in self.blocks.keys() {
            let mut cur: HashMap<i64, O> = HashMap::new();
            let mut keep = vec![];
            for i in std::mem::take(&mut self.blocks.at_mut(b).ins) {
                match &i.k {
                    K::Get(b'r', r) => {
                        if self.webof.get(&Ref::G(i.id)).map_or(false, |v| fors.contains(v)) {
                        } else if let Some(c) = cur.get(r) {
                            if self.res(c) != O::V(i.id, 0) {
                                self.alias.insert((i.id, 0), c.clone());
                            }
                            continue;
                        } else {
                            cur.insert(*r, O::V(i.id, 0));
                        }
                    }
                    K::Set(b'r', r, v) => {
                        cur.insert(*r, v.clone());
                    }
                    _ => {}
                }
                keep.push(i);
            }
            let mut l: HashSet<i64> = self.succ(b).iter().flat_map(|t| live[t].iter().copied()).collect();
            if let Term::For(q, ..) = &self.blocks.at(b).term {
                l.extend(q.iter().map(|x| x.1));
            }
            let mut out = vec![];
            for i in keep.into_iter().rev() {
                match i.k {
                    K::Set(b'r', r, _) => {
                        if !l.remove(&r) {
                            continue;
                        }
                    }
                    K::Get(b'r', r) => {
                        l.insert(r);
                    }
                    K::Tree(..) => l.extend(self.hidden(p, &i.k)),
                    _ => {}
                }
                out.push(i);
            }
            out.reverse();
            self.blocks.at_mut(b).ins = out;
        }
    }

    /// registers written on every way into a block become one value there: x = a and b or c
    fn joins(&mut self, p: &mut Prog) {
        let (order, idx, live) = self.reglive(p);
        for m in order {
            let preds = self.blocks.at(m).preds.clone();
            if m == self.entry || preds.len() < 2 || preds.iter().any(|(q, _)| idx[q] >= idx[&m] || matches!(self.blocks.at(*q).term, Term::For(..))) {
                continue;
            }
            for r in live[&m].iter().copied() {
                // (block, edge, write, the write can go)
                let mut plan: Vec<(i64, usize, Option<usize>, bool)> = vec![];
                let mut n = 0;
                let mut bad = false;
                for (q, e) in &preds {
                    let d = self.blocks.at(*q);
                    match d.ins.iter().rposition(|i| matches!(i.k, K::Set(b'r', x, _) if x == r)) {
                        Some(at) => {
                            if d.ins[at + 1..].iter().any(|i| matches!(i.k, K::Call(..) | K::Setidx(..) | K::Setg(..) | K::New(..)) || matches!(i.k, K::Set(k, ..) if k != b'r')) {
                                bad = true;
                                break;
                            }
                            let gone = !self.edges(*q).iter().any(|x| x != e && self.es[*x].to != m && live[&self.es[*x].to].contains(&r));
                            n += gone as i32;
                            plan.push((*q, *e, Some(at), gone));
                        }
                        // only some of the ways assign it: that is an ordinary variable
                        None if p.steady => {
                            bad = true;
                            break;
                        }
                        None => plan.push((*q, *e, None, false)),
                    }
                }
                if bad || n == 0 {
                    continue;
                }
                let pid = p.newid();
                let j = self.blocks.at(m).params.iter().map(|x| x.0).max().unwrap_or(0) + 1;
                self.blocks.at_mut(m).params.push((j, pid));
                let mut rm = vec![];
                for (q, e, at, gone) in plan {
                    let v = match at {
                        Some(at) => {
                            let i = &self.blocks.at(q).ins[at];
                            if gone {
                                rm.push((q, i.id));
                            }
                            match &i.k {
                                K::Set(_, _, v) => v.clone(),
                                _ => O::Nil,
                            }
                        }
                        None => {
                            let d = self.blocks.at_mut(q);
                            let g = match d.ins.iter().rev().find(|i| i.k == K::Get(b'r', r)) {
                                Some(i) => i.id,
                                None => {
                                    let g = p.newid();
                                    d.ins.push(Ev { id: g, k: K::Get(b'r', r) });
                                    g
                                }
                            };
                            O::V(g, 0)
                        }
                    };
                    self.es[e].set(j, v);
                }
                for (q, id) in rm {
                    self.blocks.at_mut(q).ins.retain(|x| x.id != id);
                }
                let mut again = false;
                let mut keep = vec![];
                for i in std::mem::take(&mut self.blocks.at_mut(m).ins) {
                    if !again && i.k == K::Get(b'r', r) {
                        self.alias.insert((i.id, 0), O::V(pid, 0));
                        continue;
                    }
                    if matches!(i.k, K::Set(b'r', x, _) if x == r) {
                        again = true;
                    }
                    keep.push(i);
                }
                if !again && self.succ(m).iter().any(|t| live[t].contains(&r)) {
                    let sid = p.newid();
                    keep.insert(0, Ev { id: sid, k: K::Set(b'r', r, O::V(pid, 0)) });
                    self.joined.insert(pid, sid);
                }
                self.blocks.at_mut(m).ins = keep;
            }
        }
    }

    // ---- variables
    fn webs(&mut self, p: &mut Prog) {
        let mut cells = HashSet::new();
        for b in self.blocks.map.values() {
            for i in &b.ins {
                if let K::Clos(_, l) = &i.k {
                    for o in l {
                        if let O::Cell(b'c', k) = o {
                            cells.insert(*k);
                        }
                    }
                }
            }
        }
        // every reference gets a number
        let mut names: Vec<Ref> = vec![];
        let mut kof: Vec<Key> = vec![];
        let mut occ: HashMap<i64, Vec<(Occ, Key, usize)>> = HashMap::new();
        let mut regkeys: Vec<Key> = vec![];
        let mut seen: HashSet<Key> = HashSet::new();
        for b in self.blocks.keys() {
            let mut l = vec![];
            let mut add = |t: Occ, k: Key, r: Ref| {
                names.push(r);
                kof.push(k);
                l.push((t, k, names.len() - 1));
                if seen.insert(k) {
                    regkeys.push(k);
                }
            };
            let blk = self.blocks.at(b);
            for i in &blk.ins {
                match &i.k {
                    K::Get(k, n) if *k != b'u' => add(Occ::Use, key(*k, *n), Ref::G(i.id)),
                    K::Set(k, n, _) if *k != b'u' => add(if cells.contains(n) { Occ::CSet } else { Occ::Def }, key(*k, *n), Ref::S(i.id)),
                    K::New(k, n, _) if *k != b'u' => add(Occ::New, key(*k, *n), Ref::S(i.id)),
                    K::Clos(_, c) => {
                        for (j, o) in c.iter().enumerate() {
                            if let O::Cell(k, n) = o {
                                if *k != b'u' {
                                    add(Occ::Cap, key(*k, *n), Ref::U(i.id, j));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Term::For(q, _, _, t) = &blk.term {
                for (j, k) in q.iter().enumerate() {
                    add(Occ::Use, key(k.0, k.1), Ref::T(*t, j as u8));
                }
            }
            occ.insert(b, l);
        }
        let first = names.len();
        for k in &regkeys {
            names.push(Ref::Entry(*k));
            kof.push(*k);
        }
        let entry_of: HashMap<Key, usize> = regkeys.iter().enumerate().map(|(i, k)| (*k, first + i)).collect();
        let is_cap = |r: usize, names: &[Ref]| matches!(names[r], Ref::U(..));
        let mut parent: Vec<usize> = (0..names.len()).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        type Set = Rc<Vec<usize>>;
        let merge = |a: &Set, b: &Set| -> Set {
            if Rc::ptr_eq(a, b) || a == b {
                return a.clone();
            }
            let mut r: Vec<usize> = a.iter().chain(b.iter()).copied().collect();
            r.sort_unstable();
            r.dedup();
            if r.len() == a.len() {
                a.clone()
            } else {
                Rc::new(r)
            }
        };
        let order = self.rpo();
        let mut inn: HashMap<i64, HashMap<Key, Set>> = HashMap::new();
        let mut outs: HashMap<i64, HashMap<Key, Set>> = HashMap::new();
        loop {
            let mut ch = false;
            for b in &order {
                let mut cur: HashMap<Key, Set> = HashMap::new();
                if *b == self.entry {
                    for (k, r) in &entry_of {
                        cur.insert(*k, Rc::new(vec![*r]));
                    }
                }
                for (q, _) in &self.blocks.at(*b).preds {
                    if let Some(o) = outs.get(q) {
                        for (k, v) in o {
                            match cur.get_mut(k) {
                                Some(c) => *c = merge(c, v),
                                None => {
                                    cur.insert(*k, v.clone());
                                }
                            }
                        }
                    }
                }
                inn.insert(*b, cur.clone());
                for (t, k, r) in &occ[b] {
                    step(&mut cur, *t, *k, *r, &names);
                }
                if outs.get(b) != Some(&cur) {
                    outs.insert(*b, cur);
                    ch = true;
                }
            }
            if !ch {
                break;
            }
        }
        fn step(cur: &mut HashMap<Key, Rc<Vec<usize>>>, t: Occ, k: Key, r: usize, names: &[Ref]) {
            match t {
                Occ::Use => {}
                Occ::Cap => {
                    let mut s = cur.get(&k).map(|x| x.to_vec()).unwrap_or_default();
                    s.push(r);
                    s.sort_unstable();
                    s.dedup();
                    cur.insert(k, Rc::new(s));
                }
                Occ::CSet => {
                    let mut s: Vec<usize> = cur.get(&k).map(|x| x.iter().copied().filter(|x| matches!(names[*x], Ref::U(..))).collect()).unwrap_or_default();
                    s.push(r);
                    s.sort_unstable();
                    s.dedup();
                    cur.insert(k, Rc::new(s));
                }
                _ => {
                    cur.insert(k, Rc::new(vec![r]));
                }
            }
        }
        let (mut sticky, mut closed) = (vec![], vec![]);
        for b in &order {
            let mut cur = inn[b].clone();
            for (t, k, r) in &occ[b] {
                let empty = Rc::new(vec![]);
                let c = cur.get(k).unwrap_or(&empty).clone();
                if *t == Occ::Cap && c.contains(r) {
                    sticky.push(*r);
                }
                if *t == Occ::New {
                    closed.extend(c.iter().copied().filter(|x| is_cap(*x, &names)));
                }
                if matches!(t, Occ::Use | Occ::Cap) || *t == Occ::CSet && c.iter().any(|x| is_cap(*x, &names)) {
                    for d in c.iter() {
                        let (a, z) = (find(&mut parent, *r), find(&mut parent, *d));
                        if a != z {
                            parent[a] = z;
                        }
                    }
                }
                step(&mut cur, *t, *k, *r, &names);
            }
        }
        let mut roots: HashMap<usize, V> = HashMap::new();
        for x in 0..names.len() {
            let r = find(&mut parent, x);
            let v = *roots.entry(r).or_insert_with(|| p.var(b'r', Some(kof[x]), self.serial));
            self.webof.insert(names[x], v);
        }
        for x in closed {
            let v = self.webof[&names[x]];
            p.vm(v).closed = true;
        }
        for x in sticky {
            let v = self.webof[&names[x]];
            p.vm(v).sticky = true;
        }
        for q in &self.d.params {
            let k = (b'r', *q);
            let v = match self.webof.get(&Ref::Entry(k)) {
                Some(v) => *v,
                None => p.var(b'r', Some(k), self.serial),
            };
            p.vm(v).param = true;
            p.vm(v).defs += 1;
            self.params.push(v);
        }
        for r in &names {
            let v = self.webof[r];
            match r {
                Ref::S(_) => p.vm(v).defs += 1,
                Ref::U(..) => p.vm(v).captured = true,
                _ => {}
            }
        }
        for b in self.blocks.map.values() {
            for i in &b.ins {
                match &i.k {
                    K::New(..) => {
                        if let Some(v) = self.webof.get(&Ref::S(i.id)) {
                            p.vm(*v).isnew = true;
                        }
                    }
                    K::Clos(c, l) => {
                        for (j, o) in l.iter().enumerate() {
                            if matches!(o, O::Cell(k, _) if *k != b'u') && p.sets(*c, j as i64 + 1) {
                                let v = self.webof[&Ref::U(i.id, j)];
                                p.vm(v).mutated = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        self.closes(p);
        // a variable whose undefined entry value reaches a use
        for k in &regkeys {
            let v = self.webof[&Ref::Entry(*k)];
            if !p.v(v).param {
                self.undef.insert(v);
            }
        }
    }

    fn closes(&mut self, p: &mut Prog) {
        // 'new cell with the old value' marks the end of a scope: keep it only when the value is read again
        for b in self.blocks.keys() {
            let mut rm = vec![];
            let blk = self.blocks.at(b);
            for (n, i) in blk.ins.iter().enumerate() {
                if let K::New(kk, kn, o) = &i.k {
                    if let Some(a) = self.webof.get(&Ref::S(i.id)) {
                        if let O::V(g, _) = self.res(o) {
                            let g = blk.ins[..n].iter().find(|x| x.id == g);
                            let k = key(*kk, *kn);
                            if let Some(Ev { id, k: K::Get(gk, gn) }) = g {
                                if key(*gk, *gn) == k {
                                    let c = self.webof.get(&Ref::G(*id));
                                    if c == Some(a) || !self.readafter(b, n, k) {
                                        rm.push((i.id, *a));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for (_, a) in &rm {
                p.vm(*a).defs -= 1;
            }
            if !rm.is_empty() {
                self.blocks.at_mut(b).ins.retain(|i| !rm.iter().any(|x| x.0 == i.id));
            }
        }
    }

    fn readafter(&self, b: i64, n: usize, k: Key) -> bool {
        let mut seen = HashSet::new();
        let mut st = vec![(b, n + 1)];
        while let Some((b, n)) = st.pop() {
            let mut stop = false;
            let blk = self.blocks.at(b);
            for i in &blk.ins[n.min(blk.ins.len())..] {
                match &i.k {
                    K::Get(a, c) if key(*a, *c) == k => return true,
                    K::Clos(_, l) if l.iter().any(|o| matches!(o, O::Cell(a, c) if *a != b'u' && key(*a, *c) == k)) => return true,
                    K::Set(a, c, _) | K::New(a, c, _) if key(*a, *c) == k => {
                        stop = true;
                        break;
                    }
                    _ => {}
                }
            }
            if stop {
                continue;
            }
            if let Term::For(q, ..) = &blk.term {
                if q.iter().any(|x| key(x.0, x.1) == k) {
                    return true;
                }
            }
            for t in self.succ(b) {
                if self.blocks.has(t) && seen.insert(t) {
                    st.push((t, 0));
                }
            }
        }
        false
    }

    fn var(&mut self, p: &mut Prog, i: &Ev) -> V {
        let (k, r) = match &i.k {
            K::Get(k, n) => (key(*k, *n), Ref::G(i.id)),
            K::Set(k, n, _) | K::New(k, n, _) => (key(*k, *n), Ref::S(i.id)),
            _ => unreachable!(),
        };
        if k.0 == b'u' {
            return self.upvar(p, k.1);
        }
        self.webof[&r]
    }

    fn upvar(&mut self, p: &mut Prog, n: i64) -> V {
        while (self.ups.len() as i64) < n {
            let v = p.var(b'u', Some((b'u', self.ups.len() as i64 + 1)), 0);
            let x = p.vm(v);
            x.name = Some(format!("upvalue_{}", self.ups.len() + 1));
            x.captured = true;
            x.up = Up::Yes;
            self.ups.push(v);
        }
        self.ups[n as usize - 1]
    }

    fn rpo(&self) -> Vec<i64> {
        let mut seen = HashSet::new();
        let mut out = vec![];
        let kids = |b: i64| -> Vec<i64> { self.succ(b) };
        let mut st: Vec<(i64, Vec<i64>)> = vec![(self.entry, kids(self.entry))];
        seen.insert(self.entry);
        while let Some((n, l)) = st.last_mut() {
            match l.pop() {
                Some(m) => {
                    if seen.insert(m) {
                        let k = kids(m);
                        st.push((m, k));
                    }
                }
                None => {
                    out.push(*n);
                    st.pop();
                }
            }
        }
        out.reverse();
        out
    }

    // ---- expression building
    /// can somebody else assign this variable?
    fn changes(p: &Prog, v: V) -> bool {
        let v = p.v(v);
        v.captured && (v.mutated || v.defs != 1)
    }

    fn conflict(p: &Prog, a: &E, b: &E) -> bool {
        a.side && (b.side || b.heap || b.reads.iter().any(|v| Self::changes(p, *v))) || b.side && (a.heap || a.reads.iter().any(|v| Self::changes(p, *v)))
    }

    fn settmp(&mut self, k: Tk, t: Tmp) {
        let old = self.tmp.insert(k, t);
        if let Some(l) = &mut self.log {
            l.push((k, old));
        }
    }

    fn lead(&self, o: &O) -> Res<E> {
        let o = self.res(o);
        if let Some(e) = elit(&o) {
            return Ok(e);
        }
        match o {
            O::Va(n) => Ok(mk(X::Sel(n))),
            O::V(i, n) => {
                if let Some(t) = self.tmp.get(&(i, n)) {
                    return Ok(match t {
                        Tmp::Var(v) => evar(*v),
                        Tmp::Ex(e) => e.clone(),
                    });
                }
                if let Some(v) = self.phivar.get(&i) {
                    return Ok(evar(*v));
                }
                Err(format!("value v{}.{} not available", i, n))
            }
            O::X(_) => Ok(mk(X::Unk)),
            o => Err(format!("operand {:?}", o)),
        }
    }

    fn collapse(&self, l: &[O]) -> Vec<O> {
        let l: Vec<O> = l.iter().map(|o| self.res(o)).collect();
        let n = l.len();
        let mut r = vec![];
        for i in 0..n {
            match &l[i] {
                O::V(id, 1) if n - i == NRES as usize && (0..NRES).all(|j| l[i + j as usize] == O::V(*id, j + 1)) => {
                    r.push(O::Open(*id));
                    return r;
                }
                O::Va(a) if (n - i) as i32 == NVA - a + 1 && (0..n - i).all(|j| l[i + j] == O::Va(a + j as i32)) => {
                    r.push(O::VaOpen(*a));
                    return r;
                }
                o => r.push(o.clone()),
            }
        }
        r
    }

    fn countuses(&mut self) {
        let mut u: HashMap<Tk, i32> = HashMap::new();
        let mut openc = HashSet::new();
        let mut mres: HashMap<Id, i32> = HashMap::new();
        for b in &self.blocks.order {
            let mut one = |o: &O| {
                if let O::V(i, n) = self.res(o) {
                    *u.entry((i, n)).or_insert(0) += 1;
                    let m = mres.entry(i).or_insert(0);
                    *m = (*m).max(n);
                }
            };
            let mut opens = vec![];
            let mut lst = |l: &[O], one: &mut dyn FnMut(&O)| {
                for o in self.collapse(l) {
                    match o {
                        O::Open(i) => opens.push(i),
                        O::VaOpen(_) => {}
                        o => one(&o),
                    }
                }
            };
            let blk = self.blocks.at(*b);
            for i in &blk.ins {
                match &i.k {
                    K::Call(f, a) => {
                        one(f);
                        lst(a, &mut one);
                    }
                    K::Tab(l, h) => {
                        lst(l, &mut one);
                        for (a, b) in h {
                            one(a);
                            one(b);
                        }
                    }
                    k => each_op(k, &mut one),
                }
            }
            match &blk.term {
                Term::Ret(l) => lst(l, &mut one),
                Term::Br(o, ..) => one(o),
                _ => {}
            }
            for e in self.edges(*b) {
                for o in self.edge_args(e) {
                    one(o);
                }
            }
            for i in opens {
                openc.insert(i);
                *u.entry((i, OPEN)).or_insert(0) += 1;
            }
        }
        self.u = u;
        self.openc = openc;
        self.mres = mres;
    }

    fn newtmp(&self, p: &mut Prog) -> V {
        let v = p.var(b't', None, self.serial);
        p.vm(v).defs = 1;
        v
    }

    /// does the variable keep its value until the last use of this read?
    fn steady(&mut self, p: &mut Prog, b: i64, n: usize) -> bool {
        let g = self.blocks.at(b).ins[n].clone();
        let me = O::V(g.id, 0);
        let v = self.var(p, &g);
        let len = self.blocks.at(b).ins.len();
        let mut last = n;
        for q in n + 1..len {
            let mut hit = false;
            each_op(&self.blocks.at(b).ins[q].k, &mut |o| hit |= self.res(o) == me);
            if hit {
                last = q;
            }
        }
        if self.endops(b).iter().any(|o| self.res(o) == me) {
            last = len;
        }
        let ch = Self::changes(p, v);
        for q in n + 1..last {
            let i = self.blocks.at(b).ins[q].clone();
            match i.k {
                K::Set(..) | K::New(..) => {
                    if self.var(p, &i) == v {
                        return false;
                    }
                }
                K::Call(..) | K::Setidx(..) | K::Setg(..) if ch => return false,
                _ => {}
            }
        }
        true
    }

    fn flush_entry(&mut self, p: &mut Prog, w: &mut Out, k: usize) {
        let e = w.pend[k].clone();
        let mut j = 0;
        while j < w.pend.len() && w.pend[j].0 != e.0 {
            if Self::conflict(p, &w.pend[j].1, &e.1) || e.1.side && w.pend[j].1.side {
                self.flush_entry(p, w, j);
                j = 0;
                continue;
            }
            j += 1;
        }
        w.pend.retain(|x| x.0 != e.0);
        let t = self.newtmp(p);
        if e.0 .1 == OPEN {
            // all results have to wait for something else: keep them in a table
            let s = |n: &str| mk(X::Str(n.as_bytes().into()));
            let lib = |n: &str| mk(X::Idx(mk(X::Glob("table".into())), s(n)));
            let un = mk(X::Call(lib("unpack"), vec![evar(t), enum_(1), mk(X::Idx(evar(t), s("n")))], false));
            self.settmp(e.0, Tmp::Ex(un));
            w.out.push(S::Local(vec![t], vec![mk(X::Call(lib("pack"), vec![e.1], true))]));
            return;
        }
        self.settmp(e.0, Tmp::Var(t));
        w.out.push(S::Local(vec![t], vec![e.1]));
    }

    fn flush_conf(&mut self, p: &mut Prog, w: &mut Out, pred: Pred) {
        let mut j = 0;
        while j < w.pend.len() {
            if pred(self, p, &w.pend[j].1) {
                self.flush_entry(p, w, j);
                j = 0;
                continue;
            }
            j += 1;
        }
    }

    /// operands in evaluation order -> expressions
    fn take(&mut self, p: &mut Prog, w: &mut Out, l: &[O]) -> Res<Vec<E>> {
        let ids: Vec<Option<Tk>> = l
            .iter()
            .map(|o| match self.res(o) {
                O::Open(i) => Some((i, OPEN)),
                O::V(i, n) => Some((i, n)),
                _ => None,
            })
            .collect();
        let pos = loop {
            let pos: HashMap<Tk, usize> = w.pend.iter().enumerate().map(|(n, e)| (e.0, n)).collect();
            let inl: Vec<(usize, Tk)> = ids.iter().flatten().filter_map(|i| pos.get(i).map(|n| (*n, *i))).collect();
            let mut again = None;
            'x: for x in 0..inl.len() {
                for y in x + 1..inl.len() {
                    if inl[x].0 > inl[y].0 && Self::conflict(p, &w.pend[inl[x].0].1, &w.pend[inl[y].0].1) {
                        again = Some(if inl[y].1 .1 == OPEN { inl[x].0 } else { inl[y].0 });
                        break 'x;
                    }
                }
            }
            if again.is_none() {
                let s: HashSet<Tk> = inl.iter().map(|x| x.1).collect();
                'p: for (a, i) in &inl {
                    for q in a + 1..w.pend.len() {
                        if !s.contains(&w.pend[q].0) && Self::conflict(p, &w.pend[*a].1, &w.pend[q].1) {
                            again = Some(if i.1 == OPEN { q } else { *a });
                            break 'p;
                        }
                    }
                }
            }
            match again {
                Some(k) => self.flush_entry(p, w, k),
                None => break pos,
            }
        };
        let mut r = vec![];
        for (o, i) in l.iter().zip(&ids) {
            if let Some(n) = i.and_then(|i| pos.get(&i)) {
                r.push(w.pend[*n].1.clone());
                continue;
            }
            match o {
                O::VaOpen(n) => r.push(if *n == 1 { mk(X::Dots) } else { mk(X::Call(mk(X::Glob("select".into())), vec![enum_(*n as i64), mk(X::Dots)], true)) }),
                O::Open(i) if self.tmp.contains_key(&(*i, OPEN)) => match &self.tmp[&(*i, OPEN)] {
                    Tmp::Ex(e) => r.push(e.clone()),
                    Tmp::Var(v) => r.push(evar(*v)),
                },
                o => r.push(self.lead(o)?),
            }
        }
        w.pend.retain(|e| !ids.iter().flatten().any(|i| *i == e.0));
        Ok(r)
    }

    fn assign(&mut self, p: &mut Prog, w: &mut Out, id: Tk, e: E) {
        let c = *self.u.get(&id).unwrap_or(&0);
        if c == 1 {
            w.pend.push((id, e));
        } else if c > 1 && e.is_const() {
            self.settmp(id, Tmp::Ex(e));
        } else {
            if e.side {
                let e2 = e.clone();
                self.flush_conf(p, w, &|_, p, x| Self::conflict(p, x, &e2));
            }
            let t = self.newtmp(p);
            self.settmp(id, Tmp::Var(t));
            w.out.push(S::Local(vec![t], vec![e]));
        }
    }

    /// turn a block into statements: (statements, condition, edge values, something was left over)
    #[allow(clippy::type_complexity)]
    fn exprs(&mut self, p: &mut Prog, b: i64, fin: bool) -> Res<(Vec<S>, Option<E>, Vec<(i32, E)>, bool)> {
        let mut w = Out { out: vec![], pend: vec![] };
        let ins = self.blocks.at(b).ins.clone();
        for (n, i) in ins.iter().enumerate() {
            let id = i.id;
            match &i.k {
                K::Get(..) => {
                    if self.u.get(&(id, 0)).map_or(false, |c| *c > 1) && !self.crossed.contains(&(id, 0)) && self.steady(p, b, n) {
                        let v = self.var(p, i);
                        self.settmp((id, 0), Tmp::Ex(evar(v)));
                        continue;
                    }
                    let v = self.var(p, i);
                    self.assign(p, &mut w, (id, 0), evar(v));
                }
                K::Set(_, _, o) | K::New(_, _, o) => {
                    let v = self.var(p, i);
                    let r = self.take(p, &mut w, std::slice::from_ref(o))?.pop().unwrap();
                    let cap = p.v(v).captured;
                    self.flush_conf(p, &mut w, &|_, _, x| x.reads.contains(&v) || x.side && cap);
                    if r.side {
                        let r2 = r.clone();
                        self.flush_conf(p, &mut w, &|_, p, x| Self::conflict(p, x, &r2));
                    }
                    w.out.push(S::Assign(vec![L::Var(v)], vec![r], matches!(i.k, K::New(..))));
                }
                K::Getg(o) => {
                    let r = self.take(p, &mut w, std::slice::from_ref(o))?.pop().unwrap();
                    let e = match &r.k {
                        X::Str(s) => {
                            let n = latin(s);
                            let h = !(listed(BUILTIN, &n) && !p.setglobals.contains(&n));
                            heapset(X::Glob(n), h)
                        }
                        _ => heapset(X::GlobX(r), true),
                    };
                    self.assign(p, &mut w, (id, 0), e);
                }
                K::Setg(a, c) => {
                    let r = self.take(p, &mut w, &[a.clone(), c.clone()])?;
                    let r2 = r.clone();
                    self.flush_conf(p, &mut w, &|_, p, x| x.heap || x.side || r2.iter().any(|e| Self::conflict(p, x, e)));
                    let l = match &r[0].k {
                        X::Str(s) => L::Glob(latin(s)),
                        _ => L::GlobX(r[0].clone()),
                    };
                    w.out.push(S::Assign(vec![l], vec![r[1].clone()], false));
                }
                K::Idx(a, c) => {
                    if self.selfname.contains_key(&id) {
                        continue;
                    }
                    let r = self.take(p, &mut w, &[a.clone(), c.clone()])?;
                    let steady = matches!(&r[0].k, X::Glob(n) if !r[0].heap && listed(LIBS, n)) && r[1].is_const();
                    let e = heapset(X::Idx(r[0].clone(), r[1].clone()), !steady);
                    self.assign(p, &mut w, (id, 0), e);
                }
                K::Setidx(a, c, d) => {
                    let r = self.take(p, &mut w, &[a.clone(), c.clone(), d.clone()])?;
                    let r2 = r.clone();
                    self.flush_conf(p, &mut w, &|_, p, x| x.heap || x.side || r2.iter().any(|e| Self::conflict(p, x, e)));
                    w.out.push(S::Assign(vec![L::Idx(r[0].clone(), r[1].clone())], vec![r[2].clone()], false));
                }
                K::Bin(op, a, c) => {
                    let r = self.take(p, &mut w, &[a.clone(), c.clone()])?;
                    self.assign(p, &mut w, (id, 0), mk(X::Bin(op, r[0].clone(), r[1].clone())));
                }
                K::Un(op, a) => {
                    let r = self.take(p, &mut w, std::slice::from_ref(a))?.pop().unwrap();
                    self.assign(p, &mut w, (id, 0), flagged(X::Un(op, r), *op == "#", false));
                }
                K::Tree(a, t) => {
                    let l = self.take(p, &mut w, std::slice::from_ref(a))?.pop().unwrap();
                    let e = grow(&self.trees[*t], l);
                    self.assign(p, &mut w, (id, 0), e);
                }
                K::Tab(l, h) => {
                    let l = self.collapse(l);
                    let op = matches!(l.last(), Some(O::Open(_) | O::VaOpen(_)));
                    let hs: Vec<O> = h.iter().flat_map(|(a, b)| [a.clone(), b.clone()]).collect();
                    let items = if op {
                        // only the last item of a table may give several values
                        let r = self.take(p, &mut w, &[&hs[..], &l[..]].concat())?;
                        let (a, c) = r.split_at(hs.len());
                        a.chunks(2).map(|x| (Some(x[0].clone()), x[1].clone())).chain(c.iter().map(|x| (None, x.clone()))).collect()
                    } else {
                        let r = self.take(p, &mut w, &[&l[..], &hs[..]].concat())?;
                        let (a, c) = r.split_at(l.len());
                        a.iter().map(|x| (None, x.clone())).chain(c.chunks(2).map(|x| (Some(x[0].clone()), x[1].clone()))).collect()
                    };
                    self.assign(p, &mut w, (id, 0), mk(X::Tab(items, op)));
                }
                K::Clos(c, l) => {
                    let mut caps = vec![];
                    for (j, o) in l.iter().enumerate() {
                        match o {
                            O::Cell(b'u', n) => caps.push(self.upvar(p, *n)),
                            O::Cell(..) => caps.push(self.webof[&Ref::U(id, j)]),
                            _ => return Err("captured value".into()),
                        }
                    }
                    self.assign(p, &mut w, (id, 0), mk(X::Func(*c, std::cell::RefCell::new(caps))));
                }
                K::Call(f, a) => {
                    let f0 = self.res(f);
                    let args = self.collapse(a);
                    let m = if let O::V(i, _) = f0 { self.selfname.get(&i).cloned() } else { None };
                    let op = matches!(args.last(), Some(O::Open(_) | O::VaOpen(_)));
                    let e = match m {
                        Some(m) => {
                            if matches!(args[0], O::Open(_) | O::VaOpen(_)) {
                                return Err("method self".into());
                            }
                            let mut r = self.take(p, &mut w, &args)?;
                            let o = r.remove(0);
                            flagged(X::MCall(o, m, r, op), true, true)
                        }
                        None => {
                            let l: Vec<O> = std::iter::once(f.clone()).chain(args).collect();
                            let mut r = self.take(p, &mut w, &l)?;
                            let o = r.remove(0);
                            flagged(X::Call(o, r, op), true, true)
                        }
                    };
                    let n = *self.mres.get(&id).unwrap_or(&0);
                    if self.openc.contains(&id) {
                        if self.u.get(&(id, OPEN)) == Some(&1) && n == 0 {
                            self.assign(p, &mut w, (id, OPEN), e);
                        } else {
                            // used in several places: keep all results in a table
                            let e2 = e.clone();
                            self.flush_conf(p, &mut w, &|_, p, x| Self::conflict(p, x, &e2));
                            let t = self.newtmp(p);
                            let s = |n: &str| mk(X::Str(n.as_bytes().into()));
                            let lib = |n: &str| mk(X::Idx(mk(X::Glob("table".into())), s(n)));
                            let un = mk(X::Call(lib("unpack"), vec![evar(t), enum_(1), mk(X::Idx(evar(t), s("n")))], false));
                            self.settmp((id, OPEN), Tmp::Ex(un));
                            for j in 1..=n {
                                self.settmp((id, j), Tmp::Ex(mk(X::Idx(evar(t), enum_(j as i64)))));
                            }
                            w.out.push(S::Local(vec![t], vec![mk(X::Call(lib("pack"), vec![e], true))]));
                        }
                    } else if n == 0 {
                        let e2 = e.clone();
                        self.flush_conf(p, &mut w, &|_, p, x| Self::conflict(p, x, &e2));
                        w.out.push(S::Call(e));
                    } else if n == 1 {
                        self.assign(p, &mut w, (id, 1), mk(X::One(e)));
                    } else {
                        let e2 = e.clone();
                        self.flush_conf(p, &mut w, &|_, p, x| Self::conflict(p, x, &e2));
                        let ts: Vec<V> = (0..n).map(|_| self.newtmp(p)).collect();
                        for (j, t) in ts.iter().enumerate() {
                            self.settmp((id, j as i32 + 1), Tmp::Var(*t));
                        }
                        w.out.push(S::Local(ts, vec![e]));
                    }
                }
                K::Br(..) | K::Close(_) => return Err("instruction".into()),
            }
        }
        let mut cond = None;
        let mut ev = vec![];
        let term = self.blocks.at(b).term.clone();
        match &term {
            Term::Ret(l) => {
                let l = self.collapse(l);
                let r = self.take(p, &mut w, &l)?;
                self.flush_conf(p, &mut w, &|_, _, x| x.side);
                w.out.push(S::Return(r, matches!(l.last(), Some(O::Open(_) | O::VaOpen(_)))));
            }
            Term::Trap => w.out.push(S::Trap),
            Term::Jmp(e) => {
                let mut a: Vec<(i32, O)> = {
                    let e = &self.es[*e];
                    let t = self.blocks.at(e.to);
                    e.args.iter().filter(|a| t.params.iter().any(|x| x.0 == a.0)).cloned().collect()
                };
                a.sort_by_key(|x| x.0);
                let l: Vec<O> = a.iter().map(|x| x.1.clone()).collect();
                let r = self.take(p, &mut w, &l)?;
                ev = a.iter().map(|x| x.0).zip(r).collect();
            }
            Term::Br(_, x, y) | Term::For(_, x, y, _) => {
                for e in [x, y] {
                    let l: Vec<O> = self.edge_args(*e).into_iter().cloned().collect();
                    for o in l {
                        if let O::V(i, k) = self.res(&o) {
                            if let Some(q) = w.pend.iter().position(|x| x.0 == (i, k)) {
                                // a plain variable can be read on the way out
                                if let X::Var(v) = w.pend[q].1.k {
                                    if !Self::changes(p, v) {
                                        let e = w.pend.remove(q);
                                        self.settmp(e.0, Tmp::Ex(e.1));
                                        continue;
                                    }
                                }
                                self.flush_entry(p, &mut w, q);
                            }
                        }
                    }
                }
            }
        }
        if let Term::Br(o, ..) = &term {
            cond = self.take(p, &mut w, std::slice::from_ref(o))?.pop();
        }
        let left = !w.pend.is_empty();
        if fin {
            while !w.pend.is_empty() {
                self.flush_entry(p, &mut w, 0);
            }
        }
        Ok((w.out, cond, ev, left))
    }

    /// method calls: f = o[name]; f(o, ...)  share one evaluation of o
    fn selfpass(&mut self) {
        self.selfof.clear();
        self.selfname.clear();
        let cnt = self.uses();
        for b in self.blocks.keys() {
            let mut loc: HashMap<Id, (O, String)> = HashMap::new();
            for i in &self.blocks.at(b).ins {
                match &i.k {
                    K::Idx(a, c) => {
                        if let O::Str(s) = self.res(c) {
                            let n = latin(&s);
                            if plain(&n) {
                                loc.insert(i.id, (self.res(a), n));
                            }
                        }
                    }
                    K::Call(f, a) if !a.is_empty() => {
                        if let O::V(fi, fx) = self.res(f) {
                            if let Some((o, n)) = loc.get(&fi) {
                                if cnt.get(&(fi, fx)) == Some(&1) && self.res(&a[0]) == *o {
                                    if matches!(self.collapse(a)[0], O::Open(_) | O::VaOpen(_)) {
                                        continue;
                                    }
                                    self.selfof.insert(fi, o.clone());
                                    self.selfname.insert(fi, n.clone());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for b in self.blocks.keys() {
            for i in &self.blocks.at(b).ins {
                if let K::Call(f, _) = &i.k {
                    if let O::V(fi, _) = self.res(f) {
                        if let Some(O::V(a, n)) = self.selfof.get(&fi) {
                            *self.u.entry((*a, *n)).or_insert(0) -= 1;
                        }
                    }
                }
            }
        }
    }

    // ---- short circuit
    /// block b as a pure expression whose value is operand o, or None
    fn valexpr(&mut self, p: &mut Prog, b: i64, o: &O) -> Option<E> {
        if self.blocks.at(b).ins.iter().any(|i| matches!(i.k, K::Set(..) | K::New(..) | K::Setg(..) | K::Setidx(..))) {
            return None;
        }
        let (x, y) = (self.edge(i64::MIN), self.edge(i64::MIN));
        let old = std::mem::replace(&mut self.blocks.at_mut(b).term, Term::Br(o.clone(), x, y));
        let outer = self.log.replace(vec![]);
        let r = self.exprs(p, b, false);
        for (k, v) in self.log.take().unwrap().into_iter().rev() {
            match v {
                Some(v) => self.tmp.insert(k, v),
                None => self.tmp.remove(&k),
            };
        }
        self.log = outer;
        self.blocks.at_mut(b).term = old;
        self.es.truncate(self.es.len() - 2);
        match r {
            Ok((out, cond, _, left)) if out.is_empty() && !left => cond,
            _ => None,
        }
    }

    fn shortcircuit(&mut self, p: &mut Prog) {
        loop {
            let mut ch = false;
            self.calcpreds();
            self.phis();
            for b in self.blocks.keys() {
                if !self.blocks.has(b) {
                    continue;
                }
                if self.merge(b) {
                    ch = true;
                    continue;
                }
                if matches!(self.blocks.at(b).term, Term::Br(..)) && self.reduce(p, b) {
                    ch = true;
                }
            }
            if !ch {
                return;
            }
            self.recount();
        }
    }

    /// table constructors: t = {}; t.x = 1  ->  t = {x = 1}
    fn fold(&mut self) {
        let users: HashSet<Id> = self.uses().keys().map(|x| x.0).collect();
        for b in self.blocks.keys() {
            let mut n = 0;
            while n < self.blocks.at(b).ins.len() {
                let t = self.blocks.at(b).ins[n].clone();
                n += 1;
                let (mut l, mut h) = match &t.k {
                    K::Tab(l, h) if users.contains(&t.id) => (l.clone(), h.clone()),
                    _ => continue,
                };
                let me = O::V(t.id, 0);
                let mut last = None;
                let mut gone: Vec<Id> = vec![];
                let mut late: Vec<Id> = vec![];
                let mut op = false;
                let ins = &self.blocks.at(b).ins;
                for q in n..ins.len() {
                    let i = &ins[q];
                    if let K::Setidx(a, k0, v0) = &i.k {
                        let (k, v) = (self.res(k0), self.res(v0));
                        if self.res(a) == me && k != me && v != me {
                            let nxt = matches!(&k, O::Num(x) if x.is(l.len() as i64 + 1));
                            let many = matches!(v, O::V(_, x) | O::Va(x) if x > 1);
                            if op && !(nxt && many) {
                                break;
                            }
                            if nxt && !h.iter().any(|x| !x.0.is_const()) {
                                l.push(v0.clone());
                                if matches!(v, O::V(_, x) if x > 1) {
                                    op = true;
                                }
                            } else if k == O::Nil || k.is_const() && h.iter().any(|x| self.res(&x.0) == k) || v == O::Nil {
                                break;
                            } else {
                                h.push((k0.clone(), v0.clone()));
                            }
                            gone.push(i.id);
                            last = Some(i.id);
                            continue;
                        }
                    }
                    if let K::Set(b'r', _, v) = &i.k {
                        if self.res(v) == me {
                            // the register gets the table before it is filled
                            late.push(i.id);
                            continue;
                        }
                    }
                    let mut hit = false;
                    each_op(&i.k, &mut |o| hit |= self.res(o) == me);
                    if hit {
                        break;
                    }
                }
                let last = match last {
                    Some(x) => x,
                    None => continue,
                };
                let ins = std::mem::take(&mut self.blocks.at_mut(b).ins);
                let at = ins.iter().position(|i| i.id == last).unwrap();
                let moved: Vec<Ev> = ins[..at].iter().filter(|i| late.contains(&i.id)).cloned().collect();
                let mut out = Vec::with_capacity(ins.len());
                for (q, i) in ins.into_iter().enumerate() {
                    if q == n - 1 || i.id != last && gone.contains(&i.id) || q < at && late.contains(&i.id) {
                        continue;
                    }
                    if i.id == last {
                        out.push(Ev { id: t.id, k: K::Tab(l.clone(), h.clone()) });
                        out.extend(moved.iter().rev().cloned());
                    } else {
                        out.push(i);
                    }
                }
                self.blocks.at_mut(b).ins = out;
                n -= 1;
            }
        }
    }

    fn recount(&mut self) {
        self.calcpreds();
        self.phis();
        self.fold();
        self.countuses();
        self.selfpass();
        let mut home = HashMap::new();
        for (id, b) in &self.blocks.map {
            for i in &b.ins {
                home.insert(i.id, *id);
            }
        }
        self.multi.clear();
        let mut m = HashSet::new();
        for b in self.blocks.keys() {
            let mut f = |o: &O| {
                if let O::V(i, _) = self.res(o) {
                    if home.get(&i).map_or(false, |h| *h != b) {
                        m.insert(i);
                    }
                }
            };
            for i in &self.blocks.at(b).ins {
                each_op(&i.k, &mut f);
            }
            self.endops(b).iter().for_each(f);
        }
        self.multi = m;
    }

    fn merge(&mut self, b: i64) -> bool {
        let mut ch = false;
        while let Term::Jmp(e) = self.blocks.at(b).term {
            let t = self.es[e].to;
            if t == b || self.blocks.at(t).preds.len() != 1 || t == self.entry {
                break;
            }
            let tb = self.blocks.remove(t).unwrap();
            for (i, id) in &tb.params {
                if let Some(a) = self.es[e].get(*i) {
                    let a = self.res(a);
                    if a != O::V(*id, 0) {
                        self.alias.insert((*id, 0), a);
                    }
                }
            }
            let x = self.blocks.at_mut(b);
            x.ins.extend(tb.ins);
            x.term = tb.term;
            for s in self.succ(b) {
                for q in &mut self.blocks.at_mut(s).preds {
                    if q.0 == t {
                        q.0 = b;
                    }
                }
            }
            ch = true;
        }
        // thread empty jumps
        for e in self.edges(b) {
            let mut n = 0;
            loop {
                let to = self.es[e].to;
                let t = match self.blocks.get(to) {
                    Some(t) => t,
                    None => break,
                };
                let ze = match t.term {
                    Term::Jmp(z) if t.ins.is_empty() && self.es[z].to != to && n < 50 && to != self.entry => z,
                    _ => break,
                };
                let zto = self.es[ze].to;
                let mut args = vec![];
                let mut ok = true;
                for (i, o) in &self.es[ze].args {
                    let mut o = self.res(o);
                    if let O::V(v, _) = o {
                        if let Some((pi, _)) = t.params.iter().find(|x| x.1 == v) {
                            match self.es[e].get(*pi) {
                                Some(a) => o = self.res(a),
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    args.push((*i, o));
                }
                if !ok {
                    break;
                }
                if !t.params.is_empty() {
                    let mut mine: HashMap<Id, i32> = HashMap::new();
                    for o in self.edge_args(ze) {
                        if let O::V(v, _) = self.res(o) {
                            *mine.entry(v).or_insert(0) += 1;
                        }
                    }
                    let all = self.uses();
                    if t.params.iter().any(|x| all.get(&(x.1, 0)).unwrap_or(&0) != mine.get(&x.1).unwrap_or(&0)) {
                        break;
                    }
                }
                self.es[e].to = zto;
                self.es[e].args = args;
                self.blocks.at_mut(to).preds.retain(|q| q.1 != e);
                self.blocks.at_mut(zto).preds.push((b, e));
                if self.blocks.at(to).preds.is_empty() && to != self.entry {
                    self.blocks.at_mut(zto).preds.retain(|q| q.1 != ze);
                    self.blocks.remove(to);
                }
                n += 1;
                ch = true;
            }
        }
        if let Term::Br(_, x, y) = self.blocks.at(b).term {
            if self.es[x].to == self.es[y].to {
                let to = self.es[x].to;
                let get = |e: usize, i: i32| self.res(self.es[e].get(i).unwrap_or(&O::Nil));
                if self.blocks.at(to).params.iter().all(|q| get(x, q.0) == get(y, q.0)) {
                    self.blocks.at_mut(to).preds.retain(|q| q.1 != y);
                    self.blocks.at_mut(b).term = Term::Jmp(x);
                    ch = true;
                }
            }
        }
        ch
    }

    fn same(&self, e1: usize, e2: usize, t: i64) -> bool {
        self.diff(e1, e2, t).map_or(false, |d| d.is_empty())
    }

    /// block parameters that get different values on two edges
    fn diff(&self, e1: usize, e2: usize, t: i64) -> Option<Vec<i32>> {
        let mut r = vec![];
        for (i, _) in &self.blocks.at(t).params {
            let (a, b) = (self.es[e1].get(*i)?, self.es[e2].get(*i)?);
            if self.res(a) != self.res(b) {
                r.push(*i);
            }
        }
        Some(r)
    }

    /// x: block only reached from a
    fn local1(&self, a: i64, x: i64) -> bool {
        let b = self.blocks.at(x);
        x != a && b.preds.len() == 1 && b.preds[0].0 == a && x != self.entry && b.params.is_empty()
    }

    fn leaks(&self, x: i64, edges: &[usize], skip: Option<i32>) -> bool {
        let ids: HashSet<Id> = self.blocks.at(x).ins.iter().map(|i| i.id).collect();
        for e in edges {
            let e = &self.es[*e];
            let t = match self.blocks.get(e.to) {
                Some(t) => t,
                None => continue,
            };
            for (i, o) in &e.args {
                if Some(*i) == skip || !t.params.iter().any(|q| q.0 == *i) {
                    continue;
                }
                if matches!(self.res(o), O::V(v, _) if ids.contains(&v)) {
                    return true;
                }
            }
        }
        ids.iter().any(|i| self.multi.contains(i))
    }

    fn drop(&mut self, x: i64) {
        self.blocks.remove(x);
        self.calcpreds();
    }

    fn plant(&mut self, p: &mut Prog, a: i64, c: &O, t: Tree) -> Id {
        let id = p.newid();
        self.trees.push(t);
        let k = K::Tree(c.clone(), self.trees.len() - 1);
        self.blocks.at_mut(a).ins.push(Ev { id, k });
        id
    }

    fn reduce(&mut self, p: &mut Prog, a: i64) -> bool {
        let (c, et, ef) = match &self.blocks.at(a).term {
            Term::Br(c, x, y) => (self.res(c), *x, *y),
            _ => return false,
        };
        let (t, f) = (self.es[et].to, self.es[ef].to);
        // condition merging
        for (x, side) in [(t, true), (f, false)] {
            let (xc, xt, xf) = match &self.blocks.at(x).term {
                Term::Br(c, q, r) => (c.clone(), *q, *r),
                _ => continue,
            };
            if !self.local1(a, x) {
                continue;
            }
            let to = |e: usize| self.es[e].to;
            let m = if side {
                if to(xf) == f && self.same(xf, ef, f) {
                    Some((true, false, xt, ef))
                } else if to(xt) == f && self.same(xt, ef, f) {
                    Some((true, true, xf, ef))
                } else {
                    None
                }
            } else if to(xt) == t && self.same(xt, et, t) {
                Some((false, false, et, xf))
            } else if to(xf) == t && self.same(xf, et, t) {
                Some((false, true, et, xt))
            } else {
                None
            };
            if let Some((and, ng, nt, nf)) = m {
                if to(nt) != to(nf) || self.diff(nt, nf, to(nt)).map_or(false, |d| !d.is_empty()) {
                    let v = match self.valexpr(p, x, &xc) {
                        Some(v) => v,
                        None => continue,
                    };
                    if self.leaks(x, &[nt, nf], None) {
                        continue;
                    }
                    let mut v = boolctx(&v);
                    if ng {
                        v = neg(&v);
                    }
                    let id = self.plant(p, a, &c, Tree::Cond(and, v));
                    self.blocks.at_mut(a).term = Term::Br(O::V(id, 0), nt, nf);
                    self.drop(x);
                    return true;
                }
            }
        }
        // value forms: diamond / triangle meeting in one block
        let through = |s: &Func, x: i64| -> Option<usize> {
            match s.blocks.at(x).term {
                Term::Jmp(e) if s.local1(a, x) => Some(e),
                _ => None,
            }
        };
        let (r1, r2) = (through(self, t), through(self, f));
        let mut cand: Vec<(usize, Option<i64>, usize, Option<i64>)> = vec![];
        if let (Some(x), Some(y)) = (r1, r2) {
            if self.es[x].to == self.es[y].to {
                cand.push((x, Some(t), y, Some(f)));
            }
        }
        if let Some(x) = r1 {
            if self.es[x].to == f {
                cand.push((x, Some(t), ef, None));
            }
        }
        if let Some(y) = r2 {
            if self.es[y].to == t {
                cand.push((et, None, y, Some(f)));
            }
        }
        if t == f {
            cand.push((et, None, ef, None));
        }
        for (m1, x1, m2, x2) in cand {
            let m = self.es[m1].to;
            if m == a {
                continue;
            }
            let i = match self.diff(m1, m2, m) {
                Some(d) if d.len() == 1 => d[0],
                _ => continue,
            };
            let v1 = self.res(self.es[m1].get(i).unwrap());
            let v2 = self.res(self.es[m2].get(i).unwrap());
            // Some(None): the tested value itself
            let e1 = self.val(p, x1, &v1, &c, i);
            let e2 = self.val(p, x2, &v2, &c, i);
            let (e1, e2) = match (e1, e2) {
                (Some(None), Some(None)) => continue,
                (Some(x), Some(y)) => (x, y),
                _ => continue,
            };
            if e1.is_none() || e2.is_none() {
                let n = if let O::V(q, w) = &c { *self.u.get(&(*q, *w)).unwrap_or(&0) } else { 9 };
                if n != 2 {
                    continue;
                }
            }
            let id = self.plant(p, a, &c, Tree::Val(e1, e2));
            let mut ne = self.es[m1].clone();
            ne.set(i, O::V(id, 0));
            self.es.push(ne);
            self.blocks.at_mut(a).term = Term::Jmp(self.es.len() - 1);
            for x in [x1, x2].into_iter().flatten() {
                self.drop(x);
            }
            self.calcpreds();
            return true;
        }
        // a and b or c  /  (a or b) and c
        for (x, o, side) in [(t, ef, true), (f, et, false)] {
            let (xc, xt, xf) = match &self.blocks.at(x).term {
                Term::Br(c, q, r) => (c.clone(), *q, *r),
                _ => continue,
            };
            if !self.local1(a, x) {
                continue;
            }
            let cb = self.es[o].to;
            let ce = match self.blocks.at(cb).term {
                Term::Jmp(e) => e,
                _ => continue,
            };
            if cb == a || cb == x || !self.blocks.at(cb).params.is_empty() || self.blocks.at(cb).preds.len() != 2 {
                continue;
            }
            let v = self.res(&xc);
            let (keep, go) = if side { (xt, xf) } else { (xf, xt) };
            if self.es[go].to != cb || self.es[ce].to != self.es[keep].to {
                continue;
            }
            let i = match self.diff(keep, ce, self.es[keep].to) {
                Some(d) if d.len() == 1 => d[0],
                _ => continue,
            };
            let vk = match &v {
                O::V(q, w) => (*q, *w),
                _ => continue,
            };
            if self.res(self.es[keep].get(i).unwrap()) != v || self.u.get(&vk) != Some(&2) {
                continue;
            }
            if self.leaks(cb, &[ce], Some(i)) || self.leaks(x, &[keep], Some(i)) {
                continue;
            }
            self.u.insert(vk, 1);
            let ex = self.valexpr(p, x, &v);
            self.u.insert(vk, 2);
            let cv = self.res(self.es[ce].get(i).unwrap());
            let ey = self.valexpr(p, cb, &cv);
            let (ex, ey) = match (ex, ey) {
                (Some(x), Some(y)) => (x, y),
                _ => continue,
            };
            let id = self.plant(p, a, &c, Tree::Three(ex, ey, side));
            let mut ne = self.es[keep].clone();
            ne.set(i, O::V(id, 0));
            self.es.push(ne);
            self.blocks.at_mut(a).term = Term::Jmp(self.es.len() - 1);
            self.drop(x);
            self.drop(cb);
            self.calcpreds();
            return true;
        }
        false
    }

    #[allow(clippy::option_option)]
    fn val(&mut self, p: &mut Prog, x: Option<i64>, v: &O, c: &O, i: i32) -> Option<Option<E>> {
        let x = match x {
            None => {
                if let Some(e) = elit(v) {
                    return Some(Some(e));
                }
                return if v == c { Some(None) } else { None };
            }
            Some(x) => x,
        };
        if v == c && self.blocks.at(x).ins.is_empty() {
            return Some(None);
        }
        if let Term::Jmp(e) = self.blocks.at(x).term {
            if self.leaks(x, &[e], Some(i)) {
                return None;
            }
        }
        self.valexpr(p, x, v).map(Some)
    }

    // ---- dominators
    fn doms(&mut self) {
        let order = self.rpo();
        let idx: HashMap<i64, usize> = order.iter().enumerate().map(|(i, b)| (*b, i)).collect();
        let mut idom: HashMap<i64, i64> = HashMap::new();
        idom.insert(self.entry, self.entry);
        loop {
            let mut ch = false;
            for b in &order[1..] {
                let mut n: Option<i64> = None;
                for (q, _) in &self.blocks.at(*b).preds {
                    if idom.contains_key(q) {
                        n = Some(match n {
                            None => *q,
                            Some(n) => {
                                let (mut x, mut y) = (*q, n);
                                while x != y {
                                    while idx[&x] > idx[&y] {
                                        x = idom[&x];
                                    }
                                    while idx[&y] > idx[&x] {
                                        y = idom[&y];
                                    }
                                }
                                x
                            }
                        });
                    }
                }
                if let Some(n) = n {
                    if idom.get(b) != Some(&n) {
                        idom.insert(*b, n);
                        ch = true;
                    }
                }
            }
            if !ch {
                break;
            }
        }
        self.kids.clear();
        for b in &order[1..] {
            self.kids.entry(idom[b]).or_default().push(*b);
        }
        let mut t = 0;
        let mut st = vec![(self.entry, false)];
        while let Some((n, done)) = st.pop() {
            if !done {
                self.tin.insert(n, t);
                st.push((n, true));
                for c in self.kids.get(&n).into_iter().flatten().rev() {
                    st.push((*c, false));
                }
            } else {
                self.tout.insert(n, t);
            }
            t += 1;
        }
        self.order = order;
        self.idx = idx;
    }

    fn dominates(&self, a: i64, b: i64) -> bool {
        self.tin[&a] <= self.tin[&b] && self.tout[&b] <= self.tout[&a]
    }

    fn loops(&mut self) -> Res<()> {
        self.looped.clear();
        for b in &self.order {
            for t in self.succ(*b) {
                if self.idx[&t] <= self.idx[b] {
                    if !self.dominates(t, *b) {
                        return Err("irreducible flow".into());
                    }
                    let mut body = self.looped.remove(&t).unwrap_or_else(|| HashSet::from([t]));
                    let mut st = vec![*b];
                    while let Some(x) = st.pop() {
                        if body.insert(x) {
                            st.extend(self.blocks.at(x).preds.iter().map(|q| q.0));
                        }
                    }
                    self.looped.insert(t, body);
                }
            }
        }
        self.exitof.clear();
        let mut cache: HashMap<(i64, Option<i64>), Rc<HashSet<i64>>> = HashMap::new();
        let mut heads: Vec<i64> = self.looped.keys().copied().collect();
        heads.sort_by_key(|h| self.idx[h]);
        for h in heads {
            let body = self.looped[&h].clone();
            let mut inside: Vec<i64> = body.iter().copied().collect();
            inside.sort_by_key(|b| self.idx[b]);
            let mut xs: Vec<i64> = vec![];
            for b in &inside {
                for t in self.succ(*b) {
                    if !body.contains(&t) && !xs.contains(&t) {
                        xs.push(t);
                    }
                }
            }
            if xs.is_empty() {
                self.exitof.insert(h, None);
                continue;
            }
            let ho = self.succ(h).into_iter().find(|t| !body.contains(t));
            let mut cnt: BTreeMap<usize, (i64, i32)> = BTreeMap::new();
            for x in &xs {
                for y in self.reach(*x, Some(h), &mut cache).iter() {
                    cnt.entry(self.idx[y]).or_insert((*y, 0)).1 += 1;
                }
            }
            let best = cnt.values().map(|x| x.1).max().unwrap();
            let c: Vec<i64> = cnt.values().filter(|x| x.1 == best).map(|x| x.0).collect();
            let ex = if best == 1 && xs.len() > 1 {
                match ho {
                    Some(h) => h,
                    None => {
                        let mut top: Option<((bool, usize, usize, usize), i64)> = None;
                        for x in &xs {
                            let r = self.reach(*x, None, &mut cache);
                            let leaves = r.iter().any(|y| self.succ(*y).iter().any(|t| self.idx.get(t).unwrap_or(&0) <= &self.idx[y]));
                            let n = self.blocks.at(*x).preds.iter().filter(|q| body.contains(&q.0)).count();
                            let s = (leaves, n, r.len(), self.idx[x]);
                            if top.map_or(true, |t| s > t.0) {
                                top = Some((s, *x));
                            }
                        }
                        top.unwrap().1
                    }
                }
            } else {
                let e = *c.iter().min_by_key(|q| (self.idx[q] <= self.idx[&h], self.idx[q])).unwrap();
                match ho {
                    Some(o) if c.contains(&o) => o,
                    _ => e,
                }
            };
            self.exitof.insert(h, Some(ex));
        }
        Ok(())
    }

    fn reach(&self, x: i64, h: Option<i64>, cache: &mut HashMap<(i64, Option<i64>), Rc<HashSet<i64>>>) -> Rc<HashSet<i64>> {
        if let Some(s) = cache.get(&(x, h)) {
            return s.clone();
        }
        let lim = h.map_or(-1, |h| self.idx[&h] as i64);
        let ix = |b: i64| self.idx[&b] as i64;
        let mut s = HashSet::new();
        let mut st = vec![x];
        while let Some(y) = st.pop() {
            if !s.insert(y) || ix(y) <= lim {
                continue;
            }
            for t in self.succ(y) {
                if ix(t) > ix(y) || ix(t) <= lim {
                    st.push(t);
                }
            }
        }
        let s = Rc::new(s);
        cache.insert((x, h), s.clone());
        s
    }

    // ---- structuring
    fn structure(&mut self) -> Res<Vec<S>> {
        self.budget = self.blocks.order.len() as i64 * 6 + 200;
        self.fwd = self.blocks.map.iter().map(|(id, b)| (*id, b.preds.iter().filter(|q| self.idx[&q.0] < self.idx[id]).count())).collect();
        self.emit(self.entry, None, None)
    }

    fn edgeset(&self, b: i64, e: usize) -> Res<Vec<S>> {
        let blk = self.blocks.at(b);
        let e = &self.es[e];
        let mut ps = self.blocks.at(e.to).params.clone();
        ps.sort();
        let (mut lhs, mut rhs): (Vec<V>, Vec<E>) = (vec![], vec![]);
        for (i, id) in ps {
            let o = match e.get(i) {
                Some(o) => o,
                None => continue,
            };
            let v = self.phivar[&id];
            let r = match blk.left.iter().find(|x| x.0 == i) {
                Some(x) if matches!(blk.term, Term::Jmp(_)) => x.1.clone(),
                _ => self.lead(o)?,
            };
            if matches!(r.k, X::Var(x) if x == v) {
                continue;
            }
            lhs.push(v);
            rhs.push(r);
        }
        if lhs.is_empty() {
            return Ok(vec![]);
        }
        // Python keeps several targets together in one statement
        if lhs.len() > 1 || rhs.iter().any(|r| lhs.iter().any(|v| r.reads.contains(v))) {
            Ok(vec![S::Assign(lhs.into_iter().map(L::Var).collect(), rhs, false)])
        } else {
            Ok(vec![S::Assign(vec![L::Var(lhs[0])], rhs, false)])
        }
    }

    fn goto(&mut self, b: i64, e: usize, follow: Option<i64>, ctx: Option<(i64, Option<i64>)>) -> Res<Vec<S>> {
        let mut out = self.edgeset(b, e)?;
        let t = self.es[e].to;
        if Some(t) == follow {
            return Ok(out);
        }
        if let Some((h, x)) = ctx {
            if t == h {
                out.push(S::Continue);
                return Ok(out);
            }
            if Some(t) == x {
                out.push(S::Break);
                return Ok(out);
            }
        }
        let tb = self.blocks.at(t);
        let small = matches!(tb.term, Term::Ret(_) | Term::Trap) && tb.stmts.len() <= 2 && tb.params.is_empty();
        if self.fwd[&t] != 1 && !small {
            self.budget -= 5;
            if self.budget <= 0 {
                return Err(format!("unstructured jump {} -> {}", b, t));
            }
        }
        out.extend(self.emit(t, follow, ctx)?);
        Ok(out)
    }

    fn emit(&mut self, n: i64, follow: Option<i64>, ctx: Option<(i64, Option<i64>)>) -> Res<Vec<S>> {
        self.budget -= 1;
        if self.budget < 0 {
            return Err("structure too complex".into());
        }
        if self.looped.contains_key(&n) && ctx.map(|c| c.0) != Some(n) {
            let ex = self.exitof[&n];
            let body = self.emit(n, Some(n), Some((n, ex)))?;
            let mut out = vec![S::Loop(body)];
            let ex = match ex {
                None => return Ok(out),
                Some(x) => x,
            };
            if Some(ex) == follow {
                return Ok(out);
            }
            if let Some((h, x)) = ctx {
                if ex == h {
                    out.push(S::Continue);
                    return Ok(out);
                }
                if Some(ex) == x {
                    out.push(S::Break);
                    return Ok(out);
                }
            }
            out.extend(self.emit(ex, follow, ctx)?);
            return Ok(out);
        }
        if Some(n) == self.end && follow.is_none() && ctx.is_none() && n != self.entry {
            // simply the end of the function
            return Ok(vec![]);
        }
        let mut out = self.blocks.at(n).stmts.clone();
        let mut kids: Vec<i64> = self.kids.get(&n).into_iter().flatten().copied().filter(|m| self.fwd[m] >= 2 && Some(*m) != follow && !matches!(ctx, Some((_, x)) if x == Some(*m))).collect();
        if self.looped.contains_key(&n) {
            if let Some(x) = self.exitof[&n] {
                kids.retain(|m| *m != x && !(self.idx[m] > self.idx[&x] && self.reaches(x, *m)));
            }
        } else if let Some((h, Some(x))) = ctx {
            let body = self.looped.get(&h);
            kids.retain(|m| body.map_or(false, |b| b.contains(m)) || !self.reaches(x, *m));
        }
        kids.sort_by_key(|m| self.idx[m]);
        let f1 = kids.first().copied().or(follow);
        match self.blocks.at(n).term.clone() {
            Term::Jmp(e) => out.extend(self.goto(n, e, f1, ctx)?),
            Term::Br(_, a, c) => {
                let x = self.goto(n, a, f1, ctx)?;
                let y = self.goto(n, c, f1, ctx)?;
                let c = self.blocks.at(n).cond.clone().ok_or("condition")?;
                out.push(S::If(c, x, y));
            }
            Term::For(_, a, c, t) => {
                let x = self.goto(n, a, f1, ctx)?;
                let y = self.goto(n, c, f1, ctx)?;
                out.push(S::ForTest(self.forvars(t), x, y));
            }
            _ => {}
        }
        for (i, m) in kids.iter().enumerate() {
            let nx = kids.get(i + 1).copied().or(follow);
            out.extend(self.emit(*m, nx, ctx)?);
        }
        Ok(out)
    }

    fn forvars(&self, t: i64) -> [V; 3] {
        [self.webof[&Ref::T(t, 0)], self.webof[&Ref::T(t, 1)], self.webof[&Ref::T(t, 2)]]
    }

    fn reaches(&self, a: i64, b: i64) -> bool {
        let mut st = vec![a];
        let mut s = HashSet::new();
        while let Some(x) = st.pop() {
            if x == b {
                return true;
            }
            if s.insert(x) {
                st.extend(self.succ(x).into_iter().filter(|t| self.idx[t] > self.idx[&x]));
            }
        }
        false
    }

    /// fallback: one loop with a state variable, always possible
    fn machine(&mut self, p: &mut Prog) -> Res<Vec<S>> {
        let st = p.var(b't', None, self.serial);
        p.vm(st).hint = Some("state".into());
        let num: HashMap<i64, i64> = self.order.iter().enumerate().map(|(i, b)| (*b, i as i64 + 1)).collect();
        let go = |s: &Func, b: i64, e: usize| -> Res<Vec<S>> {
            let mut r = s.edgeset(b, e)?;
            r.push(S::Assign(vec![L::Var(st)], vec![enum_(num[&s.es[e].to])], false));
            Ok(r)
        };
        let mut arms: Vec<(i64, Vec<S>)> = vec![];
        for b in &self.order {
            let blk = self.blocks.at(*b);
            let mut s = blk.stmts.clone();
            match &blk.term {
                Term::Jmp(e) => s.extend(go(self, *b, *e)?),
                Term::Br(_, x, y) => s.push(S::If(blk.cond.clone().ok_or("condition")?, go(self, *b, *x)?, go(self, *b, *y)?)),
                Term::For(_, x, y, t) => {
                    let [i, l, sp] = self.forvars(*t).map(evar);
                    let z = enum_(0);
                    let up = mk(X::And(mk(X::Bin(">=", sp.clone(), z.clone())), mk(X::Bin("<=", i.clone(), l.clone()))));
                    let dn = mk(X::And(mk(X::Bin("<", sp, z)), mk(X::Bin(">=", i, l))));
                    s.push(S::If(mk(X::Or(up, dn)), go(self, *b, *x)?, go(self, *b, *y)?));
                }
                _ => {}
            }
            arms.push((num[b], s));
        }
        fn tree(st: V, a: &mut [(i64, Vec<S>)]) -> Vec<S> {
            if a.len() == 1 {
                return std::mem::take(&mut a[0].1);
            }
            let m = a.len() / 2;
            let c = mk(X::Bin("<", evar(st), enum_(a[m].0)));
            let (x, y) = a.split_at_mut(m);
            vec![S::If(c, tree(st, x), tree(st, y))]
        }
        self.forcetop = true;
        Ok(vec![S::Local(vec![st], vec![enum_(1)]), S::Loop(tree(st, &mut arms))])
    }

    fn cross(&mut self) {
        self.crossed.clear();
        let mut home = HashMap::new();
        for (id, b) in &self.blocks.map {
            for i in &b.ins {
                home.insert(i.id, *id);
            }
        }
        for b in self.blocks.keys() {
            let mut l = vec![];
            for i in &self.blocks.at(b).ins {
                l.extend(Self::operands(&i.k));
            }
            match &self.blocks.at(b).term {
                Term::Ret(x) => l.extend(x.iter().cloned()),
                Term::Br(o, ..) => l.push(o.clone()),
                _ => {}
            }
            for o in l {
                if let O::V(i, n) = self.res(&o) {
                    if home.get(&i).map_or(false, |h| *h != b) {
                        *self.u.entry((i, n)).or_insert(0) += 5;
                        self.crossed.insert((i, n));
                    }
                }
            }
        }
    }

    // ---- main
    /// statements of the function, before the clean-up passes
    pub fn body(&mut self, p: &mut Prog, ups: Vec<V>) -> Res<Vec<S>> {
        self.ups = ups;
        self.build(p)?;
        self.prune();
        self.untrap();
        self.prune();
        self.calcpreds();
        self.phis();
        self.dce();
        for b in self.blocks.keys() {
            if self.blocks.has(b) {
                self.merge(b);
            }
        }
        self.calcpreds();
        self.joins(p);
        self.calcpreds();
        self.webs(p);
        self.recount();
        self.shortcircuit(p);
        self.calcpreds();
        self.forward(p);
        self.dce();
        self.recount();
        self.shortcircuit(p);
        self.calcpreds();
        self.phis();
        self.dce();
        self.calcpreds();
        self.recount();
        self.doms();
        // remaining block parameters become variables
        for b in self.blocks.keys() {
            for (_, id) in self.blocks.at(b).params.clone() {
                let np = self.blocks.at(b).preds.len() as i32;
                if let Some(sid) = self.joined.get(&id).copied() {
                    let w = self.blocks.at(b).ins.iter().find(|x| x.id == sid);
                    if matches!(w, Some(Ev { k: K::Set(_, _, v), .. }) if self.res(v) == O::V(id, 0)) {
                        let v = self.webof[&Ref::S(sid)];
                        p.vm(v).defs += np - 1;
                        self.blocks.at_mut(b).ins.retain(|x| x.id != sid);
                        self.phivar.insert(id, v);
                        continue;
                    }
                }
                let v = p.var(b't', None, self.serial);
                p.vm(v).defs = np;
                self.phivar.insert(id, v);
            }
        }
        self.cross();
        for b in self.order.clone() {
            let (out, cond, ev, _) = self.exprs(p, b, true)?;
            let x = self.blocks.at_mut(b);
            x.stmts = out;
            x.cond = cond.map(|c| boolctx(&c));
            x.left = ev;
        }
        match self.loops().and_then(|_| self.structure()) {
            Ok(b) => Ok(b),
            Err(e) => {
                self.why = Some(e);
                self.machine(p)
            }
        }
    }
}

fn mapped(o: &O, m: &HashMap<Id, Id>) -> O {
    match o {
        O::V(i, n) => match m.get(i) {
            Some(j) => O::V(*j, *n),
            None => o.clone(),
        },
        _ => o.clone(),
    }
}

/// put a finished condition together
fn grow(t: &Tree, l: E) -> E {
    let and = |a: &E, b: &E| mk(X::And(a.clone(), b.clone()));
    let or = |a: &E, b: &E| mk(X::Or(a.clone(), b.clone()));
    match t {
        Tree::Cond(a, x) => {
            let l = boolctx(&l);
            if *a {
                and(&l, x)
            } else {
                or(&l, x)
            }
        }
        Tree::Val(None, Some(e2)) => or(&l, e2),
        Tree::Val(Some(e1), None) => and(&l, e1),
        Tree::Val(Some(e1), Some(e2)) => {
            let l = boolctx(&l);
            let b = |e: &E| if let X::Bool(b) = e.k { Some(b) } else { None };
            let (k1, k2) = (b(e1), b(e2));
            if isbool(&l) {
                match (k1, k2) {
                    (Some(true), Some(false)) => return l,
                    (Some(false), Some(true)) => return neg(&l),
                    (_, Some(false)) => return and(&l, e1),
                    (Some(true), _) => return or(&l, e2),
                    (Some(false), _) => return and(&neg(&l), e2),
                    (_, Some(true)) => return or(&neg(&l), e1),
                    _ => {}
                }
            }
            if matches!(e1.k, X::Func(..) | X::Tab(..) | X::Str(_) | X::Num(_) | X::Bool(true)) {
                return or(&and(&l, e1), e2);
            }
            mk(X::Ifx(l, e1.clone(), e2.clone()))
        }
        Tree::Val(None, None) => l,
        Tree::Three(x, y, side) => {
            let l = boolctx(&l);
            if *side {
                or(&and(&l, x), y)
            } else {
                and(&or(&l, x), y)
            }
        }
    }
}
