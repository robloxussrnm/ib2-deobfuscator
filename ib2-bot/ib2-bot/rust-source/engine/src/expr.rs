//! expressions, statements, variables
use crate::ir::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub type V = u32;
pub type E = Rc<Ex>;
pub type Res<T> = Result<T, String>;

pub struct Ex {
    pub k: X,
    pub reads: Rc<Vec<V>>,
    pub heap: bool,
    pub side: bool,
}

pub enum X {
    Nil,
    Bool(bool),
    Num(Num),
    Str(Bytes),
    Var(V),
    One(E),
    Glob(String),
    GlobX(E),
    Dots,
    Sel(i32),
    Unk,
    Idx(E, E),
    Bin(Op, E, E),
    Un(Op, E),
    And(E, E),
    Or(E, E),
    Ifx(E, E, E),
    Call(E, Vec<E>, bool),
    MCall(E, String, Vec<E>, bool),
    Tab(Vec<(Option<E>, E)>, bool),
    Func(u32, RefCell<Vec<V>>),
}

impl Ex {
    pub fn is_const(&self) -> bool {
        matches!(self.k, X::Nil | X::Bool(_) | X::Num(_) | X::Str(_))
    }
}

fn union(parts: &[&E]) -> Rc<Vec<V>> {
    let full: Vec<&&E> = parts.iter().filter(|p| !p.reads.is_empty()).collect();
    match full.len() {
        0 => Rc::new(vec![]),
        1 => full[0].reads.clone(),
        _ => {
            let mut r: Vec<V> = full.iter().flat_map(|p| p.reads.iter().copied()).collect();
            r.sort_unstable();
            r.dedup();
            Rc::new(r)
        }
    }
}

pub fn kids(k: &X) -> Vec<&E> {
    match k {
        X::Nil | X::Bool(_) | X::Num(_) | X::Str(_) | X::Var(_) | X::Glob(_) | X::Dots | X::Sel(_) | X::Unk | X::Func(..) => vec![],
        X::One(a) | X::GlobX(a) | X::Un(_, a) => vec![a],
        X::Idx(a, b) | X::Bin(_, a, b) | X::And(a, b) | X::Or(a, b) => vec![a, b],
        X::Ifx(a, b, c) => vec![a, b, c],
        X::Call(f, l, _) | X::MCall(f, _, l, _) => std::iter::once(f).chain(l).collect(),
        X::Tab(l, _) => l.iter().flat_map(|(a, b)| a.iter().chain(std::iter::once(b))).collect(),
    }
}

pub fn mk(k: X) -> E {
    flagged(k, false, false)
}

/// new expression; heap: it reads something that other code can change, side: it runs other code
pub fn flagged(k: X, heap: bool, side: bool) -> E {
    let (reads, h, s) = {
        let p = kids(&k);
        (union(&p), p.iter().any(|x| x.heap), p.iter().any(|x| x.side))
    };
    let reads = if let X::Var(v) = k { Rc::new(vec![v]) } else { reads };
    Rc::new(Ex { k, reads, heap: heap || h, side: side || s })
}

/// like flagged, but the heap flag is given and not inherited
pub fn heapset(k: X, heap: bool) -> E {
    let e = flagged(k, false, false);
    let mut e = Rc::try_unwrap(e).ok().unwrap();
    e.heap = heap;
    Rc::new(e)
}

pub fn evar(v: V) -> E {
    mk(X::Var(v))
}

pub fn enum_(n: i64) -> E {
    mk(X::Num(Num::I(n)))
}

pub fn elit(o: &O) -> Option<E> {
    Some(mk(match o {
        O::Nil => X::Nil,
        O::Bool(b) => X::Bool(*b),
        O::Num(n) => X::Num(n.clone()),
        O::Str(s) => X::Str(s.clone()),
        _ => return None,
    }))
}

pub fn is_cmp(op: &str) -> bool {
    matches!(op, "==" | "~=" | "<" | "<=" | ">" | ">=")
}

pub fn isbool(e: &E) -> bool {
    match &e.k {
        X::Bin(op, ..) => is_cmp(op),
        X::Un(op, _) => *op == "not ",
        X::Bool(_) => true,
        X::And(a, b) | X::Or(a, b) => isbool(a) && isbool(b),
        _ => false,
    }
}

pub fn neg(e: &E) -> E {
    match &e.k {
        X::Un("not ", a) => a.clone(),
        X::Bin("==", a, b) => mk(X::Bin("~=", a.clone(), b.clone())),
        X::Bin("~=", a, b) => mk(X::Bin("==", a.clone(), b.clone())),
        X::Bool(b) => mk(X::Bool(!b)),
        X::Nil => mk(X::Bool(true)),
        X::Num(_) | X::Str(_) => mk(X::Bool(false)),
        X::And(a, b) if negok(a) && negok(b) => mk(X::Or(neg(a), neg(b))),
        X::Or(a, b) if negok(a) && negok(b) => mk(X::And(neg(a), neg(b))),
        _ => mk(X::Un("not ", e.clone())),
    }
}

pub fn negok(e: &E) -> bool {
    match &e.k {
        X::Un("not ", _) | X::Bin("==" | "~=", ..) => true,
        X::And(a, b) | X::Or(a, b) => negok(a) && negok(b),
        _ => false,
    }
}

pub fn boolctx(e: &E) -> E {
    let mut e = e.clone();
    while let X::Un("not ", a) = &e.k {
        let n = match &a.k {
            X::Un("not ", b) => b.clone(),
            _ => break,
        };
        e = n;
    }
    if let X::Bin(op, a, b) = &e.k {
        if let (true, X::Bool(v)) = (*op == "==" || *op == "~=", &b.k) {
            if isbool(a) {
                return if (*op == "==") == *v { boolctx(a) } else { boolctx(&neg(a)) };
            }
        }
    }
    e
}

/// rebuild an expression: f gives a replacement for a variable or None
pub fn replace(e: &E, f: &dyn Fn(V) -> Option<E>) -> E {
    let g = |x: &E| replace(x, f);
    let k = match &e.k {
        X::Var(v) => return f(*v).unwrap_or_else(|| e.clone()),
        X::Nil | X::Bool(_) | X::Num(_) | X::Str(_) | X::Glob(_) | X::Dots | X::Sel(_) | X::Unk | X::Func(..) => return e.clone(),
        X::One(a) => X::One(g(a)),
        X::GlobX(a) => X::GlobX(g(a)),
        X::Un(o, a) => X::Un(o, g(a)),
        X::Idx(a, b) => X::Idx(g(a), g(b)),
        X::Bin(o, a, b) => X::Bin(o, g(a), g(b)),
        X::And(a, b) => X::And(g(a), g(b)),
        X::Or(a, b) => X::Or(g(a), g(b)),
        X::Ifx(a, b, c) => X::Ifx(g(a), g(b), g(c)),
        X::Call(h, l, o) => X::Call(g(h), l.iter().map(g).collect(), *o),
        X::MCall(h, m, l, o) => X::MCall(g(h), m.clone(), l.iter().map(g).collect(), *o),
        X::Tab(l, o) => X::Tab(l.iter().map(|(a, b)| (a.as_ref().map(g), g(b))).collect(), *o),
    };
    Rc::new(Ex { k, reads: e.reads.clone(), heap: e.heap, side: e.side })
}

#[derive(Clone)]
pub enum L {
    Var(V),
    Glob(String),
    GlobX(E),
    Idx(E, E),
}

#[derive(Clone)]
pub enum S {
    Local(Vec<V>, Vec<E>),
    LocalFunc(V, E),
    Assign(Vec<L>, Vec<E>, bool),
    Call(E),
    Return(Vec<E>, bool),
    If(E, Vec<S>, Vec<S>),
    ForTest([V; 3], Vec<S>, Vec<S>),
    Loop(Vec<S>),
    While(Vec<S>, E),
    Repeat(Vec<S>, E),
    ForNum(V, E, E, Option<E>, Vec<S>),
    ForIn(Vec<V>, Vec<E>, Vec<S>),
    Break,
    Continue,
    Trap,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Up {
    No,
    Yes,
    In(V),
}

pub struct Var {
    pub kind: u8,
    pub key: Option<(u8, i64)>,
    pub name: Option<String>,
    pub hint: Option<String>,
    pub captured: bool,
    pub defs: i32,
    pub param: bool,
    pub loopvar: bool,
    pub nodecl: bool,
    pub isnew: bool,
    pub sticky: bool,
    pub closed: bool,
    pub mutated: bool,
    pub alias: Option<V>,
    pub up: Up,
    pub owner: u32,
}

/// what all functions of one script share
pub struct Prog {
    pub vars: Vec<Var>,
    pub protos: HashMap<u32, Rc<Proto>>,
    pub nid: Id,
    pub marktraps: bool,
    /// registers are the original ones of a Lua 5.1 compiler: one register is one variable
    pub steady: bool,
    pub errors: usize,
    pub globals: BTreeSet<String>,
    pub setglobals: HashSet<String>,
    pub setsup: HashMap<u32, HashSet<i64>>,
    pub serial: u32,
    pub taken: HashMap<String, i64>,
}

pub fn latin(b: &[u8]) -> String {
    b.iter().map(|c| *c as char).collect()
}

impl Prog {
    pub fn new(ps: Vec<Proto>, marktraps: bool, steady: bool) -> Prog {
        let mut p = Prog {
            vars: vec![],
            protos: HashMap::new(),
            nid: 1 << 40,
            marktraps,
            steady,
            errors: 0,
            globals: BTreeSet::new(),
            setglobals: HashSet::new(),
            setsup: HashMap::new(),
            serial: 0,
            taken: HashMap::new(),
        };
        p.globals.insert("error".into());
        for d in ps {
            for e in d.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                match &e.k {
                    K::Getg(O::Str(s)) => {
                        p.globals.insert(latin(s));
                    }
                    K::Setg(O::Str(s), _) => {
                        p.globals.insert(latin(s));
                        p.setglobals.insert(latin(s));
                    }
                    _ => {}
                }
            }
            p.protos.insert(d.id, Rc::new(d));
        }
        p
    }

    pub fn newid(&mut self) -> Id {
        self.nid += 1;
        self.nid
    }

    pub fn var(&mut self, kind: u8, key: Option<(u8, i64)>, owner: u32) -> V {
        self.vars.push(Var {
            kind,
            key,
            name: None,
            hint: None,
            captured: false,
            defs: 0,
            param: false,
            loopvar: false,
            nodecl: false,
            isnew: false,
            sticky: false,
            closed: false,
            mutated: false,
            alias: None,
            up: Up::No,
            owner,
        });
        (self.vars.len() - 1) as V
    }

    pub fn v(&self, v: V) -> &Var {
        &self.vars[v as usize]
    }

    pub fn vm(&mut self, v: V) -> &mut Var {
        &mut self.vars[v as usize]
    }

    pub fn rep(&self, mut v: V) -> V {
        while let Some(a) = self.vars[v as usize].alias {
            v = a;
        }
        v
    }

    /// does function pid (or one inside it) assign its captured variable number j?
    pub fn sets(&mut self, pid: u32, j: i64) -> bool {
        if !self.setsup.contains_key(&pid) {
            self.setsup.insert(pid, HashSet::new());
            if let Some(d) = self.protos.get(&pid).cloned() {
                for e in d.code.iter().flat_map(|c| &c.1).flat_map(|r| &r.ev) {
                    match &e.k {
                        K::Set(b'u', n, _) | K::New(b'u', n, _) => {
                            self.setsup.get_mut(&pid).unwrap().insert(*n);
                        }
                        K::Clos(c, l) => {
                            for (q, o) in l.iter().enumerate() {
                                if let O::Cell(b'u', n) = o {
                                    if self.sets(*c, q as i64 + 1) {
                                        self.setsup.get_mut(&pid).unwrap().insert(*n);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        self.setsup[&pid].contains(&j)
    }
}

pub fn ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && (b[0].is_ascii_alphabetic() || b[0] == b'_') && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

pub fn hard(s: &str) -> bool {
    matches!(
        s,
        "and" | "break" | "do" | "else" | "elseif" | "end" | "false" | "for" | "function" | "if" | "in" | "local" | "nil" | "not" | "or" | "repeat" | "return" | "then" | "true" | "until" | "while"
    )
}

pub fn plain(s: &str) -> bool {
    ident(s) && !hard(s)
}
