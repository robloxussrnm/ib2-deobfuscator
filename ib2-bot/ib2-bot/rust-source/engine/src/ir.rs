//! instruction traces that the lifter prints, and the types shared by all passes
use std::rc::Rc;

pub type Id = i64;

#[derive(Clone, Debug)]
pub enum Num {
    I(i64),
    F(f64),
    S(&'static str),
}

impl Num {
    pub fn val(&self) -> Option<f64> {
        match self {
            Num::I(i) => Some(*i as f64),
            Num::F(f) => Some(*f),
            Num::S(_) => None,
        }
    }
    pub fn is(&self, n: i64) -> bool {
        self.val() == Some(n as f64)
    }
}

impl PartialEq for Num {
    fn eq(&self, o: &Num) -> bool {
        match (self, o) {
            (Num::S(a), Num::S(b)) => a == b,
            (Num::I(a), Num::I(b)) => a == b,
            _ => match (self.val(), o.val()) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            },
        }
    }
}

pub type Bytes = Rc<[u8]>;

/// operand
#[derive(Clone, Debug, PartialEq)]
pub enum O {
    V(Id, i32),
    Va(i32),
    Nil,
    Bool(bool),
    Num(Num),
    Str(Bytes),
    Cell(u8, i64),
    Open(Id),
    VaOpen(i32),
    X(String),
}

impl O {
    pub fn is_const(&self) -> bool {
        matches!(self, O::Nil | O::Bool(_) | O::Num(_) | O::Str(_))
    }
}

pub type Op = &'static str;

#[derive(Clone, Debug, PartialEq)]
pub enum K {
    Get(u8, i64),
    New(u8, i64, O),
    Set(u8, i64, O),
    Getg(O),
    Setg(O, O),
    Idx(O, O),
    Setidx(O, O, O),
    Bin(Op, O, O),
    Un(Op, O),
    Call(O, Vec<O>),
    Tab(Vec<O>, Vec<(O, O)>),
    Clos(u32, Vec<O>),
    Br(O, bool),
    Close(i64),
    /// a finished condition: left operand and how to build the expression (index into Func::trees)
    Tree(O, usize),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ev {
    pub id: Id,
    pub k: K,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Exit {
    Next(i64),
    Ret(Vec<O>),
    For([i64; 3], i64, i64),
    Trap,
    Err,
}

impl Exit {
    pub fn targets(&self) -> Vec<i64> {
        match self {
            Exit::Next(a) => vec![*a],
            Exit::For(_, a, b) => vec![*a, *b],
            _ => vec![],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Run {
    pub dec: Vec<bool>,
    pub ev: Vec<Ev>,
    pub x: Exit,
}

pub type Runs = Vec<Run>;

#[derive(Clone, Debug)]
pub struct Proto {
    pub id: u32,
    pub n: i64,
    pub base: i64,
    pub vararg: bool,
    pub params: Vec<i64>,
    pub entry: i64,
    pub code: Vec<(i64, Runs)>,
}

/// a map that remembers the order in which keys were added
#[derive(Clone)]
pub struct OMap<V> {
    pub order: Vec<i64>,
    pub map: std::collections::HashMap<i64, V>,
}

impl<V> OMap<V> {
    pub fn new() -> Self {
        OMap { order: vec![], map: Default::default() }
    }
    pub fn insert(&mut self, k: i64, v: V) {
        if self.map.insert(k, v).is_none() {
            self.order.push(k);
        }
    }
    pub fn remove(&mut self, k: i64) -> Option<V> {
        let r = self.map.remove(&k);
        if r.is_some() {
            self.order.retain(|x| *x != k);
        }
        r
    }
    pub fn has(&self, k: i64) -> bool {
        self.map.contains_key(&k)
    }
    pub fn get(&self, k: i64) -> Option<&V> {
        self.map.get(&k)
    }
    pub fn at(&self, k: i64) -> &V {
        &self.map[&k]
    }
    pub fn at_mut(&mut self, k: i64) -> &mut V {
        self.map.get_mut(&k).unwrap()
    }
    pub fn keys(&self) -> Vec<i64> {
        self.order.clone()
    }
}

// ---------------------------------------------------------------- reading the lifter output

enum J {
    Num(Num),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
    Null,
}

struct P<'a> {
    b: &'a [u8],
    p: usize,
}

type R<T> = Result<T, String>;

impl<'a> P<'a> {
    fn ws(&mut self) {
        while self.p < self.b.len() && self.b[self.p] <= b' ' {
            self.p += 1;
        }
    }
    fn val(&mut self) -> R<J> {
        self.ws();
        let c = *self.b.get(self.p).ok_or("json end")?;
        match c {
            b'[' => {
                self.p += 1;
                let mut v = vec![];
                loop {
                    self.ws();
                    match self.b.get(self.p) {
                        Some(b']') => {
                            self.p += 1;
                            return Ok(J::Arr(v));
                        }
                        Some(b',') => self.p += 1,
                        Some(_) => v.push(self.val()?),
                        None => return Err("json array".into()),
                    }
                }
            }
            b'{' => {
                self.p += 1;
                let mut v = vec![];
                loop {
                    self.ws();
                    match self.b.get(self.p) {
                        Some(b'}') => {
                            self.p += 1;
                            return Ok(J::Obj(v));
                        }
                        Some(b',') => self.p += 1,
                        Some(b'"') => {
                            let k = self.string()?;
                            self.ws();
                            if self.b.get(self.p) != Some(&b':') {
                                return Err("json object".into());
                            }
                            self.p += 1;
                            let x = self.val()?;
                            v.push((k, x));
                        }
                        _ => return Err("json object".into()),
                    }
                }
            }
            b'"' => Ok(J::Str(self.string()?)),
            b'n' => {
                self.p += 4;
                Ok(J::Null)
            }
            b't' => {
                self.p += 4;
                Ok(J::Num(Num::I(1)))
            }
            b'f' => {
                self.p += 5;
                Ok(J::Num(Num::I(0)))
            }
            _ => {
                let s = self.p;
                while self.p < self.b.len() && matches!(self.b[self.p], b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E') {
                    self.p += 1;
                }
                let t = std::str::from_utf8(&self.b[s..self.p]).map_err(|_| "json number")?;
                if t.is_empty() {
                    return Err("json value".into());
                }
                if let Ok(i) = t.parse::<i64>() {
                    return Ok(J::Num(Num::I(i)));
                }
                Ok(J::Num(Num::F(t.parse::<f64>().map_err(|_| "json number")?)))
            }
        }
    }
    fn string(&mut self) -> R<String> {
        self.p += 1;
        let mut o: Vec<u8> = vec![];
        while let Some(&c) = self.b.get(self.p) {
            self.p += 1;
            match c {
                b'"' => return Ok(String::from_utf8_lossy(&o).into_owned()),
                b'\\' => {
                    if let Some(&d) = self.b.get(self.p) {
                        o.push(d);
                    }
                    self.p += 1;
                }
                _ => o.push(c),
            }
        }
        Err("json string".into())
    }
}

impl J {
    fn arr(&self) -> R<&[J]> {
        match self {
            J::Arr(v) => Ok(v),
            _ => Err("array expected".into()),
        }
    }
    fn int(&self) -> R<i64> {
        match self {
            J::Num(Num::I(i)) => Ok(*i),
            J::Num(Num::F(f)) => Ok(*f as i64),
            _ => Err("number expected".into()),
        }
    }
    fn str(&self) -> R<&str> {
        match self {
            J::Str(s) => Ok(s),
            _ => Err("string expected".into()),
        }
    }
    fn get(&self, k: &str) -> R<&J> {
        match self {
            J::Obj(v) => v.iter().find(|x| x.0 == k).map(|x| &x.1).ok_or_else(|| format!("missing {}", k)),
            _ => Err("object expected".into()),
        }
    }
}

pub fn unhex(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let h = |c: u8| match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => 0,
    };
    b.chunks(2).filter(|c| c.len() == 2).map(|c| h(c[0]) * 16 + h(c[1])).collect()
}

const OPS: [&str; 15] = ["==", "~=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%", "^", "//", "..", "#"];

fn opname(s: &str) -> R<Op> {
    if s == "not " {
        return Ok("not ");
    }
    OPS.iter().find(|x| **x == s).copied().ok_or_else(|| format!("operator {}", s))
}

fn operand(j: &J) -> R<O> {
    let a = j.arr()?;
    let t = a.first().ok_or("operand")?.str()?;
    Ok(match t {
        "v" => {
            let i = a[1].int()?;
            let x = a[2].int()? as i32;
            if i == -1 {
                O::Va(x)
            } else {
                O::V(i, x)
            }
        }
        "d" => match &a[1] {
            J::Num(n) => O::Num(n.clone()),
            J::Str(s) => O::Num(Num::S(match s.as_str() {
                "nan" => "nan",
                "inf" => "inf",
                "-inf" => "-inf",
                _ => "-0",
            })),
            _ => return Err("number operand".into()),
        },
        "s" => O::Str(unhex(a[1].str()?).into()),
        "b" => O::Bool(a[1].int()? != 0),
        "n" => O::Nil,
        "cell" => O::Cell(a[1].str()?.as_bytes()[0], a[2].int()?),
        _ => O::X(a.get(1).and_then(|x| x.str().ok()).unwrap_or(t).to_string()),
    })
}

fn operands(j: &J) -> R<Vec<O>> {
    j.arr()?.iter().map(operand).collect()
}

fn event(j: &J) -> R<Ev> {
    let a = j.arr()?;
    let id = a[0].int()?;
    let need = |n: usize| if a.len() > n { Ok(()) } else { Err("short event".to_string()) };
    let kind = |j: &J| -> R<u8> { Ok(j.str()?.as_bytes()[0]) };
    let k = match a[1].str()? {
        "get" => K::Get(kind(&a[2])?, a[3].int()?),
        "set" => {
            need(4)?;
            K::Set(kind(&a[2])?, a[3].int()?, operand(&a[4])?)
        }
        "new" => {
            need(4)?;
            K::New(kind(&a[2])?, a[3].int()?, operand(&a[4])?)
        }
        "getg" => K::Getg(operand(&a[2])?),
        "setg" => K::Setg(operand(&a[2])?, operand(&a[3])?),
        "idx" => K::Idx(operand(&a[2])?, operand(&a[3])?),
        "setidx" => {
            need(4)?;
            K::Setidx(operand(&a[2])?, operand(&a[3])?, operand(&a[4])?)
        }
        "bin" => {
            need(4)?;
            K::Bin(opname(a[2].str()?)?, operand(&a[3])?, operand(&a[4])?)
        }
        "un" => K::Un(opname(a[2].str()?)?, operand(&a[3])?),
        "call" => K::Call(operand(&a[2])?, operands(&a[3])?),
        "tab" => K::Tab(operands(&a[2])?, a[3].arr()?.iter().map(|p| Ok((operand(&p.arr()?[0])?, operand(&p.arr()?[1])?))).collect::<R<Vec<_>>>()?),
        "clos" => K::Clos(a[2].int()? as u32, operands(&a[3])?),
        "br" => K::Br(operand(&a[2])?, a[3].int()? != 0),
        "close" => K::Close(a[2].int()?),
        x => return Err(format!("event {}", x)),
    };
    Ok(Ev { id, k })
}

pub fn proto(line: &[u8]) -> R<Proto> {
    let j = P { b: line, p: 0 }.val()?;
    let mut code = vec![];
    for c in j.get("code")?.arr()? {
        let c = c.arr()?;
        let mut runs = vec![];
        for r in c[2].arr()? {
            let r = r.arr()?;
            let dec = r[0].arr()?.iter().map(|x| Ok(x.int()? != 0)).collect::<R<Vec<_>>>()?;
            let ev = r[1].arr()?.iter().map(event).collect::<R<Vec<_>>>()?;
            let x = r[2].arr()?;
            let x = match x[0].str()? {
                "next" => Exit::Next(x[1].int()?),
                "ret" => Exit::Ret(operands(&x[1])?),
                "trap" => Exit::Trap,
                _ => Exit::Err,
            };
            runs.push(Run { dec, ev, x });
        }
        code.push((c[0].int()?, runs));
    }
    if code.is_empty() {
        return Err("empty function".into());
    }
    Ok(Proto {
        id: j.get("id")?.int()? as u32,
        n: j.get("n")?.int()?,
        base: j.get("base")?.int()?,
        vararg: j.get("vararg")?.int()? != 0,
        params: vec![],
        entry: code[0].0,
        code,
    })
}
