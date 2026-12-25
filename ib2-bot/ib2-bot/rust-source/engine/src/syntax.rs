//! a small Luau parser: byte spans and resolved local variables, no types
pub type Span = (usize, usize);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Loc {
    pub name: String,
    pub id: u32,
}

pub enum X {
    Num,
    Bool,
    Nil,
    Str,
    Dots,
    Local(Loc),
    Global(String),
    Index(Box<Ex>, Box<Ex>),
    Name(Box<Ex>),
    Call(Box<Ex>, Vec<Ex>),
    Func(Box<Func>),
    /// computed key, value
    Table(Vec<(Option<Ex>, Ex)>),
    Un(&'static str, Box<Ex>),
    Bin(&'static str, Box<Ex>, Box<Ex>),
    Group(Box<Ex>),
    IfElse(Box<Ex>, Box<Ex>, Box<Ex>),
    /// a plain name in front of = in a table
    Field(String),
}

pub struct Ex {
    pub sp: Span,
    pub k: X,
}

impl Ex {
    /// without brackets around it
    pub fn un(&self) -> &Ex {
        let mut e = self;
        while let X::Group(a) = &e.k {
            e = a;
        }
        e
    }
    pub fn local(&self) -> Option<&Loc> {
        if let X::Local(l) = &self.un().k {
            Some(l)
        } else {
            None
        }
    }
}

pub struct Func {
    pub params: Vec<Loc>,
    pub vararg: bool,
    pub body: Vec<St>,
}

pub enum S {
    If(Ex, Vec<St>, Option<Vec<St>>),
    While(Ex, Vec<St>),
    Repeat(Vec<St>, Ex),
    Assign(Vec<Ex>, Vec<Ex>),
    Local(Vec<Loc>, Vec<Ex>),
    Compound(Ex, Ex),
    Return(Vec<Ex>),
    Expr(Ex),
    Do(Vec<St>),
    For(Loc, Vec<Ex>, Vec<St>),
    ForIn(Vec<Loc>, Vec<Ex>, Vec<St>),
    LocalFunc(Loc, Ex),
    FuncStat(Ex, Ex),
    Break,
    Continue,
}

pub struct St {
    pub sp: Span,
    pub k: S,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Tk {
    Name,
    Key,
    Num,
    Str,
    Sym,
    End,
}

pub struct Parser<'a> {
    s: &'a [u8],
    k: Tk,
    a: usize,
    b: usize,
    last: usize,
    scope: Vec<Loc>,
    n: u32,
    depth: u32,
    fns: Vec<bool>,
}

type R<T> = Result<T, usize>;

const SYMS: [&str; 41] = [
    "...", "..=", "//=", "..", "//", "==", "~=", "<=", ">=", "::", "->", "+=", "-=", "*=", "/=", "%=", "^=", "+", "-", "*", "/", "%", "^", "#", "<", ">", "=", "(", ")", "{", "}", "[", "]", ";", ":", ",", ".", "?", "|", "&", "@",
];

fn binary(s: &str) -> Option<(&'static str, u32, u32)> {
    Some(match s {
        "or" => ("or", 1, 1),
        "and" => ("and", 2, 2),
        "<" => ("<", 3, 3),
        "<=" => ("<=", 3, 3),
        ">" => (">", 3, 3),
        ">=" => (">=", 3, 3),
        "==" => ("==", 3, 3),
        "~=" => ("~=", 3, 3),
        ".." => ("..", 5, 4),
        "+" => ("+", 6, 6),
        "-" => ("-", 6, 6),
        "*" => ("*", 7, 7),
        "/" => ("/", 7, 7),
        "//" => ("//", 7, 7),
        "%" => ("%", 7, 7),
        "^" => ("^", 10, 9),
        _ => return None,
    })
}

impl<'a> Parser<'a> {
    pub fn chunk(s: &'a [u8]) -> R<Vec<St>> {
        Self::counted(s).map(|x| x.0)
    }

    /// the statements and how many local variables there are
    pub fn counted(s: &'a [u8]) -> R<(Vec<St>, u32)> {
        let mut p = Parser { s, k: Tk::End, a: 0, b: 0, last: 0, scope: vec![], n: 0, depth: 0, fns: vec![true] };
        if s.starts_with(b"#!") {
            p.b = s.iter().position(|c| *c == b'\n').unwrap_or(s.len());
        }
        p.next()?;
        p.last = 0;
        let b = p.block()?;
        if p.k != Tk::End {
            return Err(p.a);
        }
        Ok((b, p.n))
    }

    /// closing position of [[ or [=[ that starts at i
    fn long(&self, i: usize) -> Option<R<usize>> {
        let mut j = i + 1;
        while self.s.get(j) == Some(&b'=') {
            j += 1;
        }
        if self.s.get(j) != Some(&b'[') {
            return None;
        }
        let mut end = vec![b']'];
        end.resize(j - i, b'=');
        end.push(b']');
        Some(self.s[j + 1..].windows(end.len()).position(|w| w == end).map(|p| j + 1 + p + end.len()).ok_or(i))
    }

    fn next(&mut self) -> R<()> {
        self.last = self.b;
        let s = self.s;
        let mut i = self.b;
        loop {
            while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | b'\r' | 11 | 12) {
                i += 1;
            }
            if s[i..].starts_with(b"--") {
                i += 2;
                if s.get(i) == Some(&b'[') {
                    if let Some(e) = self.long(i) {
                        i = e?;
                        continue;
                    }
                }
                while i < s.len() && s[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            break;
        }
        self.a = i;
        let c = match s.get(i) {
            Some(c) => *c,
            None => {
                self.k = Tk::End;
                self.b = i;
                return Ok(());
            }
        };
        let word = |c: &u8| c.is_ascii_alphanumeric() || *c == b'_';
        if c.is_ascii_alphabetic() || c == b'_' {
            while i < s.len() && word(&s[i]) {
                i += 1;
            }
            let t = std::str::from_utf8(&s[self.a..i]).unwrap();
            self.k = if crate::expr::hard(t) { Tk::Key } else { Tk::Name };
        } else if c.is_ascii_digit() || c == b'.' && s.get(i + 1).map_or(false, |x| x.is_ascii_digit()) {
            let hex = s[i..].starts_with(b"0x") || s[i..].starts_with(b"0X");
            while i < s.len() && (word(&s[i]) || s[i] == b'.' || !hex && matches!(s[i], b'+' | b'-') && matches!(s[i - 1], b'e' | b'E')) {
                i += 1;
            }
            self.k = Tk::Num;
        } else if c == b'"' || c == b'\'' {
            i += 1;
            loop {
                match s.get(i) {
                    None | Some(b'\n') => return Err(self.a),
                    Some(b'\\') => {
                        i += 1;
                        if s.get(i) == Some(&b'z') {
                            i += 1;
                            while i < s.len() && s[i].is_ascii_whitespace() {
                                i += 1;
                            }
                        } else if s[i..].starts_with(b"\r\n") {
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                    Some(x) => {
                        i += 1;
                        if *x == c {
                            break;
                        }
                    }
                }
            }
            self.k = Tk::Str;
        } else {
            if c == b'[' {
                if let Some(e) = self.long(i) {
                    self.b = e?;
                    self.k = Tk::Str;
                    return Ok(());
                }
            }
            let t = SYMS.iter().find(|t| s[i..].starts_with(t.as_bytes())).ok_or(i)?;
            i += t.len();
            self.k = Tk::Sym;
        }
        self.b = i;
        Ok(())
    }

    fn text(&self) -> &'a str {
        if matches!(self.k, Tk::Str | Tk::End | Tk::Num) {
            return "";
        }
        std::str::from_utf8(&self.s[self.a..self.b]).unwrap_or("")
    }

    fn is(&self, t: &str) -> bool {
        self.text() == t
    }

    fn eat(&mut self, t: &str) -> R<bool> {
        if self.is(t) {
            self.next()?;
            return Ok(true);
        }
        Ok(false)
    }

    fn want(&mut self, t: &str) -> R<()> {
        if self.eat(t)? {
            Ok(())
        } else {
            Err(self.a)
        }
    }

    fn name(&mut self) -> R<String> {
        if self.k != Tk::Name {
            return Err(self.a);
        }
        let t = self.text().to_string();
        self.next()?;
        Ok(t)
    }

    fn declare(&mut self, name: String) -> Loc {
        self.n += 1;
        let l = Loc { name, id: self.n };
        self.scope.push(l.clone());
        l
    }

    fn block(&mut self) -> R<Vec<St>> {
        let n = self.scope.len();
        let b = self.open()?;
        self.scope.truncate(n);
        Ok(b)
    }

    /// a block whose variables stay visible
    fn open(&mut self) -> R<Vec<St>> {
        let mut l = vec![];
        while self.k != Tk::End && !matches!(self.text(), "end" | "else" | "elseif" | "until") {
            let a = self.a;
            let k = self.stat()?;
            let last = matches!(k, S::Return(_) | S::Break | S::Continue);
            l.push(St { sp: (a, self.last), k });
            self.eat(";")?;
            if last {
                break;
            }
        }
        Ok(l)
    }

    fn inner(&mut self) -> R<Vec<St>> {
        let b = self.block()?;
        self.want("end")?;
        Ok(b)
    }

    fn stat(&mut self) -> R<S> {
        self.depth += 1;
        if self.depth > 5000 {
            return Err(self.a);
        }
        let r = self.stat1();
        self.depth -= 1;
        r
    }

    fn ifs(&mut self) -> R<S> {
        let c = self.expr(0)?;
        self.want("then")?;
        let a = self.block()?;
        let at = self.a;
        if self.eat("elseif")? {
            let k = self.ifs()?;
            return Ok(S::If(c, a, Some(vec![St { sp: (at, self.last), k }])));
        }
        let b = if self.eat("else")? { Some(self.block()?) } else { None };
        self.want("end")?;
        Ok(S::If(c, a, b))
    }

    fn stat1(&mut self) -> R<S> {
        match self.text() {
            "if" => {
                self.next()?;
                self.ifs()
            }
            "while" => {
                self.next()?;
                let c = self.expr(0)?;
                self.want("do")?;
                Ok(S::While(c, self.inner()?))
            }
            "do" => {
                self.next()?;
                Ok(S::Do(self.inner()?))
            }
            "repeat" => {
                self.next()?;
                let n = self.scope.len();
                let b = self.open()?;
                self.want("until")?;
                let c = self.expr(0)?;
                self.scope.truncate(n);
                Ok(S::Repeat(b, c))
            }
            "for" => {
                self.next()?;
                let mut v = vec![self.name()?];
                let num = self.is("=");
                while !num && self.eat(",")? {
                    v.push(self.name()?);
                }
                self.want(if num { "=" } else { "in" })?;
                let e = self.list()?;
                self.want("do")?;
                let n = self.scope.len();
                let mut v: Vec<Loc> = v.into_iter().map(|x| self.declare(x)).collect();
                let b = self.inner()?;
                self.scope.truncate(n);
                Ok(if num { S::For(v.remove(0), e, b) } else { S::ForIn(v, e, b) })
            }
            "function" => {
                let a = self.a;
                self.next()?;
                let p = self.a;
                let n = self.name()?;
                let mut e = Ex { sp: (p, self.last), k: self.lookup(n) };
                let mut me = false;
                while !me && matches!(self.text(), "." | ":") {
                    me = self.is(":");
                    self.next()?;
                    self.name()?;
                    e = Ex { sp: (p, self.last), k: X::Name(Box::new(e)) };
                }
                Ok(S::FuncStat(e, self.func(a, me)?))
            }
            "local" => {
                self.next()?;
                let a = self.a;
                if self.eat("function")? {
                    let n = self.name()?;
                    let l = self.declare(n);
                    return Ok(S::LocalFunc(l, self.func(a, false)?));
                }
                let mut v = vec![self.name()?];
                while self.eat(",")? {
                    v.push(self.name()?);
                }
                let e = if self.eat("=")? { self.list()? } else { vec![] };
                Ok(S::Local(v.into_iter().map(|x| self.declare(x)).collect(), e))
            }
            "return" => {
                self.next()?;
                let end = self.k == Tk::End || matches!(self.text(), "end" | "else" | "elseif" | "until" | ";");
                Ok(S::Return(if end { vec![] } else { self.list()? }))
            }
            "break" => {
                self.next()?;
                Ok(S::Break)
            }
            _ => {
                let word = self.is("continue");
                let e = self.prefix()?;
                if matches!(e.k, X::Call(..)) {
                    return Ok(S::Expr(e));
                }
                if word && matches!(e.k, X::Global(_)) && !matches!(self.text(), "=" | "," | "+=" | "-=" | "*=" | "/=" | "//=" | "%=" | "^=" | "..=") {
                    return Ok(S::Continue);
                }
                if matches!(self.text(), "+=" | "-=" | "*=" | "/=" | "//=" | "%=" | "^=" | "..=") {
                    self.next()?;
                    return Ok(S::Compound(e, self.expr(0)?));
                }
                let mut v = vec![e];
                while self.eat(",")? {
                    v.push(self.prefix()?);
                }
                self.want("=")?;
                if v.iter().any(|x| !matches!(x.k, X::Local(_) | X::Global(_) | X::Index(..) | X::Name(_))) {
                    return Err(self.a);
                }
                Ok(S::Assign(v, self.list()?))
            }
        }
    }

    fn list(&mut self) -> R<Vec<Ex>> {
        let mut l = vec![self.expr(0)?];
        while self.eat(",")? {
            l.push(self.expr(0)?);
        }
        Ok(l)
    }

    fn lookup(&self, n: String) -> X {
        match self.scope.iter().rev().find(|x| x.name == n) {
            Some(l) => X::Local(l.clone()),
            None => X::Global(n),
        }
    }

    /// after the word function (and the name); a: where the function starts
    fn func(&mut self, a: usize, me: bool) -> R<Ex> {
        self.want("(")?;
        let n = self.scope.len();
        let mut params = vec![];
        if me {
            params.push(self.declare("self".into()));
        }
        let mut vararg = false;
        while !self.is(")") {
            if self.eat("...")? {
                vararg = true;
                break;
            }
            let x = self.name()?;
            params.push(self.declare(x));
            if !self.eat(",")? {
                break;
            }
        }
        self.want(")")?;
        self.fns.push(vararg);
        let body = self.inner()?;
        self.fns.pop();
        self.scope.truncate(n);
        Ok(Ex { sp: (a, self.last), k: X::Func(Box::new(Func { params, vararg, body })) })
    }

    fn prefix(&mut self) -> R<Ex> {
        let a = self.a;
        let mut e = if self.eat("(")? {
            let e = self.expr(0)?;
            self.want(")")?;
            Ex { sp: (a, self.last), k: X::Group(Box::new(e)) }
        } else {
            let n = self.name()?;
            Ex { sp: (a, self.last), k: self.lookup(n) }
        };
        loop {
            let k = match self.text() {
                "." => {
                    self.next()?;
                    self.name()?;
                    X::Name(Box::new(e))
                }
                "[" => {
                    self.next()?;
                    let i = self.expr(0)?;
                    self.want("]")?;
                    X::Index(Box::new(e), Box::new(i))
                }
                ":" => {
                    self.next()?;
                    self.name()?;
                    let f = Ex { sp: (a, self.last), k: X::Name(Box::new(e)) };
                    X::Call(Box::new(f), self.args()?)
                }
                "(" | "{" => X::Call(Box::new(e), self.args()?),
                _ if self.k == Tk::Str => X::Call(Box::new(e), self.args()?),
                _ => return Ok(e),
            };
            e = Ex { sp: (a, self.last), k };
        }
    }

    fn args(&mut self) -> R<Vec<Ex>> {
        if self.eat("(")? {
            let l = if self.is(")") { vec![] } else { self.list()? };
            self.want(")")?;
            return Ok(l);
        }
        if self.is("{") || self.k == Tk::Str {
            return Ok(vec![self.simple()?]);
        }
        Err(self.a)
    }

    fn simple(&mut self) -> R<Ex> {
        let a = self.a;
        let k = match self.k {
            Tk::Num => X::Num,
            Tk::Str => X::Str,
            _ => match self.text() {
                "nil" => X::Nil,
                "true" | "false" => X::Bool,
                "..." => {
                    if !self.fns.last().unwrap() {
                        return Err(self.a);
                    }
                    X::Dots
                }
                "function" => {
                    self.next()?;
                    return self.func(a, false);
                }
                "if" => {
                    self.next()?;
                    let c = self.expr(0)?;
                    self.want("then")?;
                    let x = self.expr(0)?;
                    let y = if self.is("elseif") {
                        self.simple_else()?
                    } else {
                        self.want("else")?;
                        self.expr(0)?
                    };
                    return Ok(Ex { sp: (a, self.last), k: X::IfElse(Box::new(c), Box::new(x), Box::new(y)) });
                }
                "{" => {
                    self.next()?;
                    let mut l = vec![];
                    while !self.is("}") {
                        if self.eat("[")? {
                            let k = self.expr(0)?;
                            self.want("]")?;
                            self.want("=")?;
                            l.push((Some(k), self.expr(0)?));
                        } else {
                            // name = value needs one more token
                            let (k, x, y, z) = (self.k, self.a, self.b, self.last);
                            let mut key = None;
                            if k == Tk::Name {
                                let name = self.text().to_string();
                                self.next()?;
                                if self.eat("=")? {
                                    key = Some(Ex { sp: (x, y), k: X::Field(name) });
                                } else {
                                    self.k = k;
                                    self.a = x;
                                    self.b = y;
                                    self.last = z;
                                }
                            }
                            l.push((key, self.expr(0)?));
                        }
                        if !self.eat(",")? && !self.eat(";")? {
                            break;
                        }
                    }
                    self.want("}")?;
                    return Ok(Ex { sp: (a, self.last), k: X::Table(l) });
                }
                _ => return self.prefix(),
            },
        };
        self.next()?;
        Ok(Ex { sp: (a, self.last), k })
    }

    fn simple_else(&mut self) -> R<Ex> {
        let a = self.a;
        self.want("elseif")?;
        let c = self.expr(0)?;
        self.want("then")?;
        let x = self.expr(0)?;
        let y = if self.is("elseif") {
            self.simple_else()?
        } else {
            self.want("else")?;
            self.expr(0)?
        };
        Ok(Ex { sp: (a, self.last), k: X::IfElse(Box::new(c), Box::new(x), Box::new(y)) })
    }

    fn expr(&mut self, lim: u32) -> R<Ex> {
        self.depth += 1;
        if self.depth > 5000 {
            return Err(self.a);
        }
        let a = self.a;
        let op = match self.text() {
            "not" => Some("not"),
            "-" => Some("-"),
            "#" => Some("#"),
            _ => None,
        };
        let mut l = match op {
            Some(op) => {
                self.next()?;
                let e = self.expr(8)?;
                Ex { sp: (a, self.last), k: X::Un(op, Box::new(e)) }
            }
            None => self.simple()?,
        };
        while let Some((op, x, y)) = binary(self.text()) {
            if x <= lim {
                break;
            }
            self.next()?;
            let r = self.expr(y)?;
            l = Ex { sp: (a, self.last), k: X::Bin(op, Box::new(l), Box::new(r)) };
        }
        self.depth -= 1;
        Ok(l)
    }
}

#[derive(Clone, Copy)]
pub enum N<'b> {
    E(&'b Ex),
    S(&'b St),
}

/// visit every node in source order, outer ones first; the function says whether to go on
pub fn walk<'b>(l: &'b [St], f: &mut dyn FnMut(N<'b>) -> bool) -> bool {
    for s in l {
        if !f(N::S(s)) {
            return false;
        }
        let es = |l: &'b [Ex], f: &mut dyn FnMut(N<'b>) -> bool| l.iter().all(|e| walke(e, f));
        let ok = match &s.k {
            S::If(c, a, b) => walke(c, f) && walk(a, f) && b.as_ref().map_or(true, |b| walk(b, f)),
            S::While(c, b) => walke(c, f) && walk(b, f),
            S::Repeat(b, c) => walk(b, f) && walke(c, f),
            S::Assign(a, b) => es(a, f) && es(b, f),
            S::Local(_, b) | S::Return(b) => es(b, f),
            S::Compound(a, b) | S::FuncStat(a, b) => walke(a, f) && walke(b, f),
            S::Expr(e) | S::LocalFunc(_, e) => walke(e, f),
            S::Do(b) => walk(b, f),
            S::For(_, e, b) | S::ForIn(_, e, b) => es(e, f) && walk(b, f),
            S::Break | S::Continue => true,
        };
        if !ok {
            return false;
        }
    }
    true
}

pub fn walke<'b>(e: &'b Ex, f: &mut dyn FnMut(N<'b>) -> bool) -> bool {
    if !f(N::E(e)) {
        return false;
    }
    match &e.k {
        X::Index(a, b) | X::Bin(_, a, b) => walke(a, f) && walke(b, f),
        X::Name(a) | X::Un(_, a) | X::Group(a) => walke(a, f),
        X::Call(a, l) => walke(a, f) && l.iter().all(|x| walke(x, f)),
        X::Func(g) => walk(&g.body, f),
        X::Table(l) => l.iter().all(|(k, v)| k.as_ref().map_or(true, |k| walke(k, f)) && walke(v, f)),
        X::IfElse(a, b, c) => walke(a, f) && walke(b, f) && walke(c, f),
        _ => true,
    }
}
