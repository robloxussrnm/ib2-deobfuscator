//! deobfuscator for IronBrew 2
pub mod cli;
pub mod expr;
pub mod flow;
pub mod fold;
pub mod func;
pub mod ib2;
pub mod ir;
pub mod job;
pub mod post;
pub mod print;
pub mod syntax;
pub mod tools;
pub mod trace;

pub const STACK: usize = 512 << 20;
