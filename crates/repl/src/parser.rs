//! We implement an extended syntax for theories to support named rules in the repl
//! This makes it drastically nicer in interactive use

use kernel::{Rule, Theory};
type TheoryMeta<'a> =  Vec<(&'a str, u32)>;
fn parse_rule<'a>(source: &str, line: &'a str) -> Result<((&'a str, u32), Rule<'a>), Error> {
    let (params, follows) =
        line.split_once(": ")
            .ok_or(err(source, line, Cause::MissingParamDelim))?;
    let mut params = params.split(" ");
    let name = params.next().ok_or(err(source, line, Cause::MissingNameDelim))?;
    let params = params.count() as u32;
    let mut premises: Vec<&str> = follows.split(" ==> ").collect();
    let conclusion = premises.pop().expect("split yields >= 1 item");
    if !premises.len().try_into().is_ok_and(|l: u32| params <= (u32::MAX - l)) {
        return Err(err(source, line, Cause::ParamsOverflow));
    }
    Ok(((name, params), Rule(premises, conclusion)))
}
pub fn parse_theory(source: &str) -> Result<(TheoryMeta<'_>, Theory<'_>), Error> {
    source
        .lines()
        .filter(|l| !(l.starts_with("//") || l.trim().is_empty()))
        .map(|line| parse_rule(source, line))
        .collect()
}
fn err(src: &str, pos: &str, cause: Cause) -> Error {
    Error {
        pos: pos.as_ptr() as usize - src.as_ptr() as usize,
        cause,
    }
}

#[derive(Clone, Debug)]
pub struct Error {
    #[allow(unused)]
    pub pos: usize,
    #[allow(unused)]
    pub cause: Cause,
}
#[derive(Clone, Debug)]
pub enum Cause {
    // This line is missing its name delimiter ': '
    MissingNameDelim,
    // This line is missing its parameter delimiter '|'
    MissingParamDelim,
    // The number of parameters plus the number of premises exceeds u32::MAX
    ParamsOverflow,
}
#[allow(non_snake_case)]
fn Rule<'a>(premises: Vec<&'a str>, conclusion: &'a str) -> Rule<'a> {
    Rule {
        premises,
        conclusion,
    }
}