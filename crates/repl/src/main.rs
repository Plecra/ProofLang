use std::collections::HashMap;
use extended_parser as parser;
#[derive(Debug, Clone)]
pub enum Step {
    Apply(u32),
    Dup(u32),
    Up,

    Concat,
    Constant(String),
    DupString(u32),
    KeepString(u32),

    AsciiRange(u8, u8, u8),
    NeqString,

    Show(Option<u32>),
}
pub fn parse_step(
    names: &HashMap<&str, u32>,
    source: &str,
) -> Result<Step, Option<std::num::ParseIntError>> {
    if let Some(n) = source.strip_prefix("apply ") {
        Ok(Step::Apply(*names.get(n).ok_or(None)?))
    } else if let Some(n) = source.strip_prefix("dup ") {
        Ok(Step::Dup(n.parse()?))
    } else if source == "up" {
        Ok(Step::Up)
    } else if source == "concat" {
        Ok(Step::Concat)
    } else if let Some(s) = source.strip_prefix("constant ") {
        Ok(Step::Constant(s.to_string()))
    } else if let Some(n) = source.strip_prefix("dup_string ") {
        Ok(Step::DupString(n.parse()?))
    } else if let Some(n) = source.strip_prefix("keep_string ") {
        Ok(Step::KeepString(n.parse()?))
    } else if source == "neq_string" {
        Ok(Step::NeqString)
    } else if let Some(n) = source.strip_prefix("ascii_range ") {
        let mut parts = n.split_whitespace()
            .map(|a| a.as_bytes().first().copied());
        let start = parts.next().flatten().ok_or(None)?;
        let end = parts.next().flatten().ok_or(None)?;
        let c = parts.next().flatten().ok_or(None)?;
        Ok(Step::AsciiRange(start, end, c))
    } else if let Some(n) = source.strip_prefix("show") {
        let n = n.trim_start();
        Ok(Step::Show((!n.is_empty()).then(|| n.parse()).transpose()?))
    } else {
        Err(None)
    }
}
fn main() {
    let mut args = std::env::args_os();
    let theory_file = args.nth(1).expect("missing theory file argument");
    let theory = std::fs::read_to_string(&theory_file).expect("failed to read theory file");
    let (meta, theory) = parser::parse_theory(&theory).expect("failed to parse theory");
    let names = meta
        .iter()
        .enumerate()
        .map(|(i, (name, _, _))| (*name, i as u32))
        .collect::<HashMap<_, _>>();

    let mut interpreter = kernel::Interpreter::new(&theory);
    let mut strings = vec![];
    for line in std::io::stdin().lines() {
        let line = line.expect("failed to read line");
        match parse_step(&names, &line) {
            Ok(Step::Apply(n)) => {
                let top = strings.len() - meta[n as usize].1 as usize;
                interpreter.apply(n, &strings[top..]).unwrap();
                strings.truncate(top);
            }
            Ok(Step::Dup(n)) => interpreter.dup(n).unwrap(),
            Ok(Step::Up) => interpreter.up().unwrap(),
            Ok(Step::Concat) => {
                let (a, b) = strings.pop().zip(strings.pop()).unwrap();
                strings.push(b + &a);
            }
            Ok(Step::Constant(s)) => {
                strings.push(s);
            }
            Ok(Step::DupString(n)) => {
                strings.push(strings[strings.len() - 1 - n as usize].clone());
            }
            Ok(Step::KeepString(n)) => {
                strings.remove(strings.len() - 1 - n as usize);
            }
            Ok(Step::NeqString) => {
                let (a, b) = strings.pop().zip(strings.pop()).unwrap();
                interpreter.neq_escaped(&a, &b).unwrap();
            }
            Ok(Step::AsciiRange(start, end, c)) => {
                interpreter.ascii_range(start, end, c).unwrap();
            }
            Ok(Step::Show(n_)) => {
                let thms = interpreter.theorems();
                let n = n_.unwrap_or(thms.len() as u32);
                for (i, thm) in thms[thms.len() - n as usize..].iter().enumerate() {
                    println!("{}: {}", n as usize - i - 1, thm);
                }
                if n_.is_none() {
                    println!();
                    for (i, s) in strings.iter().enumerate() {
                        println!("{}: {s:?}", strings.len() - i - 1);
                    }
                }
                println!("---");
            }
            Err(e) => eprintln!("Failed to parse step: {:?}", e),
        }
    }
}
