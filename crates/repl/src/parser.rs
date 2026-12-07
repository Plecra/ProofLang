//! We implement an extended syntax for theories to support named rules in the repl
//! This makes it drastically nicer in interactive use

use kernel::{Rule, Theory};
use std::collections::HashSet;
type RuleMeta<'a> = (&'a str, u32);
type TheoryMeta<'a> = Vec<RuleMeta<'a>>;
struct RuleContext {
    variables: Vec<String>,
    triggers_constraint: Vec<HashSet<usize>>,
    premises: Vec<(String, Vec<usize>)>,
}
fn boundary(c: char) -> bool {
    !matches!(c, 'a'..='z' | 'A'..='Z' | '_' | '#' | '0'..='9')
}
fn find_vars(vars: &[String], prem: &str) -> Vec<(usize, usize)> {
    let mut matches = vec![];
    for (var_i, var) in vars.iter().enumerate() {
        for (i, _) in prem.match_indices(var) {
            let end = i + var.len();
            if ((i == 0) || boundary(prem.as_bytes()[i - 1] as char))
                && (end == prem.len() || boundary(prem.as_bytes()[end] as char))
            {
                matches.push((i, var_i));
            }
        }
    }
    matches.sort_by_key(|&(i, _)| i);
    let mut i = 0;
    let mut result = vec![];
    for (match_i, v) in matches {
        if match_i < i {
            continue;
        }
        result.push((match_i, v));
        i = match_i + vars[v].len();
    }
    result
}
fn replace_vars(vars: &[String], prem: &str, mut mentioned: impl FnMut(usize)) -> String {
    let mut matches = vec![];
    for (var_i, var) in vars.iter().enumerate() {
        for (i, _) in prem.match_indices(var) {
            let end = i + var.len();
            if ((i == 0) || boundary(prem.as_bytes()[i - 1] as char))
                && (end == prem.len() || boundary(prem.as_bytes()[end] as char))
            {
                matches.push((i, var_i));
            }
        }
    }
    matches.sort_by_key(|&(i, n)| (i, -(n as isize)));
    let mut i = 0;
    let mut result = String::new();
    for (match_i, v) in matches {
        if match_i < i {
            continue;
        }
        result.push_str(&prem[i..match_i]);
        mentioned(v);
        result.push_str(&format!("#{}", v));
        i = match_i + vars[v].len();
    }
    result.push_str(&prem[i..]);
    result
}
pub fn parse_theory(source: &str) -> Result<(TheoryMeta<'_>, Theory), Error> {
    let mut cx = RuleContext {
        variables: Vec::new(),
        premises: Vec::new(),
        triggers_constraint: Vec::new(),
    };
    let mut lines = source
        .lines()
        .filter(|l| !(l.starts_with("//") || l.trim().is_empty()))
        .peekable();
    let mut meta = vec![];
    let mut rules = vec![];

    while let Some(line) = lines.next() {
        if let Some(var) = line.strip_prefix("var ") {
            cx.variables
                .extend(var.split_ascii_whitespace().map(|s| s.to_string()));
            cx.triggers_constraint
                .resize_with(cx.variables.len(), HashSet::new);
            continue;
        } else if let Some(clause) = line.strip_prefix("where") {
            let (params, prem) =
                clause
                    .split_once(": ")
                    .ok_or(err(source, line, Cause::MissingNameDelim))?;
            let mut iter = params.split(" ");
            let n = cx.premises.len();
            iter.next();
            for param in iter {
                let i = cx.variables.iter().position(|v| v == param).ok_or(err(
                    source,
                    line,
                    Cause::MissingVariable,
                ))?;
                cx.triggers_constraint[i].insert(n);
            }
            let mut deps = vec![];
            let premise = replace_vars(&cx.variables, prem, |i| {
                for &prem in &cx.triggers_constraint[i] {
                    deps.push(prem);
                }
            });
            cx.premises.push((premise, deps));
            continue;
        }
        let (name, follows) =
            line.split_once(": ")
                .ok_or(err(source, line, Cause::MissingNameDelim))?;
        let more_lines = core::iter::from_fn(|| {
            let prefix = "  ==> ";
            matches!(lines.peek(), Some(l) if l.starts_with(prefix))
                .then(|| &lines.next().unwrap()[prefix.len()..])
        });
        let mut captured_vars = HashSet::new();
        let mut explicit_premises: Vec<_> = core::iter::once(follows)
            .chain(more_lines)
            .flat_map(|s| s.split(" ==> "))
            .map(|s| {
                replace_vars(&cx.variables, s, |i| {
                    captured_vars.insert(i);
                })
            })
            .collect();
        let mut deps = HashSet::new();
        let mut todo = vec![];
        
        for &var in &captured_vars {
            for &premise in &cx.triggers_constraint[var] {
                if deps.insert(premise) {
                    todo.extend(cx.premises[premise].1.iter().copied());
                }
            }
        }
        while let Some(dep) = todo.pop() {
            if deps.insert(dep) {
                todo.extend(cx.premises[dep].1.iter().copied());
            }
        }

        let mut relevant_bounds = Vec::from_iter(deps);
        relevant_bounds.sort();
        let conclusion = explicit_premises.pop().expect("split yields >= 1 item");
        let mut premises = Vec::new();
        premises.extend(relevant_bounds.iter().map(|n| cx.premises[*n].0.clone()));
        premises.extend(explicit_premises);
        meta.push((name, cx.variables.len() as u32));
        rules.push(Rule(premises, conclusion));
    }
    Ok((meta, rules))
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
    MissingVariable,
    // This line is missing its name delimiter ': '
    MissingNameDelim,
    // The number of parameters plus the number of premises exceeds u32::MAX
    ParamsOverflow,
}
#[allow(non_snake_case)]
fn Rule<'a>(premises: Vec<String>, conclusion: String) -> Rule {
    Rule {
        premises,
        conclusion,
    }
}
