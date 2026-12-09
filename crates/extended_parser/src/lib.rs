//! We implement an extended syntax for theories to support named rules in the repl
//! This makes it drastically nicer in interactive use

use kernel::{Rule, Theory};
use std::collections::HashSet;
/// `(name, arity, param_names)`: `param_names` lists the variable names bound by
/// `#0..#arity` in the rule's premises/conclusion, in `#N` order, for use by
/// callers (e.g. codegen) that want readable parameter names.
pub type RuleMeta<'a> = (&'a str, u32, Vec<String>);
pub type TheoryMeta<'a> = Vec<RuleMeta<'a>>;
struct RuleContext {
    variables: Vec<String>,
    triggers_constraint: Vec<HashSet<usize>>,
    premises: Vec<(String, Vec<usize>)>,
}
fn boundary(c: char) -> bool {
    !matches!(c, 'a'..='z' | 'A'..='Z' | '_' | '0'..='9')
}
fn find_vars(vars: &[String], prem: &str) -> Vec<(usize, usize)> {
    let mut matches = vec![];
    for (var_i, var) in vars.iter().enumerate() {
        for (i, _) in prem.match_indices(var) {
            let end = i + var.len();
            if ((i == 0) || boundary(prem.as_bytes()[i - 1] as char)|| boundary(prem.as_bytes()[i] as char))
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
fn relabel(vars: &[String], text: &str, used: &[usize]) -> String {
    let mut result = String::new();
    let mut i = 0;
    for (match_i, v) in find_vars(vars, text) {
        result.push_str(&text[i..match_i]);
        let local = used.binary_search(&v).expect("variable was collected as used");
        result.push_str(&format!("#{}", local));
        i = match_i + vars[v].len();
    }
    result.push_str(&text[i..]);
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
        // FIXME: This is altogether a very bad implementation of premise
        //        selection and should be reimplemented with bitsets (and aho-corasick)
        //        and more sensible representations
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
            for (_, i) in find_vars(&cx.variables, prem) {
                deps.extend(cx.triggers_constraint[i].iter().copied());
            }
            cx.premises.push((prem.to_string(), deps));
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
        let mut explicit_premises: Vec<&str> = core::iter::once(follows)
            .chain(more_lines)
            .flat_map(|s| s.split(" ==> "))
            .collect();
        for s in &explicit_premises {
            captured_vars.extend(find_vars(&cx.variables, s).into_iter().map(|(_, v)| v));
        }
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
        let mut used = captured_vars;
        for &n in &relevant_bounds {
            used.extend(find_vars(&cx.variables, &cx.premises[n].0).into_iter().map(|(_, v)| v));
        }
        let mut used = Vec::from_iter(used);
        used.sort();
        let mut premises = Vec::new();
        premises.extend(
            relevant_bounds
                .iter()
                .map(|&n| relabel(&cx.variables, &cx.premises[n].0, &used)),
        );
        premises.extend(explicit_premises.iter().map(|s| relabel(&cx.variables, s, &used)));
        let conclusion = relabel(&cx.variables, conclusion, &used);
        let param_names = used.iter().map(|&v| cx.variables[v].clone()).collect();
        meta.push((name, used.len() as u32, param_names));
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
