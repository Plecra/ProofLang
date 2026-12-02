use super::{Rule, Theory};
fn parse_rule<'a>(line: &'a str) -> Rule<'a> {
    let mut premises: Vec<&str> = line.split(" ==> ").collect();
    let conclusion = premises.pop().expect("split yields >= 1 item");
    Rule(premises, conclusion)
}
pub fn parse_theory(source: &str) -> Theory<'_> {
    source
        .lines()
        .filter(|l| !(l.starts_with("//") || l.trim().is_empty()))
        .map(parse_rule)
        .collect()
}
#[allow(non_snake_case)]
fn Rule<'a>(premises: Vec<&'a str>, conclusion: &'a str) -> Rule<'a> {
    Rule {
        premises,
        conclusion,
    }
}