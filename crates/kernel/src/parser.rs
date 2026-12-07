use super::{Rule, Theory};
fn parse_rule(line: &str) -> Rule {
    let mut premises: Vec<_> = line.split(" ==> ").map(|s| s.to_string()).collect();
    let conclusion = premises.pop().expect("split yields >= 1 item");
    Rule(premises, conclusion)
}
pub fn parse_theory(source: &str) -> Theory {
    source
        .lines()
        .filter(|l| !(l.starts_with("//") || l.trim().is_empty()))
        .map(parse_rule)
        .collect()
}
#[allow(non_snake_case)]
fn Rule(premises: Vec<String>, conclusion: String) -> Rule {
    Rule {
        premises,
        conclusion,
    }
}
