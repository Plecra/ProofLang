pub mod parser;
#[derive(Debug, Clone)]
pub struct Rule<'a> {
    pub premises: Vec<&'a str>,
    pub conclusion: &'a str,
}
pub type Theory<'a> = Vec<Rule<'a>>;
#[derive(Debug, Clone)]
pub struct Interpreter<'a> {
    theory: &'a [Rule<'a>],
    stack: Vec<String>,
}
#[derive(Debug, Clone)]
pub enum Error {
    MissingRule(u32),
    StackUnderflow,
    HeadIsNotTheorem,
    HeadIsNotString,
    BadPremise {
        proven: String,
        rule_requires: String,
    },
}
impl<'a> Interpreter<'a> {
    pub fn new(theory: &'a [Rule<'a>]) -> Self {
        Self {
            theory,
            stack: vec![],
        }
    }
    pub fn theorems(&self) -> &[String] {
        &self.stack
    }
    pub fn apply(&mut self, n: u32, params: &[String]) -> Result<(), Error> {
        let rule = self.theory.get(n as usize).ok_or(Error::MissingRule(n))?;
        for &premise in rule.premises.iter().rev() {
            let Some(thm) = self.stack.pop() else {
                return Err(Error::HeadIsNotTheorem);
            };
            let req = inst(premise, params);
            if req != thm {
                return Err(Error::BadPremise {
                    proven: thm,
                    rule_requires: req,
                });
            }
        }
        self.stack.push(inst(rule.conclusion, params));
        Ok(())
    }
    pub fn dup(&mut self, n: u32) -> Result<(), Error> {
        let idx = self
            .stack
            .len()
            .checked_sub(1 + n as usize)
            .ok_or(Error::StackUnderflow)?;
        let value = self.stack[idx].clone();
        self.stack.push(value);
        Ok(())
    }
    pub fn up(&mut self) -> Result<(), Error> {
        let (Some(value), Some(_)) = (self.stack.pop(), self.stack.pop()) else {
            return Err(Error::StackUnderflow);
        };
        self.stack.push(value);
        Ok(())
    }
}

fn inst(judgement: &str, stack: &[String]) -> String {
    let mut result = String::new();
    let (mut i, mut written) = (0, 0);
    while i < judgement.len() {
        if let [b'#', n, ..] = judgement.as_bytes()[i..]
            && n.is_ascii_digit()
        {
            let Some(s) = stack.get((n - b'0') as usize) else {
                panic!("invalid param reference");
            };
            result.push_str(&judgement[written..i]);
            result.push_str(s);
            i += 2;
            written = i;
            continue;
        }
        i += 1;
    }
    result + &judgement[written..]
}
