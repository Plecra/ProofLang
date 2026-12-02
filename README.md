## ProofLang

ProofLang is a specialized language for implementing proof kernels. It is intended to be the most mechanically simple transformation that allows us to effectively describe inference rules and valid conclusions.

A theory in proof lang is defined exactly as a set of rules.

```rs
#[derive(Debug, Clone)]
pub struct Rule<'a> {
    pub premises: Vec<&'a str>,
    pub conclusion: &'a str,
}
pub type Theory<'a> = Vec<Rule<'a>>;
```

A rule has N parameters, M premises, and a conclusion. Here's an example,
from [`theories/stlc.rules-ext`], stating the congruence of parenthesized expressions
under reduction.

It has two parameters `#0` and `#1`, and a premise. If #0 reduces to #1, then
`( #0 )` reduces to `( #1 )`
```rs
#0 ~> #1 ==> ( #0 ) ~> ( #1 )
```

The parameters each correspond to a single string, and each rule defines
a family of rule instances, produced by simultaneously substituting each of
the parameters for a fixed string. That is, we replace each `#n` in the source with the exact content
of the nth parameter (*not* recursively replacing `#n`s within the parameter content)

More premises are stated by connecting more judgements with `==>` arrows. A rule instance can only
be applied when all of its premises hold, ultimately producing the new theorem.

### Project Structure

The proof kernel is implemented in `crates/kernel`: This is the implementation of ProofLang itself,
and the only trusted component in creating assertions that theorems are valid within theories.

> I'll note here that the kernel is built to only work within a fixed theory. It is possible
> to build a similar tool that allows theories to be extended and coexist, but we can do without
> by building theories that can be internally extended, so I've leant towards the minimal design.

`crates/repl` implements the actual interface that is used to load ProofLang programs, and an
interface for proving theorems. It behaves as a line-by-line repr, allowing the user to inspect
the proof state and apply rules by name. The above example of reduction under parenthesis is in
fact written `ParenCong: #0 ~> #1 ==> ( #0 ) ~> ( #1 )` and can be referred to as `ParenCong` in the
repl. My intention is to expand this preprocessor a fair bit more :)

```sh
# loads the proof into the kernel, and prints any requested theorems
cat proof-session | prooflang my-theory.rules-ext
``` 

I have a collection (at time of writing, of one) of theories in `theories`: These are ProofLang
programs, defining a new theory which can be loaded by the interpreter, and `proofs` contains proof
demonstrations for each theory