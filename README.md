## ProofLang

*This repo has some llm-generated code in it, in places like the `codegen` crate*

ProofLang is a specialized language for implementing proof kernels. It is intended to be the most mechanically simple transformation that allows us to effectively describe inference rules and valid conclusions.

ProofLang can be viewed as an optimization of Metamath's logic to be checkable
with the most primitive algorithm I can manage, removing many of its constructs, subsitution,
and derived rules. We lose metatheoretic disjoint variable conditions, so translation of metamath
proofs will need to develop those premises internally.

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
from [`theories/stlc.rules-ext`], stating the reduction rule for parenthesized expressions.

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

You can read each theory as a single inductive definition, with constructors for each rule
and a `String`-typed index, where each constructor has `String`-typed parameters
that it can concatenate with literals in its definition, and recursive occurences at
other `String`s.

### Extended syntax

Our surface language for declaring theories adds a few features onto the
kernel via elaboration.

1. each rule is now declared with a name, which can be used in interactive proofs
2. `var` declarations introduce a parameter to all subsequent rules which can be referred to by name, and is matched with word boundaries
3. `where` declarations introduce a premise to all subsequent rules that use its variable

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

---

## Plans

In a loose order, the goals I have in mind here are

1. Develop a few more theories
    - the not-eq theory
    - the string theory, supporting effective escapes
    - the list theory (for indexing, mainly)
    - the regex theory
    - the constant theory (effectively a subset of the regex theory without alternatives)
    - the cfg theory
    - finish the stlc theory
2. Build an optimized kernel implementation
    - Define strings as interned concatenation trees, and check equality with union find. 
      (Equality will have to be a little savvy about traversing the tree, keeping nodes in lockstep
       to discover new equalities on substrings that need to go in the union find)
      Check that this is effective/make any necessary tweaks to the proof format
    - make the string, list, not-eq, constant and regex theories primitive
3. Expand the preprocessor
    - Add variable definitions, expanding to a string with a particular fixed predicate on them
    - sugar for ebnf definitions translating into standard rules
    - At a stretch, also implement the "contextual variables": Picking the right parse rules in cases like
      `cx |- e1 : a -> b ==> cx |- e2 : a ==> cx |- e1 e2 : b`: We need `e2` to be an (Atom | Lam)
    - add a file concatenation directive
    - add simple namespaces + includes so that collisions aren't such a hassle
4. Self host
    - define the judgement that a string is valid within a ProofLang theory
      (My understanding of why this is sound is that the strings make the transformation finite: To grow
       the assertion you're making you need to write a longer string redefining the theory, so we're
       not actually quantifying over a universe in a Russel way)
    - define the judgement that an extended rules definition elaborates to
      a ProofLang definition
    - and therefore use it to define extended proof validity,
      which should now be sufficient to allow any core kernel to validate extended proofs,
      by chainloading through this
5. Verify the theories/provide a general translation into a proof assistant
