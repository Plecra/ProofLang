//! Generates a `Verifier` implementation from a `.rules-ext` theory file.
//!
//! The generated code emits the same tactic script format consumed by
//! `proof_scripts`/`repl` (e.g. `apply`, `dup`, `dup_string`, `constant`,
//! `concat`, `show`), but lets callers build proofs with plain Rust function
//! calls instead of hand-writing the script, in the style of
//! `crates/proof_scripts/src/bin/basic_logic_hol.rs`.
//!
//! Intended usage is from another crate's `build.rs`:
//!
//! ```no_run
//! fn main() {
//!     let out_dir = std::env::var("OUT_DIR").unwrap();
//!     codegen::build("../../theories/pretty-hol.rules-ext", format!("{out_dir}/verifier.rs"));
//! }
//! ```
//!
//! and then, in the crate using the generated bindings:
//!
//! ```ignore
//! include!(concat!(env!("OUT_DIR"), "/verifier.rs"));
//! ```

use std::fmt::Write as _;
use std::path::Path;

/// Boilerplate shared by every generated `Verifier`: the opaque stack-slot
/// handles, and the primitive ops (`constant`/`concat`/`dup`/`show`) that
/// aren't declared as rules in the theory file.
const HEADER: &str = r#"#[derive(Clone, Copy, Debug)]
pub struct Proof {
    location: u32,
}
#[derive(Clone, Copy, Debug)]
pub struct Str {
    location: u32,
}
pub struct Verifier {
    pub out: Box<dyn std::io::Write>,
    proof_stack: u32,
    string_stack: u32,
}
pub type Result<T> = std::io::Result<T>;
impl Verifier {
    pub fn new(out: Box<dyn std::io::Write>) -> Self {
        Self {
            out,
            proof_stack: 0,
            string_stack: 0,
        }
    }
    pub fn constant(&mut self, s: &str) -> Result<Str> {
        let location = self.string_stack;
        self.string_stack += 1;
        writeln!(self.out, "constant {}", s)?;
        Ok(Str { location })
    }
    pub fn concat(&mut self, a: Str, b: Str) -> Result<Str> {
        let location = self.string_stack;
        write!(self.out, "dup_string {}\ndup_string {}\nconcat\n",
            self.string_stack - 1 - a.location,
            self.string_stack + 1 - 1 - b.location,
        )?;
        self.string_stack += 1;
        Ok(Str { location })
    }
    pub fn show_thm(&mut self, proof: Proof) -> Result<()> {
        write!(self.out, "dup {}\nshow 1\ndup 1\nup\nup\n", self.proof_stack - 1 - proof.location)?;
        Ok(())
    }
    pub fn show_all(&mut self) -> Result<()> {
        writeln!(self.out, "show")?;
        Ok(())
    }
    pub fn dup_string(&mut self, s: Str) -> Result<()> {
        writeln!(self.out, "dup_string {}", self.string_stack - 1 - s.location)?;
        Ok(())
    }
    pub fn ascii_range(&mut self, start: u8, end: u8, c: u8) -> Result<Proof> {
        let location = self.proof_stack;
        writeln!(self.out, "ascii_range {} {} {}", start as char, end as char, c as char)?;
        self.proof_stack += 1;
        Ok(Proof { location })
    }
    /// Proves `|- bytes.neq "a" "b"` for two string literals known (by the caller)
    /// to be unequal. Consumes no `Str` stack slots: `a`/`b` are passed directly
    /// as the literal bytes to compare, not as previously-built `Str` values.
    pub fn neq_string(&mut self, a: &str, b: &str) -> Result<Proof> {
        let location = self.proof_stack;
        writeln!(self.out, "constant {a}\nconstant {b}\nneq_string")?;
        self.proof_stack += 1;
        Ok(Proof { location })
    }
"#;
const FOOTER: &str = "}\n";

/// Converts an arbitrary rule/variable name into a valid, lowercase Rust
/// identifier fragment (e.g. `Ident.cons` -> `ident_cons`, `#C` -> `c`).
fn sanitize_ident(raw: &str) -> String {
    let trimmed = raw.trim_start_matches(|c: char| !c.is_ascii_alphanumeric());
    let trimmed = if trimmed.is_empty() { raw } else { trimmed };
    let mut out = String::new();
    for c in trimmed.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        out.insert(0, '_');
    }
    out
}

/// Picks a unique Rust identifier for each entry, falling back to
/// `{fallback_prefix}{index}` whenever sanitizing yields an empty/duplicate
/// name.
fn unique_names(raw: &[String], fallback_prefix: &str) -> Vec<String> {
    let mut seen = std::collections::HashSet::new();
    raw.iter()
        .enumerate()
        .map(|(i, name)| {
            let mut candidate = sanitize_ident(name);
            if candidate.is_empty() || candidate.chars().all(|c| c == '_') {
                candidate = format!("{fallback_prefix}{i}");
            }
            while !seen.insert(candidate.clone()) {
                candidate = format!("{candidate}_{i}");
            }
            candidate
        })
        .collect()
}

/// Best-effort name for a premise argument, derived from the premise's
/// leading token (e.g. `"Alpha #0"` -> `is_alpha`), falling back to a plain
/// `premise{i}` when nothing sensible can be extracted.
fn premise_names(premises: &[String]) -> Vec<String> {
    let mut seen = std::collections::HashSet::new();
    premises
        .iter()
        .enumerate()
        .map(|(i, premise)| {
            let head = premise.split_whitespace().next().unwrap_or("");
            let sanitized = sanitize_ident(head);
            let meaningful = sanitized.chars().any(|c| c.is_ascii_alphabetic());
            let mut candidate = if meaningful {
                format!("is_{}", sanitized.trim_start_matches('_'))
            } else {
                format!("premise{i}")
            };
            while !seen.insert(candidate.clone()) {
                candidate = format!("{candidate}_{i}");
            }
            candidate
        })
        .collect()
}

fn emit_rule(out: &mut String, name: &str, param_names: &[String], rule: &kernel::Rule) {
    let fn_name = sanitize_ident(name);
    let params = unique_names(param_names, "s");
    let premises = premise_names(&rule.premises);

    write!(out, "    pub fn {fn_name}(&mut self").unwrap();
    for p in &params {
        write!(out, ", {p}: Str").unwrap();
    }
    for p in &premises {
        write!(out, ", {p}: Proof").unwrap();
    }
    writeln!(out, ") -> Result<Proof> {{").unwrap();
    writeln!(out, "        let location = self.proof_stack;").unwrap();

    if premises.is_empty() && params.is_empty() {
        writeln!(out, "        self.out.write_all(b\"apply {name}\\n\")?;").unwrap();
    } else {
        let mut fmt = String::new();
        for _ in &premises {
            fmt.push_str("dup {}\n");
        }
        for _ in &params {
            fmt.push_str("dup_string {}\n");
        }
        write!(fmt, "apply {name}\n").unwrap();
        writeln!(out, "        write!(self.out, \"{fmt}\",").unwrap();
        for (i, premise) in premises.iter().enumerate() {
            if i == 0 {
                writeln!(out, "            self.proof_stack - 1 - {premise}.location,").unwrap();
            } else {
                writeln!(
                    out,
                    "            self.proof_stack + {i} - 1 - {premise}.location,"
                )
                .unwrap();
            }
        }
        for (i, param) in params.iter().enumerate() {
            if i == 0 {
                writeln!(out, "            self.string_stack - 1 - {param}.location,").unwrap();
            } else {
                writeln!(
                    out,
                    "            self.string_stack + {i} - 1 - {param}.location,"
                )
                .unwrap();
            }
        }
        writeln!(out, "        )?;").unwrap();
    }
    writeln!(out, "        self.proof_stack += 1;").unwrap();
    writeln!(out, "        Ok(Proof {{ location }})").unwrap();
    writeln!(out, "    }}").unwrap();
}

/// Parses `source` as a `.rules-ext` theory and renders a `Verifier`
/// implementation with one method per named rule.
pub fn generate_theory(source: &str) -> std::result::Result<String, extended_parser::Error> {
    let (meta, theory) = extended_parser::parse_theory(source)?;
    let mut out = String::new();
    out.push_str(HEADER);
    for ((name, _arity, param_names), rule) in meta.iter().zip(theory.iter()) {
        emit_rule(&mut out, name, param_names, rule);
    }
    out.push_str(FOOTER);
    Ok(out)
}

/// Build-script entry point: reads the `.rules-ext` theory at `theory_path`,
/// generates the `Verifier` implementation, and writes it to `out_path`
/// (typically somewhere under `OUT_DIR`, to be pulled in with `include!`).
///
/// Panics (with a descriptive message) on I/O or parse failure, which is
/// the usual behavior wanted from a build script.
pub fn build(theory_path: impl AsRef<Path>, out_path: impl AsRef<Path>) {
    let theory_path = theory_path.as_ref();
    let out_path = out_path.as_ref();
    println!("cargo:rerun-if-changed={}", theory_path.display());
    let source = std::fs::read_to_string(theory_path).unwrap_or_else(|e| {
        panic!("codegen: failed to read theory file {}: {e}", theory_path.display())
    });
    let code = generate_theory(&source).unwrap_or_else(|e| {
        panic!(
            "codegen: failed to parse theory file {}: {e:?}",
            theory_path.display()
        )
    });
    std::fs::write(out_path, code).unwrap_or_else(|e| {
        panic!(
            "codegen: failed to write generated verifier to {}: {e}",
            out_path.display()
        )
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generates_expected_methods_for_pretty_hol() {
        let source = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../theories/pretty-hol.rules-ext"),
        )
        .expect("theory file should exist");
        let code = generate_theory(&source).expect("theory should parse");

        assert!(code.contains("pub fn alpha_a(&mut self) -> Result<Proof> {"));
        assert!(code.contains("self.out.write_all(b\"apply Alpha.a\\n\")?;"));
        assert!(code.contains("pub fn ident_head("));
        assert!(code.contains("apply Ident.head"));
        assert!(code.contains("pub fn ident_cons("));
        assert!(code.contains("apply Ident.cons"));
    }

    #[test]
    fn zero_arity_rule_matches_hand_written_style() {
        let (meta, theory) = extended_parser::parse_theory("Alpha.a: Alpha a\n").unwrap();
        let mut out = String::new();
        for ((name, _, params), rule) in meta.iter().zip(theory.iter()) {
            emit_rule(&mut out, name, params, rule);
        }
        assert_eq!(
            out,
            "    pub fn alpha_a(&mut self) -> Result<Proof> {\n\
             \x20       let location = self.proof_stack;\n\
             \x20       self.out.write_all(b\"apply Alpha.a\\n\")?;\n\
             \x20       self.proof_stack += 1;\n\
             \x20       Ok(Proof { location })\n\
             \x20   }\n"
        );
    }
}

