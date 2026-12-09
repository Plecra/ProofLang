use std::io::Write;

#[derive(Clone, Copy)]
struct Proof {
    location: u32,
}
#[derive(Clone, Copy)]
struct Str {
    location: u32,
}
struct Verifier {
    out: Box<dyn std::io::Write>,
    proof_stack: u32,
    string_stack: u32,
}
type Result<T> = std::io::Result<T>;
impl Verifier {
    fn alpha_a(&mut self) -> Result<Proof> {
        let location = self.proof_stack;
        self.proof_stack += 1;
        self.out.write_all(b"apply Alpha.a\n")?;
        Ok(Proof { location })
    }
    fn alpha_b(&mut self) -> Result<Proof> {
        let location = self.proof_stack;
        self.proof_stack += 1;
        self.out.write_all(b"apply Alpha.b\n")?;
        Ok(Proof { location })
    }
    fn ident_head(&mut self, c: Str, is_alpha: Proof) -> Result<Proof> {
        let location = self.proof_stack;
        write!(self.out, "dup {}\ndup_string {}\napply Ident.head\n",
            self.proof_stack - 1 - is_alpha.location,
            self.string_stack - 1 - c.location,
        )?;
        self.proof_stack += 1;
        Ok(Proof { location })
    }
    fn ident_cons(&mut self, prefix: Str, c: Str, prefix_is_ident: Proof, is_alpha: Proof) -> Result<Proof> {
        let location = self.proof_stack;
        write!(self.out, "dup {}\ndup {}\ndup_string {}\ndup_string {}\napply Ident.cons\n",
            self.proof_stack - 1 - prefix_is_ident.location,
            self.proof_stack + 1- 1 - is_alpha.location,
            self.string_stack - 1 - prefix.location,
            self.string_stack + 1 - 1 - c.location,
        )?;
        self.proof_stack += 1;
        Ok(Proof { location })
    }
    fn constant(&mut self, s: &str) -> Result<Str> {
        let location = self.string_stack;
        self.string_stack += 1;
        writeln!(self.out, "constant {}", s)?;
        Ok(Str { location })
    }
    fn concat(&mut self, a: Str, b: Str) -> Result<Str> {
        let location = self.string_stack;
        write!(self.out, "dup_string {}\ndup_string {}\nconcat\n",
            self.string_stack - 1 - a.location,
            self.string_stack + 1 - 1 - b.location,
        )?;
        self.string_stack += 1;
        Ok(Str { location })
    }

    fn show_thm(&mut self, proof: Proof) -> Result<()> {
        write!(self.out, "dup {}\nshow 1\ndup 1\nup\nup\n", self.proof_stack - 1 - proof.location)?;
        Ok(())
    }
    fn show_all(&mut self) -> Result<()> {
        writeln!(self.out, "show")?;
        Ok(())
    }
}
fn main() {
    let out = Box::new(std::io::BufWriter::new(std::io::stdout()));
    let mut verifier = Verifier {
        out,
        proof_stack: 0,
        string_stack: 0,
    };
    let is_alpha = verifier.alpha_a().unwrap();
    let a = verifier.constant("a").unwrap();
    let is_ident = verifier.ident_head(a, is_alpha).unwrap();
    let b = verifier.constant("b").unwrap();
    let is_alpha_b = verifier.alpha_b().unwrap();
    let ab = verifier.concat(a, b).unwrap();
    let is_ident_ab = verifier.ident_cons(a, b, is_ident, is_alpha_b).unwrap();

    verifier.show_thm(is_ident_ab).unwrap();
    verifier.show_all().unwrap();
}