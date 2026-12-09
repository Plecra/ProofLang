use std::io::Write;

include!(concat!(env!("OUT_DIR"), "/pretty_hol_verifier.rs"));

fn main() {
    let out = Box::new(std::io::BufWriter::new(std::io::stdout()));
    let mut verifier = Verifier::new(out);
    let is_alpha = verifier.alpha_a().unwrap();
    let a = verifier.constant("a").unwrap();
    let is_ident = verifier.ident_head(a, is_alpha).unwrap();
    let b = verifier.constant("b").unwrap();
    let is_alpha_b = verifier.alpha_b().unwrap();
    let _ab = verifier.concat(a, b).unwrap();
    let is_ident_ab = verifier.ident_cons(a, b, is_ident, is_alpha_b).unwrap();

    verifier.show_thm(is_ident_ab).unwrap();
    verifier.show_all().unwrap();
}