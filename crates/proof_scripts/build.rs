fn main() {
    let out_dir = std::env::var("OUT_DIR").expect("OUT_DIR set by cargo");
    codegen::build(
        "../../theories/pretty-hol.rules-ext",
        format!("{out_dir}/pretty_hol_verifier.rs"),
    );
}
