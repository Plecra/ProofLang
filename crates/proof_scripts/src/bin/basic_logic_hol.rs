use std::collections::BTreeMap;

include!(concat!(env!("OUT_DIR"), "/pretty_hol_verifier.rs"));

struct IdentStore {
    alpha: Vec<Proof>,
    prefixes: BTreeMap<String, (Str, Proof)>,
}
impl IdentStore {
    fn new(v: &mut Verifier) -> Result<Self> {
        let mut alpha = Vec::new();
        let mut prefixes = BTreeMap::new();

        let a = v.alpha_a()?;
        let a_c = "a";
        let ah = v.constant(a_c)?;
        alpha.push(a);
        prefixes.insert(a_c.to_string(), (ah, v.ident_head(ah, a)?));

        let a = v.alpha_b()?;
        let a_c = "b";
        let ah = v.constant(a_c)?;
        alpha.push(a);
        prefixes.insert(a_c.to_string(), (ah, v.ident_head(ah, a)?));

        let a = v.alpha_c()?;
        let a_c = "c";
        let ah = v.constant(a_c)?;
        alpha.push(a);
        prefixes.insert(a_c.to_string(), (ah, v.ident_head(ah, a)?));
        Ok(Self {
            alpha,
            prefixes,
        })
    }
    fn add(&mut self, ident: &str, v: &mut Verifier) -> Proof {
        use std::ops::Bound;
        let (s, _) = self.prefixes.range::<str, _>((Bound::<&str>::Unbounded, Bound::Included(ident))).next_back().unwrap();
        let match_to = ident.as_bytes().iter().zip(s.as_bytes()).position(|(a, b)| a != b).unwrap_or(s.len());
        // let 
        let (known_prefix, ext) = ident.split_at(match_to);
        let &(mut match_str, mut is_ident) = self.prefixes.get(known_prefix).unwrap();
        for (j, c) in ext.as_bytes().iter().enumerate() {
            let i = j + match_to;
            match c {
                b'a'..=b'c' => {
                    // make the string in the kernel, and show that it's an identifier
                    let c_str = std::str::from_utf8(std::slice::from_ref(c)).unwrap();
                    let constant = v.constant(c_str).unwrap();
                    let is_alpha = self.alpha[(*c - b'a') as usize];
                    is_ident = v.ident_cons(match_str, constant, is_ident, is_alpha).unwrap();
                    match_str = v.concat(match_str, constant).unwrap();
                    self.prefixes.insert(ident[..=i].to_string(), (match_str, is_ident));
                }
                _ => panic!(),
            }
        }
        is_ident
    }
}
fn main() {
    let out = Box::new(std::io::BufWriter::new(std::io::stdout()));
    let mut verifier = Verifier::new(out);
    let mut ident_store = IdentStore::new(&mut verifier).unwrap();

    let thing = ident_store.add("aaa", &mut verifier);
    let thing2 = ident_store.add("aab", &mut verifier);

    verifier.show_thm(thing2).unwrap();
}
