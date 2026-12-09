/// Tracks the heights of the theorem and string stacks, so that earlier entries
/// can be duplicated by absolute position and the script never repeats long strings.
struct Proof {
    thms: usize,
    strings: usize,
}
impl Proof {
    fn dup(&mut self, pos: usize) {
        println!("dup {}", self.thms - 1 - pos);
        self.thms += 1;
    }
    fn dup_string(&mut self, pos: usize) {
        println!("dup_string {}", self.strings - 1 - pos);
        self.strings += 1;
    }
    fn constant(&mut self, s: &str) {
        println!("constant {s}");
        self.strings += 1;
    }
    fn concat(&mut self) {
        println!("concat");
        self.strings -= 1;
    }
    /// Pushes `[head tail]` built from existing strings, returning its position
    fn cons_string(&mut self, head: usize, tail: usize) -> usize {
        self.constant("[");
        self.dup_string(head);
        self.concat();
        self.constant(" ");
        self.concat();
        self.dup_string(tail);
        self.concat();
        self.constant("]");
        self.concat();
        self.strings - 1
    }
    /// Applies `rule`, whose params are the strings at `params` and which consumes `premises` theorems.
    /// Returns the position of the new theorem.
    fn apply(&mut self, rule: &str, params: &[usize], premises: usize) -> usize {
        for &p in params {
            self.dup_string(p);
        }
        println!("apply {rule}");
        self.strings -= params.len();
        self.thms = self.thms - premises + 1;
        self.thms - 1
    }
}

fn main() {
    const FIRST: u8 = 32;
    const LAST: u8 = 126;
    let n = (LAST - FIRST + 1) as usize;
    let mut p = Proof {
        thms: 0,
        strings: 0,
    };

    // Each string is built once and kept on the string stack. sfx[k] is the list of characters from k onwards
    p.constant("[]");
    let mut chr_s = vec![0; n];
    let mut sfx_s = vec![0; n + 1];
    sfx_s[n] = 0;
    for k in (0..n).rev() {
        p.constant(&char::from(FIRST + k as u8).to_string());
        chr_s[k] = p.strings - 1;
        sfx_s[k] = p.cons_string(chr_s[k], sfx_s[k + 1]);
    }

    // List sfx[k]
    let mut list = vec![0; n + 1];
    list[n] = p.apply("ListNil", &[], 0);
    for k in (0..n).rev() {
        p.dup(list[k + 1]);
        list[k] = p.apply("ListCons", &[chr_s[k], sfx_s[k + 1]], 1);
    }

    // Sfx sfx[k]
    let mut sfx = vec![0; n + 1];
    p.apply("AsciiDef", &[], 0);
    sfx[0] = p.apply("SfxHere", &[sfx_s[0]], 1);
    for k in 0..n {
        p.dup(sfx[k]);
        p.dup(list[k + 1]);
        sfx[k + 1] = p.apply("SfxNext", &[chr_s[k], sfx_s[k + 1]], 2);
    }

    // Char chr[k] and CharList sfx[k]
    let mut chr = vec![0; n];
    let mut char_list = vec![0; n + 1];
    char_list[n] = p.apply("CharListNil", &[], 0);
    for k in (0..n).rev() {
        p.dup(sfx[k]);
        p.dup(list[k + 1]);
        chr[k] = p.apply("CharDef", &[chr_s[k], sfx_s[k + 1]], 2);
        p.dup(chr[k]);
        p.dup(char_list[k + 1]);
        char_list[k] = p.apply("CharListCons", &[chr_s[k], sfx_s[k + 1]], 2);
    }

    // Char.Lt a b, then Char.NEq a b
    let (a, b) = ((b'a' - FIRST) as usize, (b'b' - FIRST) as usize);
    p.dup(chr[b]);
    p.dup(char_list[b + 1]);
    let b_in_tail = p.apply("InHere", &[chr_s[b], sfx_s[b + 1]], 2);
    p.dup(sfx[a]);
    p.dup(list[a + 1]);
    p.dup(b_in_tail);
    let lt = p.apply("CharLtOfSequenced", &[chr_s[a], sfx_s[a + 1], chr_s[b]], 3);
    p.dup(lt);
    p.apply("CharNeqOfLt", &[chr_s[a], chr_s[b]], 1);

    println!("show 1");
}
