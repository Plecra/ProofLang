use std::collections::BTreeMap;
use std::collections::HashMap;

include!(concat!(env!("OUT_DIR"), "/pretty_hol_verifier.rs"));

struct IdentStore {
    prefixes: BTreeMap<String, (Str, Proof)>,
}
impl IdentStore {
    fn new(v: &mut Verifier) -> Result<Self> {
        let mut alpha = Vec::new();
        let mut prefixes = BTreeMap::new();
        for c in b'a'..=b'z' {
            let c_str = std::str::from_utf8(std::slice::from_ref(&c)).unwrap();
            let constant = v.constant(c_str).unwrap();
            // println!("making {c}");
            let lower = v.ascii_range(b'a', b'z', c).unwrap();
            let is_alpha = v.alpha_lower(constant, lower).unwrap();
            alpha.push(is_alpha);
            prefixes.insert(c_str.to_string(), (constant, v.ident_head(constant, is_alpha).unwrap()));
        }
        Ok(Self {
            prefixes,
        })
    }
    /// Returns the kernel string for `ident` along with a proof of `Ident ident`
    fn add(&mut self, ident: &str, v: &mut Verifier) -> (Str, Proof) {
        use std::ops::Bound;
        let (s, _) = self.prefixes.range::<str, _>((Bound::<&str>::Unbounded, Bound::Included(ident))).next_back().unwrap();
        let match_to = ident.as_bytes().iter().zip(s.as_bytes()).position(|(a, b)| a != b).unwrap_or(s.len());
        let (known_prefix, ext) = ident.split_at(match_to);
        let &(mut match_str, mut is_ident) = self.prefixes.get(known_prefix).unwrap();
        for (j, c) in ext.as_bytes().iter().enumerate() {
            let i = j + match_to;
            match c {
                b'a'..=b'z' => {
                    // make the string in the kernel, and show that it's an identifier
                    let c_str = std::str::from_utf8(std::slice::from_ref(c)).unwrap();
                    let constant = v.constant(c_str).unwrap();
                    // let is_alpha = self.alpha[(*c - b'a') as usize];
                    // println!("making {c}");
                    let lower = v.ascii_range(b'a', b'z', *c).unwrap();
                    let is_alpha = v.alpha_lower(constant, lower).unwrap();
                    is_ident = v.ident_cons(constant, match_str, is_alpha, is_ident).unwrap();
                    match_str = v.concat(match_str, constant).unwrap();
                    self.prefixes.insert(ident[..=i].to_string(), (match_str, is_ident));
                }
                _ => panic!(),
            }
        }
        (match_str, is_ident)
    }
}

type PResult<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Clone)]
struct Ty {
    text: String,
    s: Str,
    /// `s :: Type`
    is_type: Proof,
    /// the (argument, result) types, for function types
    fun: Option<Box<(Ty, Ty)>>,
}
#[derive(Clone)]
struct Typed {
    expr: Str,
    ty: Ty,
    /// `expr :: ty`
    typed: Proof,
}
#[derive(Clone, Copy, Debug)]
struct Bool {
    a: Str,
    /// `a :: Bool`
    is_bool: Proof,
}
impl Bool {
    fn as_typed(&self, v: &mut Verifier, p: &mut TermParser) -> PResult<Typed> {
        let bool_ty = p.bool_ty(v)?;
        Ok(Typed {
            expr: self.a,
            ty: bool_ty,
            typed: self.is_bool,
        })
    }
}
/// A declared variable `n@T`
struct Decl {
    xt: Str,
    ty: Ty,
    /// `Var n@T`
    is_var: Proof,
    /// `n@T :: T`
    typed: Proof,
}
struct Node {
    t: Typed,
    /// the surface syntax, as it appears in `atom expr surface`
    surface: Str,
    /// for parenthesised surface syntax, `surface` without its parentheses
    inner: Option<Str>,
    /// `atom expr surface`
    atom: Proof,
}
/// A parsed proposition
#[derive(Clone)]
struct Prop {
    /// The core expression `a`
    expr: Str,
    // /// The sugared proposition `s` of `atom a (s)`
    // s: Str,
    // /// `atom a (s)`
    // atom: Proof,
    /// `a :: Bool`
    is_bool: Proof,
    // in particular, this is empty when `a` is a variable
    sugar: Option<Str>,
    // s.map_or(atom a a, |s| atom a "(s)")
    parse_from_src: Proof,
}
impl Prop {
    fn from_node(node: Node) -> PResult<Prop> {
        if node.t.ty.text != "Bool" {
            return Err(format!("expected a Bool, found {}", node.t.ty.text).into());
        }
        Ok(Prop {
            expr: node.t.expr,
            sugar: node.inner,
            parse_from_src: node.atom,
            is_bool: node.t.typed, // assuming the type of the term indicates if it's a Bool
        })
    }
}
struct Fact {
    prop: Prop,
    // `prop.a`
    proof: Proof,
}
struct Cursor<'a> {
    src: &'a str,
    i: usize,
}
impl Cursor<'_> {
    fn ws(&mut self) {
        while self.src.as_bytes().get(self.i).is_some_and(u8::is_ascii_whitespace) {
            self.i += 1;
        }
    }
    fn eat(&mut self, p: &str) -> bool {
        self.ws();
        let ok = self.src[self.i..].starts_with(p);
        if ok {
            self.i += p.len();
        }
        ok
    }
    fn eat_keyword(&mut self, p: &str) -> bool {
        self.ws();
        let rest = &self.src[self.i..];
        let ok = rest.starts_with(p) && rest[p.len()..].starts_with(|c: char| c.is_whitespace());
        if ok {
            self.i += p.len();
        }
        ok
    }
    fn expect(&mut self, p: &str) -> PResult<()> {
        if self.eat(p) {
            Ok(())
        } else {
            Err(format!("expected `{p}` at byte {}", self.i).into())
        }
    }
}

/// Parser for the terms of the `atom` relation. The accepted syntax is the
/// (fully parenthesised) surface syntax of the `parse.*` rules:
///
/// ```text
/// term ::= n@T | ?n@T
///        | (term term) | (term = term) | (term -> term)
///        | (\n@T. term) | (forall n@T. term)
/// T    ::= Bool | 'n | (Fun T T)
/// ```
struct TermParser {
    idents: IdentStore,
    tys: BTreeMap<String, Ty>,
    lits: BTreeMap<String, Str>,
}
impl TermParser {
    fn new(v: &mut Verifier) -> Result<Self> {
        Ok(Self {
            idents: IdentStore::new(v)?,
            tys: BTreeMap::new(),
            lits: BTreeMap::new(),
        })
    }
    fn lit(&mut self, v: &mut Verifier, s: &str) -> Str {
        *self.lits.entry(s.to_string()).or_insert_with(|| v.constant(s).unwrap())
    }
    /// Concatenates `parts[0] strs[0] parts[1] strs[1] ...`, where `parts` are
    /// literals (possibly empty, and possibly one longer than `strs`)
    fn cat(&mut self, v: &mut Verifier, parts: &[&str], strs: &[Str]) -> Str {
        let mut pieces = Vec::new();
        for i in 0..parts.len().max(strs.len()) {
            if let Some(p) = parts.get(i).filter(|p| !p.is_empty()) {
                pieces.push(self.lit(v, p));
            }
            pieces.extend(strs.get(i).copied());
        }
        let mut acc = pieces[0];
        for p in &pieces[1..] {
            acc = v.concat(acc, *p).unwrap();
        }
        acc
    }

    fn bool_ty(&mut self, v: &mut Verifier) -> PResult<Ty> {
        if let Some(t) = self.tys.get("Bool") {
            return Ok(t.clone());
        }
        let s = self.lit(v, "Bool");
        let is_type = v.type_bool()?;
        let ty = Ty { text: "Bool".into(), s, is_type, fun: None };
        self.tys.insert("Bool".into(), ty.clone());
        Ok(ty)
    }
    fn fun_ty(&mut self, v: &mut Verifier, a: &Ty, b: &Ty) -> PResult<Ty> {
        let text = format!("(Fun {} {})", a.text, b.text);
        if let Some(t) = self.tys.get(&text) {
            return Ok(t.clone());
        }
        let s = self.cat(v, &["(Fun ", " ", ")"], &[a.s, b.s]);
        let is_type = v.type_fun(a.s, b.s, a.is_type, b.is_type)?;
        let ty = Ty { text: text.clone(), s, is_type, fun: Some(Box::new((a.clone(), b.clone()))) };
        self.tys.insert(text, ty.clone());
        Ok(ty)
    }
    fn ident(&mut self, v: &mut Verifier, c: &mut Cursor) -> PResult<(String, Str, Proof)> {
        c.ws();
        let start = c.i;
        while c.src.as_bytes().get(c.i).is_some_and(u8::is_ascii_lowercase) {
            c.i += 1;
        }
        if start == c.i {
            return Err(format!("expected an identifier at byte {start}").into());
        }
        let name = &c.src[start..c.i];
        let (s, is_ident) = self.idents.add(name, v);
        Ok((name.to_string(), s, is_ident))
    }
    fn ty(&mut self, v: &mut Verifier, c: &mut Cursor) -> PResult<Ty> {
        if c.eat("Bool") {
            self.bool_ty(v)
        } else if c.eat("'") {
            let (name, n, is_ident) = self.ident(v, c)?;
            let text = format!("'{name}");
            if let Some(t) = self.tys.get(&text) {
                return Ok(t.clone());
            }
            let s = self.cat(v, &["'"], &[n]);
            let is_type = v.type_var(n, is_ident)?;
            let ty = Ty { text: text.clone(), s, is_type, fun: None };
            self.tys.insert(text, ty.clone());
            Ok(ty)
        } else if c.eat("(") {
            c.expect("Fun")?;
            let a = self.ty(v, c)?;
            let b = self.ty(v, c)?;
            c.expect(")")?;
            self.fun_ty(v, &a, &b)
        } else {
            Err(format!("expected a type at byte {}", c.i).into())
        }
    }

    /// `n@T`
    fn decl(&mut self, cx: &mut HashMap<String, Ty>, v: &mut Verifier, c: &mut Cursor) -> PResult<(String, Decl)> {
        let (name, n, is_ident) = self.ident(v, c)?;
        let ty = if c.eat("@") {
            self.ty(v, c)?
        } else {
            cx.get(&name).cloned().ok_or_else(|| format!("type for '{}' not found", name))?
        };
        // c.expect("@")?;
        // let ty = ;
        Ok((name, self.decl_of(v, n, is_ident, ty)?))
    }
    fn decl_of(&mut self, v: &mut Verifier, n: Str, is_ident: Proof, ty: Ty) -> PResult<Decl> {
        let xt = self.cat(v, &["", "@"], &[n, ty.s]);
        let is_var = v.var_intro(ty.s, n, ty.is_type, is_ident)?;
        let typed = v.expr_var(ty.s, n, ty.is_type, is_ident)?;
        Ok(Decl { xt, ty, is_var, typed })
    }
    /// `?n@T`
    fn const_of(&mut self, v: &mut Verifier, d: &Decl) -> PResult<Typed> {
        let expr = self.cat(v, &["?"], &[d.xt]);
        let typed = v.expr_const(d.ty.s, d.xt, d.ty.is_type, d.is_var, d.typed)?;
        Ok(Typed { expr, ty: d.ty.clone(), typed })
    }
    fn op_const(&mut self, v: &mut Verifier, name: &str, ty: Ty) -> PResult<Typed> {
        let (n, is_ident) = self.idents.add(name, v);
        let d = self.decl_of(v, n, is_ident, ty)?;
        self.const_of(v, &d)
    }

    /// `(f a)`
    fn app_typed(&mut self, v: &mut Verifier, f: &Typed, a: &Typed) -> PResult<Typed> {
        let Some((arg, res)) = f.ty.fun.as_deref() else {
            return Err(format!("cannot apply a term of type {}", f.ty.text).into());
        };
        if arg.text != a.ty.text {
            return Err(format!("expected an argument of type {}, found {}", arg.text, a.ty.text).into());
        }
        let expr = self.cat(v, &["(", " ", ")"], &[f.expr, a.expr]);
        let typed = v.expr_app(arg.s, res.s, a.expr, f.expr, arg.is_type, res.is_type, a.typed, f.typed)?;
        Ok(Typed { expr, ty: res.clone(), typed })
    }
    /// `(\x. body)`
    fn lam_typed(&mut self, v: &mut Verifier, x: &Decl, body: &Typed) -> PResult<Typed> {
        let expr = self.cat(v, &["(\\", ". ", ")"], &[x.xt, body.expr]);
        let ty = self.fun_ty(v, &x.ty, &body.ty)?;
        let typed = v.expr_lam(x.ty.s, body.ty.s, body.expr, x.xt, x.ty.is_type, body.ty.is_type, body.typed, x.is_var, x.typed)?;
        Ok(Typed { expr, ty, typed })
    }
    fn node(&mut self, v: &mut Verifier, t: Typed, inner: Str, atom: Proof) -> Node {
        let surface = self.cat(v, &["(", ")"], &[inner]);
        Node { t, surface, inner: Some(inner), atom }
    }

    /// Trivial self-atom: `atom e e` for any typed expr (via `parse.core`).
    fn self_atom(&mut self, v: &mut Verifier, t: &Typed) -> PResult<Node> {
        let atom = v.parse_core(t.ty.s, t.expr, t.ty.is_type, t.typed)?;
        Ok(Node { surface: t.expr, t: t.clone(), inner: None, atom })
        // Ok(self.node(v, t.clone(), t.expr, p))
    }

    fn term(&mut self, cx: &mut HashMap<String, Ty>, v: &mut Verifier, c: &mut Cursor) -> PResult<Node> {
        if c.eat("(") {
            let node = self.compound(cx, v, c)?;
            c.expect(")")?;
            Ok(node)
        } else {
            self.leaf(cx, v, c)
        }
    }
    fn leaf(&mut self, cx: &mut HashMap<String, Ty>, v: &mut Verifier, c: &mut Cursor) -> PResult<Node> {
        let is_const = c.eat("?");
        let d = self.decl(cx, v, c)?;
        let t = if is_const {
            self.const_of(v, &d.1)?
        } else {
            Typed { expr: d.1.xt, ty: d.1.ty.clone(), typed: d.1.typed }
        };
        let atom = v.parse_core(t.ty.s, t.expr, t.ty.is_type, t.typed)?;
        Ok(Node { surface: t.expr, t, inner: None, atom })
    }
    fn imp(&mut self, v: &mut Verifier, a: &Prop, b: &Prop) -> PResult<Prop> {
        let bool_ty = self.bool_ty(v)?;
        // v.show_thm(bool_ty.is_type)?;
        let inner_ty = self.fun_ty(v, &bool_ty, &bool_ty)?;
        // todo!();
        let imp_ty = self.fun_ty(v, &bool_ty, &inner_ty)?;
        let imp = self.op_const(v, "imp", imp_ty)?;
        let atyped = a.as_bool().as_typed(v, self)?;
        let partial = self.app_typed(v, &imp, &atyped)?;
        let btyped = b.as_bool().as_typed(v, self)?;
        let t = self.app_typed(v, &partial, &btyped)?;
        let ap = a.sugar.map_or(a.expr, |s| self.cat(v, &["(", ")"], &[s]));
        let bp = b.sugar.map_or(b.expr, |s| self.cat(v, &["(", ")"], &[s]));
        let atom = v.parse_imp(bool_ty.s, bool_ty.s, a.expr, b.expr, ap, bp, bool_ty.is_type, bool_ty.is_type, a.is_bool, b.is_bool, a.parse_from_src, b.parse_from_src)?;
        let inner = self.cat(v, &["", " -> "], &[ap, bp]);
        Prop::from_node(self.node(v, t, inner, atom))
    }
    fn eq(&mut self, v: &mut Verifier, a: &Node, b: &Node) -> PResult<Node> {
        let bool_ty = self.bool_ty(v)?;
        // v.show_thm(bool_ty.is_type)?;
        let inner_ty = self.fun_ty(v, &b.t.ty, &bool_ty)?;
        // todo!();
        let eq_ty = self.fun_ty(v, &a.t.ty, &inner_ty)?;
        let eq = self.op_const(v, "eq", eq_ty)?;
        let partial = self.app_typed(v, &eq, &a.t)?;
        let t = self.app_typed(v, &partial, &b.t)?;
        let atom = v.parse_eq(a.t.ty.s, b.t.ty.s, b.t.ty.s,
                a.t.expr, b.t.expr, a.surface, b.surface, a.t.ty.is_type, b.t.ty.is_type,b.t.ty.is_type,
                a.t.typed, b.t.typed, a.atom, b.atom)?;
        let inner = self.cat(v, &["", " = "], &[a.surface, b.surface]);
        Ok(self.node(v, t, inner, atom))
    }
    fn compound(&mut self, cx: &mut HashMap<String, Ty>, v: &mut Verifier, c: &mut Cursor) -> PResult<Node> {
        if c.eat("\\") {
            let x = self.decl(cx, v, c)?;
            cx.insert(x.0.clone(), x.1.ty.clone());
            c.expect(".")?;
            let body = self.term(cx, v, c)?;
            let t = self.lam_typed(v, &x.1, &body.t)?;
            let atom = v.parse_lam(body.t.ty.s, body.t.expr, x.1.xt, body.surface, body.t.ty.is_type, body.t.typed, x.1.is_var, body.atom)?;
            let inner = self.cat(v, &["\\", ". "], &[x.1.xt, body.surface]);
            Ok(self.node(v, t, inner, atom))
        } else if c.eat_keyword("forall") {
            let x = self.decl(cx, v, c)?;
            cx.insert(x.0.clone(), x.1.ty.clone());
            c.expect(".")?;
            let body = self.term(cx, v, c)?;
            let bool_ty = self.bool_ty(v)?;
            if body.t.ty.text != "Bool" {
                return Err(format!("forall body must be Bool, found {}", body.t.ty.text).into());
            }
            let lam = self.lam_typed(v, &x.1, &body.t)?;
            let pred = self.fun_ty(v, &x.1.ty, &bool_ty)?;
            let forall_ty = self.fun_ty(v, &pred, &bool_ty)?;
            let forall = self.op_const(v, "forall", forall_ty)?;
            let t = self.app_typed(v, &forall, &lam)?;
            let atom = v.parse_forall(x.1.ty.s, body.t.ty.s, body.t.expr, x.1.xt, body.surface, x.1.ty.is_type, body.t.ty.is_type, body.t.typed, x.1.is_var, body.atom)?;
            let inner = self.cat(v, &["forall ", ". "], &[x.1.xt, body.surface]);
            Ok(self.node(v, t, inner, atom))
        } else {
            let a = self.term(cx, v, c)?;
            if c.eat("->") {
                let b = self.term(cx, v, c)?;
                let bool_ty = self.bool_ty(v)?;
                let inner_ty = self.fun_ty(v, &bool_ty, &bool_ty)?;
                let imp_ty = self.fun_ty(v, &bool_ty, &inner_ty)?;
                let imp = self.op_const(v, "imp", imp_ty)?;
                let partial = self.app_typed(v, &imp, &a.t)?;
                let t = self.app_typed(v, &partial, &b.t)?;
                let atom = v.parse_imp(a.t.ty.s, b.t.ty.s, a.t.expr, b.t.expr, a.surface, b.surface, a.t.ty.is_type, b.t.ty.is_type, a.t.typed, b.t.typed, a.atom, b.atom)?;
                let inner = self.cat(v, &["", " -> "], &[a.surface, b.surface]);
                Ok(self.node(v, t, inner, atom))
            } else if c.eat("=") {
                let b = self.term(cx, v, c)?;
                let bool_ty = self.bool_ty(v)?;
                let inner_ty = self.fun_ty(v, &a.t.ty, &bool_ty)?;
                let eq_ty = self.fun_ty(v, &a.t.ty, &inner_ty)?;
                // println!("its right here");
                // v.out.write_all(b"its right here").unwrap();
                let eq = self.op_const(v, "eq", eq_ty)?;
                let partial = self.app_typed(v, &eq, &a.t)?;
                let t = self.app_typed(v, &partial, &b.t)?;
                let atom = v.parse_eq(a.t.ty.s, b.t.ty.s, a.t.ty.s, a.t.expr, b.t.expr, a.surface, b.surface, a.t.ty.is_type, b.t.ty.is_type, a.t.ty.is_type, a.t.typed, b.t.typed, a.atom, b.atom)?;
                let inner = self.cat(v, &["", " = "], &[a.surface, b.surface]);
                Ok(self.node(v, t, inner, atom))
            } else {
                let b = self.term(cx, v, c)?;
                let t = self.app_typed(v, &a.t, &b.t)?;
                let atom = v.parse_app(a.t.ty.s, b.t.ty.s, a.t.expr, b.t.expr, a.surface, b.surface, a.t.ty.is_type, b.t.ty.is_type, a.t.typed, b.t.typed, a.atom, b.atom)?;
                let inner = self.cat(v, &["", " "], &[a.surface, b.surface]);
                Ok(self.node(v, t, inner, atom))
            }
        }
    }

    fn parse(&mut self, v: &mut Verifier, src: &str) -> PResult<Node> {
        let mut c = Cursor { src, i: 0 };
        let mut cx = HashMap::new();
        let node = self.term(&mut cx, v, &mut c)?;
        c.ws();
        if c.i != src.len() {
            return Err(format!("unexpected trailing input at byte {}", c.i).into());
        }
        Ok(node)
    }
    /// Parses a proposition, proving `atom a (s)` and `a :: Bool`
    fn parse_prop(&mut self, v: &mut Verifier, src: &str) -> PResult<Prop> {
        let node = self.parse(v, src)?;
        if node.t.ty.text != "Bool" {
            return Err(format!("expected a Bool, found {}", node.t.ty.text).into());
        }
        Ok(Prop { expr: node.t.expr, sugar: node.inner, parse_from_src: node.atom, is_bool: node.t.typed })
    }
}
/*
?= = ?= refl
a = b -> a = b assumption (will have to be derived as the standard SKI derivation from SK)
a = b -> (?= a) = (?= b) app-cong
a = a refl
a = b -> ((?= a) a) = ((?= b) a) app-cong
a = a refl
(('= a) a) = (('= b) a) -> ((?= a) a) -> ((?= b) a) eq.mp

I believe you should be able to derive equality of symmetry via thia

SK giving I is
(a -> b -> c) -> (a -> b) -> (a -> c)
(a -> (b -> a) -> a) -> (a -> (b -> a)) -> (a -> a)
mp (a -> (b -> a) -> a)
mp (a -> (b -> a))

 */
// (a -> b -> c) -> (a -> b) -> (a -> c)
fn contraction(v: &mut Verifier, p: &mut TermParser, a: &Prop, b: &Prop, c: &Prop) -> PResult<Fact> {
    let hp = v.contraction(a.expr, b.expr, c.expr, a.is_bool, b.is_bool, c.is_bool)?;
    // v.show_thm(hp)?;
    // v.show_thm(concl.parse_from_src)?;
    let res = {
        let a_ = a.as_bool().as_typed(v, p)?;
        let a_forgetful = Prop::from_node(p.self_atom(v, &a_)?)?;
        let b_ = b.as_bool().as_typed(v, p)?;
        let b_forgetful = Prop::from_node(p.self_atom(v, &b_)?)?;
        let c_ = c.as_bool().as_typed(v, p)?;
        let c_forgetful = Prop::from_node(p.self_atom(v, &c_)?)?;
        let a_b = p.imp(v, &a_forgetful, &b_forgetful)?;
        let a_c = p.imp(v, &a_forgetful, &c_forgetful)?;
        let b_c = p.imp(v, &b_forgetful, &c_forgetful)?;
        let a_b_c = p.imp(v, &a_forgetful, &b_c)?;
        let cncl = p.imp(v, &a_b, &a_c)?;
        let concl = p.imp(v, &a_b_c, &cncl)?;
        v.desugar(concl.sugar.unwrap(), concl.expr, concl.is_bool, concl.parse_from_src, hp)?
    };
    let a_b = p.imp(v, a, b)?;
    let a_c = p.imp(v, a, c)?;
    let b_c = p.imp(v, b, c)?;
    let a_b_c = p.imp(v, a, &b_c)?;
    let cncl = p.imp(v, &a_b, &a_c)?;
    let concl = p.imp(v, &a_b_c, &cncl)?;
    Ok(Fact {
        prop: concl,
        proof: res
    })
}
fn weakening(v: &mut Verifier, p: &mut TermParser, a: &Prop, b: &Prop) -> PResult<Fact> {
    // let a_node = p.self_atom(v, a)?;
    // let b_node = p.self_atom(v, &b_t)?;
    let b_a = p.imp(v, b, a)?;
    
    let a_b_a = p.imp(v, a, &b_a)?;
    let hp = v.weakening(a.expr, b.expr, a.is_bool, b.is_bool)?;
    let res = {
        let a_ = a.as_bool().as_typed(v, p)?;
        let a_forgetful = Prop::from_node(p.self_atom(v, &a_)?)?;
        let b_ = b.as_bool().as_typed(v, p)?;
        let b_forgetful = Prop::from_node(p.self_atom(v, &b_)?)?;
        let b_a = p.imp(v, &b_forgetful, &a_forgetful)?;
        
        let a_b_a = p.imp(v, &a_forgetful, &b_a)?;
        v.desugar(a_b_a.sugar.unwrap(), a_b_a.expr, a_b_a.is_bool, a_b_a.parse_from_src, hp)?
    };
    Ok(Fact {
        prop: a_b_a,
        proof: res
    })
}
fn refl(v: &mut Verifier, p: &mut TermParser, a: &Node) -> PResult<Fact> {
    let a_a = p.eq(v, a, a)?;
    let h1 = v.eq_refl(a.t.ty.s, a.t.expr, a.t.ty.is_type, a.t.typed)?;
    let res = v.desugar(a_a.inner.unwrap(), a_a.t.expr, a_a.t.typed, a_a.atom, h1)?;
    Ok(Fact {
        prop: Prop::from_node(a_a)?,
        proof: res
    })
}
impl Fact {
    fn show_sugared(&self, v: &mut Verifier) -> PResult<()> {
        let h1 = if let Some(sugared) = self.prop.sugar {
            v.sugar(sugared, self.prop.expr, self.prop.is_bool, self.prop.parse_from_src, self.proof)?
        } else {
            self.proof
        };
        v.show_thm(h1)?;
        Ok(())
    }
}
fn mp(v: &mut Verifier, p: &mut TermParser, imp: &Fact, a: &Fact, b: &Prop) -> PResult<Fact> {
    let a_ = a.prop.as_bool().as_typed(v, p)?;
    let a_forgetful = Prop::from_node(p.self_atom(v, &a_)?)?;
    let b_ = b.as_bool().as_typed(v, p)?;
    let b_forgetful = Prop::from_node(p.self_atom(v, &b_)?)?;
    let a_imp_b = p.imp(v, &a_forgetful, &b_forgetful)?;
    
    let hs = v.sugar(a_imp_b.sugar.unwrap(), a_imp_b.expr, a_imp_b.is_bool, a_imp_b.parse_from_src, imp.proof)?;
    let h1 = v.mp(a.prop.expr, b.expr, a.prop.is_bool, b.is_bool, hs, a.proof)?;
    // Implementation of mp goes here
    Ok(Fact {
        prop: b.clone(),
        proof: h1,
    })
}
// 
// (a -> b -> c) -> (a -> b) -> (a -> c)
// (a -> (b -> a) -> a) -> (a -> (b -> a)) -> (a -> a)
// mp (a -> (b -> a) -> a)
// mp (a -> (b -> a))
fn assume(v: &mut Verifier, p: &mut TermParser, a: &Prop) -> PResult<Fact> {
    // Implementation of assume goes here
    let true_typed = p.parse_prop(v, "x@Bool")?;
    let device = p.imp(v, &true_typed, a)?;
    let a_b_a = p.imp(v, a, &device)?;
    let assum = p.imp(v, a, a)?;
    let concl1 = p.imp(v, &a_b_a, &assum)?;
    v.show_thm(device.is_bool)?;
    let find_assum = contraction(v, p, a, &device, a)?;
    v.show_thm(find_assum.proof)?;
    find_assum.show_sugared(v)?;
    let elim1 = weakening(v, p, a, &device)?;
    elim1.show_sugared(v)?;
    v.show_thm(concl1.is_bool)?;
    v.show_thm(concl1.parse_from_src)?;
    let find_assum1 = mp(v, p, &find_assum, &elim1, &concl1)?;
    let elim2 = weakening(v, p, a, &true_typed)?;
    // find_assum1.show_sugared(v)?;
    // elim2.show_sugared(v)?;
    // todo!();
    mp(v, p, &find_assum1, &elim2, &assum)
}
fn main() {
    let out = Box::new(std::io::BufWriter::new(std::io::stdout().lock()));
    let mut verifier = Verifier::new(out);
    let mut parser = TermParser::new(&mut verifier).unwrap();

    // let prop = parser
    //     .parse_prop(&mut verifier, "(forall x@Bool. (x -> (x = x)))")
    //     .unwrap();
    // verifier.show_thm(prop.atom).unwrap();
    // verifier.show_thm(prop.is_bool).unwrap();
    // let prop = parser
    //     .parse_prop(&mut verifier, "((\\x@Bool. x) = (\\y@Bool. ((\\z@Bool. z) y)))")
    //     .unwrap();
    // verifier.show_thm(prop.atom).unwrap();
    // verifier.show_thm(prop.is_bool).unwrap();
    // let a_bool = parser.parse_prop(&mut verifier, "a@Bool").unwrap();
    // let b_bool = parser.parse_prop(&mut verifier, "b@Bool").unwrap();
    // let c_bool = parser.parse_prop(&mut verifier, "c@Bool").unwrap();
    // let fact = contraction(&mut verifier, &mut parser, &a_bool, &b_bool, &c_bool).unwrap();
    // // verifier.show_thm(fact.prop.is_bool).unwrap();
    // // verifier.show_thm(fact.proof).unwrap();
    // fact.show_sugared(&mut verifier).unwrap();
    let a_bool = parser.parse_prop(&mut verifier, "a@Bool").unwrap();
    let b_bool = parser.parse_prop(&mut verifier, "b@Bool").unwrap();
    let fact2 = weakening(&mut verifier, &mut parser, &a_bool, &b_bool).unwrap();
    // verifier.show_thm(fact2.prop.is_bool).unwrap();
    verifier.show_thm(fact2.proof).unwrap();
    fact2.show_sugared(&mut verifier).unwrap();
    let id = parser
        .parse(&mut verifier, "(\\x@Bool. x)")
        .unwrap();
    // let id = prop.t;
    let h1 = refl(&mut verifier, &mut parser, &id).unwrap();
    verifier.show_thm(h1.proof).unwrap();
    h1.show_sugared(&mut verifier).unwrap();

    let assum_fact = assume(&mut verifier, &mut parser, &a_bool).unwrap();
    verifier.show_thm(assum_fact.proof).unwrap();
    assum_fact.show_sugared(&mut verifier).unwrap();
}
impl Prop {
    fn as_bool(&self) -> Bool {
        Bool {
            a: self.expr,
            is_bool: self.is_bool,
        }
    }
}
