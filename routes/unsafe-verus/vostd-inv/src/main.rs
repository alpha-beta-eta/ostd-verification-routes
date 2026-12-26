// For every exec function in a vostd source tree: is it verified, trusted, or outside
// `verus!`, and does it contain unsafe code?
//
// Output, one JSON object per line:
//   {"file":F,"line":L,"fn":P,"in_verus":B,"mode":M,"attrs":[A...],"unsafe_fn":B,"unsafe_blocks":N}
//   M ::= "exec" | "spec" | "proof"
// A file that does not parse yields {"kind":"parse_error",...}.
use verus_syn as syn;
use syn::visit::{self, Visit};

struct V { file: String, path: Vec<String>, in_verus: bool, out: Vec<serde_json::Value>, blocks: usize }

fn attrs_of(attrs: &[syn::Attribute]) -> Vec<String> {
    attrs.iter().filter_map(|a| {
        let s = quote::ToTokens::to_token_stream(&a.meta).to_string().replace(' ', "");
        if s.starts_with("verifier") || s.starts_with("cfg") { Some(s) } else { None }
    }).collect()
}
fn mode_of(sig: &syn::Signature) -> &'static str {
    match &sig.mode {
        syn::FnMode::Spec(_) | syn::FnMode::SpecChecked(_) => "spec",
        syn::FnMode::Proof(_) | syn::FnMode::ProofAxiom(_) => "proof",
        _ => "exec",
    }
}

impl V {
    fn func(&mut self, sig: &syn::Signature, attrs: &[syn::Attribute], body: Option<&syn::Block>) {
        self.path.push(sig.ident.to_string());
        let saved = self.blocks; self.blocks = 0;
        if let Some(b) = body { self.visit_block(b); }
        let n = self.blocks; self.blocks = saved + n;
        self.out.push(serde_json::json!({
            "file": self.file, "line": sig.ident.span().start().line, "fn": self.path.join("::"),
            "in_verus": self.in_verus, "mode": mode_of(sig), "attrs": attrs_of(attrs),
            "unsafe_fn": sig.unsafety.is_some(), "unsafe_blocks": n,
        }));
        self.path.pop();
    }
}

impl<'ast> Visit<'ast> for V {
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) { self.path.push(m.ident.to_string()); visit::visit_item_mod(self, m); self.path.pop(); }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        self.path.push(format!("impl {}", quote::ToTokens::to_token_stream(&*i.self_ty).to_string().replace(' ', "")));
        visit::visit_item_impl(self, i); self.path.pop();
    }
    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) { self.path.push(t.ident.to_string()); visit::visit_item_trait(self, t); self.path.pop(); }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) { self.func(&f.sig, &f.attrs, Some(&f.block)); }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) { self.func(&f.sig, &f.attrs, Some(&f.block)); }
    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) { self.func(&f.sig, &f.attrs, f.default.as_ref()); }
    fn visit_expr_unsafe(&mut self, e: &'ast syn::ExprUnsafe) { self.blocks += 1; visit::visit_expr_unsafe(self, e); }
    fn visit_item_macro(&mut self, m: &'ast syn::ItemMacro) {
        let name = m.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
        if name == "verus" {
            match syn::parse2::<syn::File>(m.mac.tokens.clone()) {
                Ok(f) => { let was = self.in_verus; self.in_verus = true; self.visit_file(&f); self.in_verus = was; }
                Err(e) => self.out.push(serde_json::json!({"kind":"parse_error","file":self.file,"where":"verus!","error":e.to_string()})),
            }
        }
        visit::visit_item_macro(self, m);
    }
}

fn main() {
    let root = std::env::args().nth(1).expect("usage: vostd-inv <src-dir>");
    for e in walkdir::WalkDir::new(&root).sort_by_file_name() {
        let e = e.unwrap();
        if !e.path().extension().map_or(false, |x| x == "rs") { continue; }
        let rel = e.path().strip_prefix(&root).unwrap().display().to_string();
        let src = std::fs::read_to_string(e.path()).unwrap();
        match syn::parse_file(&src) {
            Ok(f) => { let mut v = V { file: rel, path: vec![], in_verus: false, out: vec![], blocks: 0 }; v.visit_file(&f); for o in v.out { println!("{o}"); } }
            Err(err) => println!("{}", serde_json::json!({"kind":"parse_error","file":rel,"error":err.to_string()})),
        }
    }
}
