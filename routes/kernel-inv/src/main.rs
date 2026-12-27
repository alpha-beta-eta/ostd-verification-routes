// Inventory of the functions of a safe-Rust kernel tree: where they can panic, and which
// language constructs they use that verification tools treat specially.
//
// Output: one JSON object per line (stdout)
//   {"kind":"fn","file":F,"line":L,"fn":P,"lines":N,"unsafe":B,
//    "panics":{<site>:<count>},"uses":{<construct>:<count>}}
//   {"kind":"parse_error","file":F,"error":E}
//   <site> ::= unwrap | expect | panic | unreachable | assert | debug_assert | todo
//            | index | slice_index | add_sub_mul | div_rem | shift | neg
//   <construct> ::= loop | closure | dyn | impl_trait | generic | trait_method | lock
//            | atomic | user_mem | arc | raw_ptr | float | str_fmt | alloc | macro_unparsed
// Syntactic approximation: no types, so `add_sub_mul` counts also non-integer operands,
// and `index` counts map indexing. Literal-only arithmetic is not counted.
// Test code (#[cfg(ktest)], #[cfg(test)], #[ktest], #[test], files test.rs/tests.rs) is skipped.
use std::collections::BTreeMap;
use syn::visit::{self, Visit};

type Counts = BTreeMap<&'static str, usize>;

#[derive(Default)]
struct Frame { panics: Counts, uses: Counts }

struct Scan { file: String, path: Vec<String>, stack: Vec<Frame> }

fn last_seg(p: &syn::Path) -> String { p.segments.last().map(|s| s.ident.to_string()).unwrap_or_default() }

fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        let n = last_seg(a.path());
        if n == "ktest" || n == "test" { return true; }
        // cfg(test), cfg(ktest), cfg(all(ktest, ..)); not cfg(not(ktest))
        fn mentions(m: &syn::Meta) -> bool {
            match m {
                syn::Meta::Path(p) => { let n = last_seg(p); n == "ktest" || n == "test" }
                syn::Meta::List(l) => {
                    let n = last_seg(&l.path);
                    (n == "cfg" || n == "all" || n == "any")
                        && l.parse_args_with(syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
                            .map_or(false, |ms| ms.iter().any(mentions))
                }
                syn::Meta::NameValue(_) => false,
            }
        }
        n == "cfg" && mentions(&a.meta)
    })
}

fn is_lit(e: &syn::Expr) -> bool {
    match e {
        syn::Expr::Lit(_) => true,
        syn::Expr::Paren(p) => is_lit(&p.expr),
        syn::Expr::Binary(b) => is_lit(&b.left) && is_lit(&b.right),
        _ => false,
    }
}

impl Scan {
    fn p(&mut self, k: &'static str) { if let Some(f) = self.stack.last_mut() { *f.panics.entry(k).or_default() += 1; } }
    fn u(&mut self, k: &'static str) { if let Some(f) = self.stack.last_mut() { *f.uses.entry(k).or_default() += 1; } }
    fn func(&mut self, sig: &syn::Signature, block: &syn::Block) {
        self.path.push(sig.ident.to_string());
        self.stack.push(Frame::default());
        if sig.generics.params.iter().any(|p| matches!(p, syn::GenericParam::Type(_))) { self.u("generic"); }
        visit::visit_signature(self, sig);
        visit::visit_block(self, block);
        let f = self.stack.pop().unwrap();
        let a = sig.fn_token.span.start().line;
        let b = block.brace_token.span.close().end().line;
        println!("{}", serde_json::json!({
            "kind": "fn", "file": self.file, "line": a, "fn": self.path.join("::"), "lines": b - a + 1,
            "unsafe": sig.unsafety.is_some(), "panics": f.panics, "uses": f.uses }));
        self.path.pop();
    }
}

impl<'ast> Visit<'ast> for Scan {
    fn visit_item(&mut self, i: &'ast syn::Item) {
        let attrs: &[syn::Attribute] = match i {
            syn::Item::Fn(x) => &x.attrs, syn::Item::Mod(x) => &x.attrs, syn::Item::Impl(x) => &x.attrs,
            syn::Item::Const(x) => &x.attrs, syn::Item::Static(x) => &x.attrs, syn::Item::Trait(x) => &x.attrs,
            _ => &[],
        };
        if is_test(attrs) { return; }
        visit::visit_item(self, i);
    }
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        self.path.push(m.ident.to_string()); visit::visit_item_mod(self, m); self.path.pop();
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        let n = match &*i.self_ty { syn::Type::Path(p) => last_seg(&p.path), _ => "_".into() };
        let t = i.trait_.as_ref().map(|(_, p, _)| format!(" as {}", last_seg(p))).unwrap_or_default();
        self.path.push(format!("<{n}{t}>")); visit::visit_item_impl(self, i); self.path.pop();
    }
    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) {
        self.path.push(t.ident.to_string()); visit::visit_item_trait(self, t); self.path.pop();
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) { self.func(&f.sig, &f.block); }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) { if !is_test(&f.attrs) { self.func(&f.sig, &f.block); } }
    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) { if let Some(b) = &f.default { self.func(&f.sig, b); } }

    fn visit_expr_method_call(&mut self, e: &'ast syn::ExprMethodCall) {
        match e.method.to_string().as_str() {
            "unwrap" => self.p("unwrap"), "expect" => self.p("expect"),
            "lock" | "disable_irq" | "write" | "read" | "upread" if e.args.is_empty() => self.u("lock"),
            "load" | "store" | "fetch_add" | "fetch_sub" | "fetch_or" | "fetch_and" | "compare_exchange"
                | "compare_exchange_weak" | "swap" | "fetch_update" => self.u("atomic"),
            "read_val" | "write_val" | "read_bytes" | "write_bytes" | "reader" | "writer"
                | "read_cstring" | "get_user_space" | "user_space" => self.u("user_mem"),
            "push" | "collect" | "to_vec" | "to_string" | "insert" | "extend" => self.u("alloc"),
            _ => {}
        }
        visit::visit_expr_method_call(self, e);
    }
    fn visit_expr_call(&mut self, e: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*e.func {
            let s: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            if s.len() >= 2 && matches!(s[s.len()-2].as_str(), "Arc" | "Weak" | "Box" | "Vec") { self.u("arc"); }
        }
        visit::visit_expr_call(self, e);
    }
    fn visit_expr_index(&mut self, e: &'ast syn::ExprIndex) {
        if matches!(&*e.index, syn::Expr::Range(_)) { self.p("slice_index") } else { self.p("index") }
        visit::visit_expr_index(self, e);
    }
    fn visit_expr_binary(&mut self, e: &'ast syn::ExprBinary) {
        use syn::BinOp::*;
        if !(is_lit(&e.left) && is_lit(&e.right)) {
            match e.op {
                Add(_) | Sub(_) | Mul(_) | AddAssign(_) | SubAssign(_) | MulAssign(_) => self.p("add_sub_mul"),
                Div(_) | Rem(_) | DivAssign(_) | RemAssign(_) => if !is_lit(&e.right) { self.p("div_rem") },
                Shl(_) | Shr(_) | ShlAssign(_) | ShrAssign(_) => if !is_lit(&e.right) { self.p("shift") },
                _ => {}
            }
        }
        visit::visit_expr_binary(self, e);
    }
    fn visit_expr_for_loop(&mut self, e: &'ast syn::ExprForLoop) { self.u("loop"); visit::visit_expr_for_loop(self, e); }
    fn visit_expr_while(&mut self, e: &'ast syn::ExprWhile) { self.u("loop"); visit::visit_expr_while(self, e); }
    fn visit_expr_loop(&mut self, e: &'ast syn::ExprLoop) { self.u("loop"); visit::visit_expr_loop(self, e); }
    fn visit_expr_closure(&mut self, e: &'ast syn::ExprClosure) { self.u("closure"); visit::visit_expr_closure(self, e); }
    fn visit_type_trait_object(&mut self, t: &'ast syn::TypeTraitObject) { self.u("dyn"); visit::visit_type_trait_object(self, t); }
    fn visit_type_impl_trait(&mut self, t: &'ast syn::TypeImplTrait) { self.u("impl_trait"); visit::visit_type_impl_trait(self, t); }
    fn visit_type_ptr(&mut self, t: &'ast syn::TypePtr) { self.u("raw_ptr"); visit::visit_type_ptr(self, t); }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        let n = last_seg(&m.path);
        match n.as_str() {
            "panic" => self.p("panic"), "unreachable" => self.p("unreachable"),
            "todo" | "unimplemented" => self.p("todo"),
            "assert" | "assert_eq" | "assert_ne" => self.p("assert"),
            "debug_assert" | "debug_assert_eq" | "debug_assert_ne" => self.p("debug_assert"),
            "format" | "write" | "writeln" | "print" | "println" => self.u("str_fmt"),
            _ => {}
        }
        if let Ok(b) = m.parse_body_with(syn::Block::parse_within) {
            for st in &b { visit::visit_stmt(self, st); }
        } else if let Ok(a) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) {
            for e in &a { visit::visit_expr(self, e); }
        } else { self.u("macro_unparsed"); }
    }
}

fn main() {
    let root = std::env::args().nth(1).expect("usage: kernel-inv <dir>");
    for e in walkdir::WalkDir::new(&root).sort_by_file_name() {
        let e = e.unwrap();
        let p = e.path();
        let s = p.to_string_lossy().to_string();
        if p.extension().map_or(true, |x| x != "rs") || s.contains("/target/") { continue; }
        let n = p.file_name().unwrap().to_string_lossy().to_string();
        if n == "test.rs" || n == "tests.rs" || s.contains("/tests/") || s.contains("/test/") { continue; }
        let rel = p.strip_prefix(&root).unwrap().display().to_string();
        match syn::parse_file(&std::fs::read_to_string(p).unwrap()) {
            Ok(ast) => {
                if is_test(&ast.attrs) { continue; }
                Scan { file: rel, path: vec![], stack: vec![] }.visit_file(&ast)
            }
            Err(err) => println!("{}", serde_json::json!({"kind":"parse_error","file":rel,"error":err.to_string()})),
        }
    }
}
