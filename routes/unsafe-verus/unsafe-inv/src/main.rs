// Inventory of unsafe sites in a Rust source tree, by syntactic construct.
//
// Output: one JSON object per line (stdout):
//   {"kind":"site","file":F,"line":L,"fn":P,"site":S,"tags":[T...]}
//     S ::= "unsafe_block" | "unsafe_fn_body" | "unsafe_impl" | "unsafe_trait"
//   {"kind":"unsafe_fn","file":F,"line":L,"fn":P}
// Tags are syntactic approximations (no type information):
//   raw_deref            unary `*e` inside an unsafe context
//   cast_to_ptr          `e as *const T` / `e as *mut T`
//   ptr_method:<m>       method call with a pointer-API name (add, read, ...)
//   ptr_fn:<f>           call of core::ptr / mem / slice / intrinsics functions
//   asm                  asm!/global_asm!/naked_asm!
//   static_mut           access to a `static mut` declared in the tree
//   unsafe_call          call of a function or method declared `unsafe` in the tree
//   other                unsafe context with none of the above
use std::collections::{BTreeSet, HashSet};
use syn::visit::{self, Visit};

const PTR_METHODS: &[&str] = &[
    "add", "sub", "offset", "byte_add", "byte_sub", "byte_offset", "wrapping_add",
    "wrapping_sub", "read", "write", "read_volatile", "write_volatile", "read_unaligned",
    "write_unaligned", "copy_to", "copy_to_nonoverlapping", "copy_from",
    "copy_from_nonoverlapping", "write_bytes", "as_ref", "as_mut", "as_ptr", "as_mut_ptr",
    "cast", "cast_mut", "cast_const", "offset_from", "assume_init", "assume_init_ref",
    "assume_init_mut", "assume_init_read", "get_unchecked", "get_unchecked_mut",
    "from_raw", "into_raw", "from_raw_parts", "from_raw_parts_mut", "get", "drop_in_place",
    "unwrap_unchecked", "unchecked_add", "unchecked_sub", "unchecked_mul",
];
const PTR_FNS: &[&str] = &[
    "read", "write", "copy", "copy_nonoverlapping", "write_bytes", "read_volatile",
    "write_volatile", "read_unaligned", "write_unaligned", "drop_in_place", "transmute",
    "transmute_copy", "zeroed", "from_raw_parts", "from_raw_parts_mut", "null", "null_mut",
    "addr_of", "addr_of_mut", "slice_from_raw_parts", "slice_from_raw_parts_mut",
    "with_exposed_provenance", "with_exposed_provenance_mut", "from_raw", "into_raw",
    "from_ref", "from_mut", "unreachable_unchecked", "forget", "volatile_copy_memory",
    "volatile_set_memory", "unaligned_volatile_load", "unaligned_volatile_store",
    "assume", "replace", "swap",
];

struct Decls { unsafe_fns: HashSet<String>, static_muts: HashSet<String> }

struct Collect<'a> { decls: &'a mut Decls }
impl<'ast, 'a> Visit<'ast> for Collect<'a> {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        if f.sig.unsafety.is_some() { self.decls.unsafe_fns.insert(f.sig.ident.to_string()); }
        visit::visit_item_fn(self, f);
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        if f.sig.unsafety.is_some() { self.decls.unsafe_fns.insert(f.sig.ident.to_string()); }
        visit::visit_impl_item_fn(self, f);
    }
    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        if f.sig.unsafety.is_some() { self.decls.unsafe_fns.insert(f.sig.ident.to_string()); }
        visit::visit_trait_item_fn(self, f);
    }
    fn visit_item_static(&mut self, s: &'ast syn::ItemStatic) {
        if matches!(s.mutability, syn::StaticMutability::Mut(_)) {
            self.decls.static_muts.insert(s.ident.to_string());
        }
        visit::visit_item_static(self, s);
    }
}

struct Scan<'a> {
    decls: &'a Decls,
    file: String,
    path: Vec<String>,  // module / impl / fn names
    depth: usize,       // >0 inside an unsafe context
    tags: BTreeSet<String>,
    out: Vec<serde_json::Value>,
}

fn last_seg(p: &syn::Path) -> String { p.segments.last().map(|s| s.ident.to_string()).unwrap_or_default() }

impl<'a> Scan<'a> {
    fn enter<F: FnOnce(&mut Self)>(&mut self, site: &str, line: usize, body: F) {
        let saved = std::mem::take(&mut self.tags);
        self.depth += 1;
        body(self);
        self.depth -= 1;
        let mut tags = std::mem::replace(&mut self.tags, saved);
        if tags.is_empty() { tags.insert("other".into()); }
        // nested sites also contribute to the enclosing one
        for t in &tags { if self.depth > 0 { self.tags.insert(t.clone()); } }
        self.out.push(serde_json::json!({
            "kind": "site", "file": self.file, "line": line, "fn": self.path.join("::"),
            "site": site, "tags": tags.into_iter().collect::<Vec<_>>(),
        }));
    }
    fn tag(&mut self, t: String) { if self.depth > 0 { self.tags.insert(t); } }
}

fn is_asm_mac(m: &syn::Macro) -> bool {
    matches!(last_seg(&m.path).as_str(), "asm" | "global_asm" | "naked_asm")
}

impl<'ast, 'a> Visit<'ast> for Scan<'a> {
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        self.path.push(m.ident.to_string()); visit::visit_item_mod(self, m); self.path.pop();
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        self.path.push(format!("impl {}", quote::ToTokens::to_token_stream(&*i.self_ty).to_string().replace(' ', "")));
        if i.unsafety.is_some() {
            let line = i.impl_token.span.start().line;
            self.enter("unsafe_impl", line, |s| { s.tags.insert("unsafe_impl".into()); });
        }
        visit::visit_item_impl(self, i);
        self.path.pop();
    }
    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) {
        if t.unsafety.is_some() {
            let line = t.trait_token.span.start().line;
            self.enter("unsafe_trait", line, |s| { s.tags.insert("unsafe_trait".into()); });
        }
        self.path.push(t.ident.to_string()); visit::visit_item_trait(self, t); self.path.pop();
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.path.push(f.sig.ident.to_string());
        if f.sig.unsafety.is_some() {
            let line = f.sig.fn_token.span.start().line;
            self.out.push(serde_json::json!({"kind":"unsafe_fn","file":self.file,"line":line,"fn":self.path.join("::")}));
            self.enter("unsafe_fn_body", line, |s| visit::visit_block(s, &f.block));
        } else { visit::visit_item_fn(self, f); }
        self.path.pop();
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.path.push(f.sig.ident.to_string());
        if f.sig.unsafety.is_some() {
            let line = f.sig.fn_token.span.start().line;
            self.out.push(serde_json::json!({"kind":"unsafe_fn","file":self.file,"line":line,"fn":self.path.join("::")}));
            self.enter("unsafe_fn_body", line, |s| visit::visit_block(s, &f.block));
        } else { visit::visit_impl_item_fn(self, f); }
        self.path.pop();
    }
    fn visit_expr_unsafe(&mut self, e: &'ast syn::ExprUnsafe) {
        let line = e.unsafe_token.span.start().line;
        self.enter("unsafe_block", line, |s| visit::visit_block(s, &e.block));
    }
    fn visit_expr_unary(&mut self, e: &'ast syn::ExprUnary) {
        if matches!(e.op, syn::UnOp::Deref(_)) { self.tag("raw_deref".into()); }
        visit::visit_expr_unary(self, e);
    }
    fn visit_expr_cast(&mut self, e: &'ast syn::ExprCast) {
        if matches!(*e.ty, syn::Type::Ptr(_)) { self.tag("cast_to_ptr".into()); }
        visit::visit_expr_cast(self, e);
    }
    fn visit_expr_method_call(&mut self, e: &'ast syn::ExprMethodCall) {
        let m = e.method.to_string();
        if self.decls.unsafe_fns.contains(&m) { self.tag("unsafe_call".into()); }
        if PTR_METHODS.contains(&m.as_str()) { self.tag(format!("ptr_method:{m}")); }
        visit::visit_expr_method_call(self, e);
    }
    fn visit_expr_call(&mut self, e: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*e.func {
            let f = last_seg(&p.path);
            let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            let qualified = segs.len() >= 2 && matches!(segs[segs.len()-2].as_str(),
                "ptr" | "mem" | "slice" | "intrinsics" | "hint" | "NonNull" | "Box" | "Arc" | "Vec");
            if PTR_FNS.contains(&f.as_str()) && (qualified || segs.len() == 1) {
                self.tag(format!("ptr_fn:{f}"));
            }
            if self.decls.unsafe_fns.contains(&f) { self.tag("unsafe_call".into()); }
        }
        visit::visit_expr_call(self, e);
    }
    fn visit_expr_path(&mut self, e: &'ast syn::ExprPath) {
        if self.decls.static_muts.contains(&last_seg(&e.path)) { self.tag("static_mut".into()); }
        visit::visit_expr_path(self, e);
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if is_asm_mac(m) { self.tag("asm".into()); }
        // Descend into macro bodies that parse as expressions/statements (e.g. assert!, vec!).
        if let Ok(b) = m.parse_body_with(syn::Block::parse_within) {
            for st in &b { visit::visit_stmt(self, st); }
        } else if let Ok(args) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) {
            for a in &args { visit::visit_expr(self, a); }
        }
        visit::visit_macro(self, m);
    }
    fn visit_item_macro(&mut self, m: &'ast syn::ItemMacro) {
        if is_asm_mac(&m.mac) {
            let line = m.mac.path.segments[0].ident.span().start().line;
            self.enter("global_asm", line, |s| { s.tags.insert("asm".into()); });
        }
        visit::visit_item_macro(self, m);
    }
}

fn main() {
    let root = std::env::args().nth(1).expect("usage: unsafe-inv <src-dir>");
    let mut files = vec![];
    for e in walkdir::WalkDir::new(&root).sort_by_file_name() {
        let e = e.unwrap();
        if e.path().extension().map_or(false, |x| x == "rs") { files.push(e.path().to_path_buf()); }
    }
    let mut parsed = vec![];
    let mut decls = Decls { unsafe_fns: HashSet::new(), static_muts: HashSet::new() };
    for f in &files {
        let src = std::fs::read_to_string(f).unwrap();
        match syn::parse_file(&src) {
            Ok(ast) => { Collect { decls: &mut decls }.visit_file(&ast); parsed.push((f.clone(), ast)); }
            Err(err) => println!("{}", serde_json::json!({"kind":"parse_error","file":f.display().to_string(),"error":err.to_string()})),
        }
    }
    for (f, ast) in &parsed {
        let rel = f.strip_prefix(&root).unwrap().display().to_string();
        let mut s = Scan { decls: &decls, file: rel, path: vec![], depth: 0, tags: BTreeSet::new(), out: vec![] };
        s.visit_file(ast);
        for v in s.out { println!("{v}"); }
    }
}
