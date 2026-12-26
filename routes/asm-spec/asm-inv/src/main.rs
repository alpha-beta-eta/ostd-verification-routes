// Inventory of inline assembly in a Rust source tree.
//
// Usage: asm-inv <root-dir>
// Output: one JSON object per line (stdout):
//   {"kind":"asm","file":F,"line":L,"fn":P,"mac":M,"template":[S...],
//    "operands":[O...],"options":[S...],"clobber_abi":[S...],
//    "includes":[F...]}
//     M ::= "asm" | "global_asm" | "naked_asm"
//     O ::= {"dir":D,"reg":R,"name":N|null}
//       D ::= "in" | "out" | "lateout" | "inout" | "inlateout" | "sym" | "const"
//   {"kind":"dep_use"|"dep_call","file":F,"line":L,"fn":P,"path":S}
//     dep_use: a `use` item (flattened; `*` for globs); dep_call: a path
//     written out in full at the use site.
//     a path mentioning a crate whose functions wrap inline assembly
//     (x86_64::instructions, x86_64::registers, riscv, loongArch64,
//     core::arch, aarch64_cpu, ...); syntactic, no name resolution.
// Template strings are kept verbatim; `concat!` and `include_str!` are
// expanded one level (include_str! path relative to the source file).
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use serde_json::json;
use std::path::{Path, PathBuf};
use syn::visit::{self, Visit};

const DEP_PREFIXES: &[&str] = &[
    "x86_64::instructions", "x86_64::registers", "x86::", "riscv::", "loongArch64::",
    "core::arch", "aarch64_cpu::", "tdx_guest::", "x86_64::structures::paging::mapper",
];

fn last_seg(p: &syn::Path) -> String {
    p.segments.last().map(|s| s.ident.to_string()).unwrap_or_default()
}

fn split_commas(ts: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut out = vec![vec![]];
    for t in ts {
        match &t {
            TokenTree::Punct(p) if p.as_char() == ',' => out.push(vec![]),
            _ => out.last_mut().unwrap().push(t),
        }
    }
    out.retain(|v| !v.is_empty());
    out
}

struct V<'a> { file: &'a Path, rel: String, fn_stack: Vec<String> }

impl<'a> V<'a> {
    fn cur_fn(&self) -> String { self.fn_stack.join("::") }

    // Returns (strings, included files) for a template argument.
    fn template_of(&self, arg: &[TokenTree], incs: &mut Vec<String>) -> Option<Vec<String>> {
        match arg {
            [TokenTree::Literal(l)] => {
                let s: syn::LitStr = syn::parse_str(&l.to_string()).ok()?;
                Some(vec![s.value()])
            }
            [TokenTree::Ident(i), TokenTree::Punct(b), TokenTree::Group(g)]
                if b.as_char() == '!' && g.delimiter() == Delimiter::Parenthesis =>
            {
                let name = i.to_string();
                let parts = split_commas(g.stream());
                if name == "concat" {
                    let mut v = vec![];
                    for p in parts { v.extend(self.template_of(&p, incs)?); }
                    Some(vec![v.concat()])
                } else if name == "include_str" {
                    let s: syn::LitStr = match parts.first()?.as_slice() {
                        [TokenTree::Literal(l)] => syn::parse_str(&l.to_string()).ok()?,
                        _ => return None,
                    };
                    let p: PathBuf = self.file.parent()?.join(s.value());
                    incs.push(s.value());
                    match std::fs::read_to_string(&p) {
                        Ok(t) => Some(vec![t]),
                        Err(e) => panic!("include_str {}: {e}", p.display()),
                    }
                } else if name == "env" {
                    match parts.first()?.as_slice() {
                        [TokenTree::Literal(l)] => {
                            let s: syn::LitStr = syn::parse_str(&l.to_string()).ok()?;
                            Some(vec![format!("${{{}}}", s.value())])
                        }
                        _ => None,
                    }
                } else { None }
            }
            _ => None,
        }
    }

    fn asm(&mut self, mac: &syn::Macro, kind: &str) {
        let line = mac.path.segments[0].ident.span().start().line;
        let mut template = vec![];
        let mut operands = vec![];
        let mut options = vec![];
        let mut clobber = vec![];
        let mut incs = vec![];
        let mut unparsed = vec![];
        for arg in split_commas(mac.tokens.clone()) {
            if operands.is_empty() && options.is_empty() {
                if let Some(t) = self.template_of(&arg, &mut incs) { template.extend(t); continue; }
            }
            // [name =] dir(reg) expr | options(...) | clobber_abi(...)
            let (name, rest) = match arg.as_slice() {
                [TokenTree::Ident(n), TokenTree::Punct(eq), rest @ ..]
                    if eq.as_char() == '=' => (Some(n.to_string()), rest),
                rest => (None, rest),
            };
            match rest {
                [TokenTree::Ident(d), TokenTree::Group(g), ..]
                    if g.delimiter() == Delimiter::Parenthesis =>
                {
                    let d = d.to_string();
                    let inner: Vec<String> = split_commas(g.stream()).iter()
                        .map(|v| v.iter().map(|t| t.to_string()).collect::<String>()).collect();
                    match d.as_str() {
                        "options" => options.extend(inner),
                        "clobber_abi" => clobber.extend(inner),
                        "in" | "out" | "lateout" | "inout" | "inlateout" => operands.push(
                            json!({"dir": d, "reg": inner.join(","), "name": name})),
                        _ => unparsed.push(arg.iter().map(|t| t.to_string()).collect::<String>()),
                    }
                }
                [TokenTree::Ident(d), ..] if d == "sym" || d == "const" =>
                    operands.push(json!({"dir": d.to_string(), "reg": "", "name": name})),
                _ => unparsed.push(arg.iter().map(|t| t.to_string()).collect::<String>()),
            }
        }
        if !unparsed.is_empty() {
            panic!("{}:{line}: unrecognized asm arguments {unparsed:?}", self.rel);
        }
        println!("{}", json!({"kind":"asm","file":self.rel,"line":line,"fn":self.cur_fn(),
            "mac":kind,"template":template,"operands":operands,"options":options,
            "clobber_abi":clobber,"includes":incs}));
    }

    fn dep(&self, p: &syn::Path) {
        let s: String = p.segments.iter().map(|s| s.ident.to_string())
            .collect::<Vec<_>>().join("::");
        if DEP_PREFIXES.iter().any(|d| s.starts_with(d)) {
            let line = p.segments[0].ident.span().start().line;
            println!("{}", json!({"kind":"dep_call","file":self.rel,"line":line,
                "fn":self.cur_fn(),"path":s}));
        }
    }
}

fn is_asm(m: &syn::Macro) -> Option<&'static str> {
    match last_seg(&m.path).as_str() {
        "asm" => Some("asm"), "global_asm" => Some("global_asm"),
        "naked_asm" => Some("naked_asm"), _ => None,
    }
}

impl<'ast, 'a> Visit<'ast> for V<'a> {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.fn_stack.push(f.sig.ident.to_string());
        visit::visit_item_fn(self, f);
        self.fn_stack.pop();
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.fn_stack.push(f.sig.ident.to_string());
        visit::visit_impl_item_fn(self, f);
        self.fn_stack.pop();
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        if let Some(k) = is_asm(m) { self.asm(m, k); }
        else {
            // Look inside other macros' bodies only if they parse as expressions/items.
            if let Ok(e) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) {
                for x in e.iter() { self.visit_expr(x); }
            }
        }
        visit::visit_macro(self, m);
    }
    fn visit_item_use(&mut self, u: &'ast syn::ItemUse) {
        fn flat(t: &syn::UseTree, pre: &str, out: &mut Vec<(String, usize)>) {
            use syn::UseTree::*;
            let j = |s: String| if pre.is_empty() { s } else { format!("{pre}::{s}") };
            match t {
                Path(p) => flat(&p.tree, &j(p.ident.to_string()), out),
                Name(n) => out.push((j(n.ident.to_string()), n.ident.span().start().line)),
                Rename(r) => out.push((j(r.ident.to_string()), r.ident.span().start().line)),
                Glob(g) => out.push((j("*".into()), g.star_token.spans[0].start().line)),
                Group(g) => for x in &g.items { flat(x, pre, out) },
            }
        }
        let mut v = vec![];
        flat(&u.tree, "", &mut v);
        for (s, line) in v {
            if DEP_PREFIXES.iter().any(|d| s.starts_with(d)) {
                println!("{}", json!({"kind":"dep_use","file":self.rel,"line":line,
                    "fn":self.cur_fn(),"path":s}));
            }
        }
    }
    fn visit_path(&mut self, p: &'ast syn::Path) {
        self.dep(p);
        visit::visit_path(self, p);
    }
}

fn main() {
    let root = PathBuf::from(std::env::args().nth(1).expect("usage: asm-inv <root>"));
    let mut files: Vec<_> = walkdir::WalkDir::new(&root).into_iter()
        .filter_map(Result::ok)
        .filter(|e| e.path().extension().map_or(false, |x| x == "rs"))
        .map(|e| e.into_path()).collect();
    files.sort();
    for f in files {
        let src = std::fs::read_to_string(&f).unwrap();
        let ast = match syn::parse_file(&src) {
            Ok(a) => a,
            Err(e) => panic!("parse {}: {e}", f.display()),
        };
        let rel = f.strip_prefix(&root).unwrap().to_string_lossy().replace('\\', "/");
        let mut v = V { file: &f, rel, fn_stack: vec![] };
        v.visit_file(&ast);
    }
}
