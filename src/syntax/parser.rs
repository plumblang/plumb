use crate::syntax::ast::{Expr, ExprKind, Module};
use crate::syntax::diag::Diagnostic;
use crate::syntax::span::{SourceFile, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parse {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn parse(_file: &SourceFile) -> Parse {
    Parse {
        module: Module {
            imports: Vec::new(),
            items: Vec::new(),
            comments: Vec::new(),
        },
        diagnostics: Vec::new(),
    }
}

pub fn parse_expr(file: &SourceFile) -> (Expr, Vec<Diagnostic>) {
    (
        Expr {
            kind: ExprKind::Error,
            span: Span::new(file.id, 0, 0),
        },
        Vec::new(),
    )
}

pub fn dump(_module: &Module) -> String {
    "(module)".to_string()
}

pub fn dump_expr(_expr: &Expr) -> String {
    "(error)".to_string()
}

pub fn format(_module: &Module, file: &SourceFile) -> String {
    file.text.clone()
}
