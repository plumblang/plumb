use crate::syntax::ast::Module;
use crate::syntax::diag::Diagnostic;
use crate::syntax::ir::ResolvedProgram;

pub fn resolve_modules(_modules: &[Module]) -> (ResolvedProgram, Vec<Diagnostic>) {
    (ResolvedProgram::default(), Vec::new())
}
