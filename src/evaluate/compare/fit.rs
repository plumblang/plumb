use super::*;
use crate::syntax::ast::{Emission, FitDecl};
use crate::syntax::diag::{Code, Diagnostic};

fn parameters<'a>(prog: &'a ElaboratedProgram, f: &FitDecl) -> Option<&'a [AxesItem]> {
    let artifact = prog.resolved.artifacts.get(&f.model.dotted())?;
    let axis = artifact.axes.first()?.dotted();
    match prog.artifacts.get(&axis)? {
        LoadedArtifact::Axes(a, _) => Some(&a.items),
        _ => None,
    }
}
fn emission(
    prog: &ElaboratedProgram,
    fit: &FitDecl,
    e: &Emission,
    params: &[AxesItem],
) -> Option<(Q, Vec<Q>)> {
    let mut env = Env::new();
    let ids: Vec<_> = (0..params.len() as u64).collect();
    for (p, &i) in params.iter().zip(&ids) {
        let s = super::forward::parse_unit_text(&p.unit)?;
        let poly = MPoly::var_pc(i, s.pc_pow).mul(&MPoly::lift(&Real::Exact(s.exact))?)?;
        env.values
            .insert(format!("{}[{}]", fit.parameter_name(), p.id), poly);
    }
    let ctx = Ctx::new(&prog.resolved, &prog.artifacts);
    let s = UnitScale::one();
    let result = Ev::root(&ctx, None, &s).eval(&e.expr, &env).ok()?;
    let role = &prog.resolved.roles.get(&e.role.dotted())?.ty;
    let unit = match role {
        Type::Unit(u) => unit_scale(u)?,
        _ => UnitScale::one(),
    };
    result
        .div(&MPoly::lift(&Real::int(1).scale_unit(&unit))?)?
        .affine_terms(&ids)
}

pub(crate) fn check_emissions(prog: &ElaboratedProgram) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for f in prog.resolved.fits.values() {
        let f = &f.decl;
        let Some(params) = parameters(prog, f) else {
            continue;
        };
        for e in f.emissions() {
            if emission(prog, f, e, params).is_none() {
                diags.push(Diagnostic::syntax_error(
                    Code::NonAffineEmission,
                    e.expr.span,
                    "emission is not an exact affine function of the fitted coordinates",
                    Code::NonAffineEmission.explanation(),
                ));
            }
        }
    }
    diags
}
