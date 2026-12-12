use super::*;
use crate::graph::VALIDITY_LOCALS;
use crate::ledger::Helper;
use plumb_syntax::ast::{Coordinate, proposition_names};
use plumb_syntax::elab::canonical_prop;
use plumb_syntax::parser::type_text;
use plumb_syntax::resolve::Paths;

pub(super) struct Names<'a>(pub(super) &'a ResolvedProgram);

pub(super) struct Rows<'a>(pub(super) &'a Names<'a>, pub(super) &'a [RowCtx]);

impl Serialize for Rows<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.1.iter().map(|row| self.0.row(row)))
    }
}

impl Names<'_> {
    pub(super) fn symbol(&self, name: &str) -> SymbolId {
        if let Some(view) = name.strip_prefix("#fit-axes:") {
            let (module, original) = self.symbol(view);
            return (module, format!("#fit-axes:{original}"));
        }
        if let Some((fit, _, Some(view))) = self.0.fit_target(name) {
            let (module, original) = symbol_id(self.0, fit);
            return (module, format!("{original}.{view}"));
        }
        symbol_id(self.0, name)
    }

    fn key(&self, name: &str) -> String {
        let (module, symbol) = self.symbol(name);
        format!("{module}::{symbol}")
    }

    fn paths(&self, paths: &mut [Path]) {
        for path in paths {
            *path = Path::named(&self.key(&path.dotted()), path.span);
        }
    }

    pub(super) fn symbols(&self, paths: &[Path]) -> Vec<SymbolId> {
        paths.iter().map(|p| self.symbol(&p.dotted())).collect()
    }

    // Only rewrite resolved free references. A binder, column, string or raw row ID
    // can have the same spelling as an import. Spans locate nodes, never enter a digest.
    fn reference(&self, path: &mut Path, display: bool) {
        let key = |n: &str| {
            if display {
                self.symbol(n).1
            } else {
                self.key(n)
            }
        };
        let name = path.dotted();
        let key = if self.0.symbol_origins.contains_key(&name) || self.0.fit_target(&name).is_some()
        {
            key(&name)
        } else if let Some(obs) = name.strip_suffix(".chi2")
            && self.0.observables.contains_key(obs)
        {
            format!("{}.chi2", key(obs))
        } else if let [owner, member] = path.segments.as_slice()
            && self.0.symbol_origins.contains_key(&owner.text)
        {
            format!("{}.{}", key(&owner.text), member.text)
        } else {
            return;
        };
        *path = Path::named(&key, path.span);
    }

    fn rewrite(&self, expr: &mut Expr, locals: &[&str]) {
        self.map_expr(expr, locals, false);
    }

    fn map_expr(&self, expr: &mut Expr, locals: &[&str], display: bool) {
        let mut free = BTreeSet::new();
        free_names(expr, &mut locals.to_vec(), &mut |path, _| {
            free.insert(path.span);
        });
        Paths {
            key: "",
            f: &mut |_: &str, path: &mut Path| {
                if free.contains(&path.span) {
                    self.reference(path, display);
                }
            },
        }
        .expr(expr);
    }

    pub(super) fn expr(&self, expr: &Expr, locals: &[&str]) -> String {
        let mut expr = expr.clone();
        self.rewrite(&mut expr, locals);
        dump_expr(&expr)
    }

    fn prop<'a>(&self, prop: &'a Prop, mut locals: Vec<&'a str>) -> String {
        let mut free = BTreeSet::new();
        proposition_names(prop, &mut locals, None, &mut |path, _| {
            free.insert(path.span);
        });
        canonical_prop(prop, |path| {
            if free.contains(&path.span) {
                self.reference(path, false);
            }
        })
    }

    pub(super) fn stage(&self, stage: &Stage) -> String {
        let mut stage = stage.clone();
        match &mut stage {
            Stage::Value(e) => self.rewrite(e, &[]),
            Stage::Transform { var, body } => self.rewrite(body, &[&var.text]),
            Stage::Shared { nuisance, along } => {
                self.paths(std::slice::from_mut(nuisance));
                self.rewrite(along, &[]);
            }
            Stage::Bounded { name, bound, along } => {
                self.rewrite(bound, &["delta", &name.text]);
                self.rewrite(along, &[]);
            }
            Stage::Noise { model, assuming } => {
                self.rewrite(model, &[]);
                self.paths(assuming);
            }
            Stage::Select { mode, predicate } => self.rewrite(predicate, mode.predicate_locals()),
            Stage::Conditioned {
                requires,
                valid_when,
                ..
            } => {
                self.paths(requires);
                if let Some(e) = valid_when {
                    self.rewrite(e, &VALIDITY_LOCALS);
                }
            }
            Stage::Assuming(paths) | Stage::NoNoise(paths) | Stage::DerivedFrom(paths) => {
                self.paths(paths);
            }
            Stage::Supersedes { target, unless } => {
                self.paths(std::slice::from_mut(target));
                self.paths(unless);
            }
        }
        canonical_stage(&stage)
    }

    pub(super) fn ty(&self, ty: &Type) -> String {
        let mut ty = ty.clone();
        if let Type::Named { args, .. } = &mut ty {
            for arg in args {
                if let TypeArg::Name(path) = arg {
                    self.reference(path, false);
                }
            }
        }
        type_text(&ty)
    }

    pub(super) fn def(&self, def: &Def, theory: Option<&ResolvedTheory>) -> String {
        let mut d = def.clone();
        let mut locals = def
            .params
            .iter()
            .map(|p| p.name.text.as_str())
            .collect::<Vec<_>>();
        if let Some(t) = theory {
            locals.extend(t.defs.keys().map(String::as_str));
            locals.extend(t.params.iter().map(|p| p.name.text.as_str()));
        }
        for expr in d.guard.iter_mut().chain([&mut d.body]) {
            self.rewrite(expr, &locals);
        }
        if let Some(fixed) = &mut d.fixed {
            self.paths(std::slice::from_mut(&mut fixed.source));
            self.paths(std::slice::from_mut(&mut fixed.premise));
        }
        canonical_def(&d)
    }

    pub(super) fn helper(&self, helper: Helper<'_>) -> String {
        match helper {
            Helper::Assumption(a) => digest((
                "assumption",
                a.kind,
                &a.statement,
                a.discharge.as_ref().map(|d| {
                    (
                        self.prop(&d.states, Vec::new()),
                        d.claim.as_ref().map(|p| self.symbol(&p.dotted())),
                    )
                }),
            )),
            Helper::Bounded(b) => digest((
                "bounded",
                self.expr(&b.bound, &["delta", &b.name]),
                self.symbols(&b.assuming),
            )),
            Helper::Condition(c) => digest((
                "condition",
                c.params
                    .iter()
                    .map(|p| (&p.name.text, self.ty(&p.ty)))
                    .collect::<Vec<_>>(),
                self.prop(
                    &c.body,
                    c.params.iter().map(|p| p.name.text.as_str()).collect(),
                ),
            )),
            Helper::Convention(c) => digest((
                "convention",
                self.ty(&c.ty),
                self.expr(&c.value, &[]),
                &c.authority,
            )),
            Helper::Def(d) => digest(self.def(d, None)),
            Helper::Nuisance(n) => digest((
                "nuisance",
                self.ty(&n.ty),
                self.expr(&n.prior, &[]),
                self.symbols(&n.assuming),
            )),
            Helper::Table(t) => digest((
                "table",
                t.columns.iter().map(|c| &c.text).collect::<Vec<_>>(),
                t.rows
                    .iter()
                    .map(|r| {
                        (
                            &r.label.text,
                            r.cells
                                .iter()
                                .map(|e| self.expr(e, &[]))
                                .collect::<Vec<_>>(),
                        )
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    pub(super) fn coordinate<'a>(&self, c: &'a Coordinate) -> (&'a str, &'a str, SymbolId) {
        (&c.name.text, c.source_key(), self.symbol(&c.role.dotted()))
    }

    pub(super) fn role(&self, name: &str) -> Option<String> {
        let role = self.0.roles.get(name)?;
        Some(digest((
            self.ty(&role.ty),
            &role.doc,
            role.coordinates
                .iter()
                .map(|c| self.coordinate(c))
                .collect::<Vec<_>>(),
        )))
    }

    fn row<'a>(&self, row: &'a RowCtx) -> impl Serialize + use<'a> {
        let symbol = |key: &String| self.symbol(key);
        (
            row.axes.as_ref().map(symbol),
            row.index,
            &row.id,
            row.role.as_ref().map(symbol),
            row.coords
                .iter()
                .map(|c| {
                    (
                        &c.name,
                        c.role.as_ref().map(symbol),
                        &c.source,
                        &c.unit_scale,
                        &c.dim,
                        &c.value_si,
                    )
                })
                .collect::<Vec<_>>(),
        )
    }

    pub(super) fn factor(&self, f: &plumb_domain::Factor) -> String {
        let axes = f
            .axes
            .iter()
            .map(|a| (&a.id, self.symbol(&a.role), &a.unit))
            .collect::<Vec<_>>();
        let inputs = f
            .inputs
            .iter()
            .map(|(key, value)| {
                let key = match key.strip_prefix("input.").and_then(|k| k.rsplit_once('.')) {
                    Some((name, field)) => format!("input.{}.{field}", self.key(name)),
                    None => key.clone(),
                };
                (key, value)
            })
            .collect::<BTreeSet<_>>();
        // Generated descriptions of fit controls contain local names. Their typed
        // clauses travel in comparison_inputs.sha256. Keep authored premises verbatim.
        let premises = f
            .assumptions
            .assumptions
            .values()
            .map(|a| {
                let owner = a.introduced_by.as_deref().map(|n| self.symbol(n));
                if let Some(fit) = a
                    .introduced_by
                    .as_ref()
                    .filter(|n| self.0.fits.contains_key(*n))
                    && let Some(control) =
                        a.id.strip_prefix(fit.as_str())
                            .and_then(|id| id.strip_prefix("::"))
                {
                    let id = control
                        .strip_prefix("projected_by.")
                        .map(|n| format!("projected_by.{}", self.key(n)))
                        .unwrap_or_else(|| control.to_owned());
                    return digest((owner, id, a.kind, &a.discharged_by));
                }
                digest((
                    owner,
                    self.symbol(&a.id),
                    a.kind,
                    &a.statement,
                    &a.discharged_by,
                ))
            })
            .collect::<BTreeSet<_>>();
        digest((
            (self.symbol(&f.fit), &f.view, axes, &f.identity, inputs),
            (
                &f.mean,
                &f.fisher,
                &f.cov_stat,
                &f.chi2_min,
                f.dof,
                f.affine,
            ),
            (
                &f.nuisance_loadings,
                &f.bounded_responses,
                &f.residual_constrained_systematics,
                &f.included_nuisances,
            ),
            (
                &f.validity_domain,
                &f.omitted_validity_coordinates,
                &f.gaussianity_defect_bound,
            ),
            (&f.conditioning, premises),
        ))
    }
}

pub(crate) fn selection_predicate(p: &ResolvedProgram, mode: SelectMode, expr: &Expr) -> String {
    let mut expr = expr.clone();
    Names(p).map_expr(&mut expr, mode.predicate_locals(), true);
    plumb_syntax::parser::expr_text(&expr, 0)
}
