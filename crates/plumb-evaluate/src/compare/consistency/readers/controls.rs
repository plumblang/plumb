use super::*;

/// Hard restrictions inherited by both theories survive a separate control fit.
/// The control optimum itself is never a restriction on parameter variation.
#[derive(Clone, Default)]
pub(super) struct Controls {
    pub(super) owners: BTreeSet<String>,
    bounds: BTreeMap<String, Vec<BindingValue>>,
    pub(super) unprojected: BTreeSet<String>,
}

impl Controls {
    pub(super) fn required(program: &ElaboratedProgram, candidate: &ResolvedTheory) -> Self {
        let p = &program.resolved;
        let mut controls = Self::default();
        for id in p.audit_obligation_scopes.keys() {
            if p.audit_comparisons.contains(id) {
                continue;
            }
            let Some(compare) = p.compares.get(id) else {
                continue;
            };
            let Some(control) = crate::roles::comparison_theory(p, compare) else {
                continue;
            };
            if control.name == candidate.name {
                continue;
            }
            let inherited = control
                .params
                .iter()
                .filter(|param| {
                    candidate
                        .params
                        .iter()
                        .any(|other| other.name.span == param.name.span)
                })
                .map(|param| param.name.text.as_str())
                .collect::<BTreeSet<_>>();
            if inherited.is_empty() {
                continue;
            }
            let mut bindings = compare
                .judges
                .iter()
                .flat_map(|j| match &j.node {
                    Judge::At(bs) => bs.as_slice(),
                    _ => &[],
                })
                .peekable();
            if bindings.peek().is_some() {
                let coordinates = crate::roles::compare_plan(p, Some(program), compare)
                    .and_then(Result::ok)
                    .map(|plan| plan.scalar_coordinates());
                for binding in bindings {
                    let name = &binding.name.text;
                    if !inherited.contains(name.as_str()) {
                        continue;
                    }
                    match &coordinates {
                        None => {
                            controls.unprojected.insert(name.clone());
                        }
                        Some(local) if local.contains(name.as_str()) => {}
                        Some(_) => controls
                            .bounds
                            .entry(name.clone())
                            .or_default()
                            .push(binding.value.clone()),
                    }
                }
            }
            if control.constraints.is_empty() {
                continue;
            }
            let reads = domain_parameters_read(p, control);
            if !reads.is_empty() && reads.is_subset(&inherited) {
                controls.owners.insert(control.name.clone());
            } else {
                // Eliminating a private control parameter can change the projection.
                controls.unprojected.extend(
                    reads
                        .intersection(&inherited)
                        .map(|name| (*name).to_owned()),
                );
            }
        }
        controls
    }

    pub(super) fn is_empty(&self) -> bool {
        self.owners.is_empty() && self.unprojected.is_empty() && self.bounds.is_empty()
    }

    pub(super) fn intersect(
        &self,
        ev: &Ev<'_>,
        name: &str,
        bound: BindingValue,
    ) -> Option<BindingValue> {
        let Some(bounds) = self.bounds.get(name) else {
            return Some(bound);
        };
        let endpoint = |a: Expr, b: Expr, lower: bool| {
            let d = ev
                .real(&a, &Env::new())
                .ok()?
                .sub(&ev.real(&b, &Env::new()).ok()?)
                .iv();
            if d.lo >= q_zero() {
                Some(if lower { a } else { b })
            } else if d.hi <= q_zero() {
                Some(if lower { b } else { a })
            } else {
                None
            }
        };
        let ends = |binding| match binding {
            BindingValue::Exact(x) => (x.clone(), x),
            BindingValue::Interval { lo, hi } => (lo, hi),
        };
        let (mut lo, mut hi) = ends(bound);
        for b in bounds {
            let (left, right) = ends(b.clone());
            lo = endpoint(lo, left, true)?;
            hi = endpoint(hi, right, false)?;
        }
        Some(BindingValue::Interval { lo, hi })
    }
}

impl Slice {
    pub(super) fn domains<'a>(
        &self,
        program: &'a ElaboratedProgram,
        theory: &'a ResolvedTheory,
    ) -> Vec<&'a ResolvedTheory> {
        std::iter::once(theory)
            .chain(
                self.controls
                    .iter()
                    .map(|name| &program.resolved.theories[name]),
            )
            .collect()
    }

    pub(super) fn admitted(
        &self,
        ctx: &Ctx<'_>,
        theory: &ResolvedTheory,
        values: &[Interval],
    ) -> Option<bool> {
        let mut result = self.params.domain_truth(ctx, Some(theory), values);
        for name in &self.controls {
            let control = &ctx.program.resolved.theories[name];
            if result == Some(false) {
                break;
            }
            match self.params.domain_truth(ctx, Some(control), values) {
                Some(true) => {}
                other => result = other,
            }
        }
        result
    }
}
