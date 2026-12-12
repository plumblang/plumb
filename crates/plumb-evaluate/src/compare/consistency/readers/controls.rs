use super::*;

/// Hard restrictions inherited by both theories survive a separate control fit.
/// The control optimum itself is never a restriction on parameter variation.
#[derive(Clone, Default)]
pub(super) struct Controls {
    pub(super) owners: BTreeSet<String>,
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
            let Some(control) = p
                .compares
                .get(id)
                .and_then(|cmp| crate::roles::comparison_theory(p, cmp))
            else {
                continue;
            };
            if control.constraints.is_empty() || control.name == candidate.name {
                continue;
            }
            let reads = domain_parameters_read(p, control);
            let shared = control
                .params
                .iter()
                .filter(|param| {
                    reads.contains(param.name.text.as_str())
                        && candidate
                            .params
                            .iter()
                            .any(|other| other.name.span == param.name.span)
                })
                .map(|param| param.name.text.clone())
                .collect::<BTreeSet<_>>();
            if shared.is_empty() {
                continue;
            }
            if shared.len() == reads.len() {
                controls.owners.insert(control.name.clone());
            } else {
                // Eliminating a private control parameter can change the projection.
                controls.unprojected.extend(shared);
            }
        }
        controls
    }

    pub(super) fn is_empty(&self) -> bool {
        self.owners.is_empty() && self.unprojected.is_empty()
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
