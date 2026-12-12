use super::*;
use plumb_syntax::ast::{Param, Type};

fn witness_argument(symbols: &UnitSymbols, param: &Param, finding: &Finding) -> Option<Expr> {
    let key = format!("witness.{}", param.name.text);
    let value = finding.measures.get(&key)?.as_rational()?;
    let unit = finding.measures.get(&format!("{key}.unit"))?.as_str()?;
    if unit != plumb_syntax::parser::type_text(&param.ty) {
        return None;
    }
    let text = match &param.ty {
        Type::Named { name, .. } if name.text == "Dimensionless" => q_canonical(&value),
        Type::Unit(_) => format!("({}) * (1 {unit})", q_canonical(&value)),
        _ => return None,
    };
    let (expr, errors) = symbols.parse_complete_expr(&SourceFile::new("control", text));
    errors.is_empty().then_some(expr)
}

impl Audit<'_> {
    // When the actual control fit used the exact inherited fix, this axis has
    // already been reconciled. Keep all other dependencies, including shared data.
    pub(super) fn reconcile_fixes(
        &self,
        program: &ElaboratedProgram,
        findings: &BTreeMap<String, Finding>,
        inputs: &mut BTreeMap<String, CheckInputs>,
    ) {
        let p = &program.resolved;
        if self.mode != AuditMode::Search
            || self.fixed.is_none()
            || p.audit_comparisons.is_empty()
            || inputs.is_empty()
        {
            return;
        }
        let symbols = UnitSymbols::from_units(&p.units);
        let mut fixed = BTreeMap::new();
        if !self
            .parse_inputs(&symbols, &mut BTreeMap::new(), &mut fixed)
            .is_empty()
        {
            return;
        }
        let candidate = &p.theories[self.theory];
        for (id, inputs) in inputs {
            if p.audit_comparisons.contains(id) {
                continue;
            }
            let finding = &findings[id];
            if finding.disposition.class_key() != "compared" {
                continue;
            }
            let Some(control) = comparison_theory(p, &p.compares[id]) else {
                continue;
            };
            for param in &candidate.params {
                let name = &param.name.text;
                let span = param.name.span;
                if let Some(value) = fixed.get(name)
                    && let Some(shared) =
                        control.params.iter().find(|other| other.name.span == span)
                    && let Some(actual) = witness_argument(&symbols, shared, finding)
                    && plumb_evaluate::consistency::same_parameter_value(
                        program, candidate, name, value, actual,
                    )
                {
                    inputs.parameters.remove(&span);
                    inputs.variable_parameters.remove(&span);
                    inputs.constrained_parameters.remove(&span);
                }
            }
        }
    }
}

impl Audit<'_> {
    // For a degenerate control fit, the candidate may supply a second optimum.
    // Re-run the unmodified control with that seed and require identical evidence
    // except for the coordinates of the verified optimum.
    pub(super) fn tied_control_witness(
        &self,
        program: &ElaboratedProgram,
        blocks: &[&ResolvedCompare],
        named: &BTreeMap<String, CheckInputs>,
        findings: &BTreeMap<String, Finding>,
        memo: &ComparisonMemo,
        factors: &Factors,
    ) -> Option<Finding> {
        let [block] = blocks else { return None };
        let p = &program.resolved;
        if named.len() != 1
            || !p.audit_comparisons.contains(&block.name)
            || !self.search_block(program, block)
        {
            return None;
        }
        let id = named.keys().next()?;
        let source = findings.get(id)?;
        let trial = findings.get(&block.name)?;
        let cmp = p.compares.get(id)?;
        if p.audit_comparisons.contains(id)
            || cmp.method.name.text != "consistency_graph"
            || source.disposition.class_key() != "compared"
            || trial.disposition.class_key() != "compared"
            || source.measures.get("chi2")? != "0"
            || cmp
                .judges
                .iter()
                .any(|j| matches!(j.node, Judge::Witness(_)))
            || !scalar_coordinates(program, cmp)?.is_empty()
        {
            return None;
        }
        let control = comparison_theory(p, cmp)?;
        let symbols = UnitSymbols::from_units(&p.units);
        let mut bindings = Vec::new();
        let mut expected = source.clone();
        let candidate = &p.theories[self.theory];
        for param in &control.params {
            let key = format!("witness.{}", param.name.text);
            if !source.measures.contains_key(&key) {
                continue;
            }
            let point = if candidate
                .params
                .iter()
                .any(|other| other.name.span == param.name.span)
            {
                expected
                    .measures
                    .insert(key.clone(), trial.measures.get(&key)?.clone());
                trial
            } else {
                source
            };
            bindings.push(Binding {
                name: param.name.clone(),
                value: BindingValue::Exact(witness_argument(&symbols, param, point)?),
            });
        }
        if *source == expected {
            return None;
        }
        let mut check = cmp.clone();
        check.judges.push(Spanned {
            node: Judge::Witness(bindings),
            span: cmp.span,
        });
        let mut verified = crate::evaluate_with_discharged_premises(
            program,
            &check,
            findings,
            &ComparisonMemo::new(memo.certificates),
            factors,
        );
        verified.observed = cmp
            .observed
            .iter()
            .map(|o| audit_observation(program, o))
            .collect();
        (verified == expected).then_some(verified)
    }

    // The control's optimizer is only a proposal for the candidate. Verify it
    // under the original box and cut, and retain both separate optima.
    pub(super) fn reconcile_control(
        &self,
        program: &ElaboratedProgram,
        blocks: &[&ResolvedCompare],
        candidate: &CheckInputs,
        named: &mut BTreeMap<String, CheckInputs>,
        findings: &BTreeMap<String, Finding>,
        certify: impl FnOnce(&ResolvedCompare) -> Finding,
    ) -> Option<Finding> {
        let p = &program.resolved;
        let [block] = blocks else { return None };
        if named.len() != 1
            || !p.audit_comparisons.contains(&block.name)
            || !self.search_block(program, block)
            || findings[&block.name].disposition.class_key() != "compared"
        {
            return None;
        }
        let (id, inputs) = named.iter_mut().next()?;
        let source = &findings[id];
        if p.audit_comparisons.contains(id) || source.disposition.class_key() != "compared" {
            return None;
        }
        let axes: BTreeSet<_> = inputs
            .variable_parameters
            .intersection(&candidate.variable_parameters)
            .copied()
            .collect();
        if axes.is_empty() {
            return None;
        }
        let mut independent = inputs.clone();
        independent.parameters.retain(|axis| !axes.contains(axis));
        independent
            .variable_parameters
            .retain(|axis| !axes.contains(axis));
        independent
            .constrained_parameters
            .retain(|axis| !axes.contains(axis));
        if independent.overlaps(program, candidate)
            || self.control_restricts_domain(program, id, &independent)
        {
            return None;
        }
        let control = comparison_theory(p, p.compares.get(id)?)?;
        let symbols = UnitSymbols::from_units(&p.units);
        let mut proposal = (*block).clone();
        let mut bindings = Vec::new();
        let mut required = BTreeSet::new();
        for param in &p.theories[self.theory].params {
            let span = param.name.span;
            let value = if axes.contains(&span) {
                let inherited = control
                    .params
                    .iter()
                    .find(|other| other.name.span == span)?;
                required.insert(format!("witness.{}", param.name.text));
                witness_argument(&symbols, inherited, source)?
            } else if let Some(value) = witness_argument(&symbols, param, &findings[&block.name]) {
                value
            } else {
                continue;
            };
            bindings.push(Binding {
                name: param.name.clone(),
                value: BindingValue::Exact(value),
            });
        }
        if required.len() != axes.len() {
            return None;
        }
        proposal
            .judges
            .retain(|j| !matches!(j.node, Judge::Witness(_)));
        proposal.judges.push(Spanned {
            node: Judge::Witness(bindings),
            span: block.span,
        });
        let mut joint = certify(&proposal);
        if joint.disposition.class_key() != "compared"
            || required.iter().any(|key| !joint.measures.contains_key(key))
            || !self.matches_control_points(p, &joint, findings)
        {
            return None;
        }
        *inputs = independent;
        joint
            .measures
            .insert("joint.control".into(), id.as_str().into());
        Some(joint)
    }
}
