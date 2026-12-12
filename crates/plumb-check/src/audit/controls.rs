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
