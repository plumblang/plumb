//! Certify input domains on the selected role plan before scoring or searching for a witness.

use super::*;
use crate::syntax::elab::certifies_scalar_input;

pub(super) fn needed(plan: &Plan<'_>) -> bool {
    plan.owners()
        .iter()
        .any(|owner| matches!(owner, Owner::Reduction(rule) if !rule.valid_when.is_empty()))
}

pub(super) fn check(
    ctx: &Ctx<'_>,
    compare: &ResolvedCompare,
    runs: &[ObsRun],
    plan: &Plan<'_>,
    eval: impl Fn(&Ev<'_>, &Expr) -> Result<Real, String>,
) -> Run<()> {
    let mut bindings = BTreeMap::new();
    for judge in &compare.judges {
        if let Judge::At(list) = &judge.node {
            for b in list {
                bindings.insert(b.name.text.as_str(), b.value.exprs());
            }
        }
    }
    for (name, lo, hi) in crate::evaluate::ledger::default_boxes(compare, plan) {
        bindings.insert(name, vec![lo, hi]);
    }
    let mut checked_roles = BTreeSet::new();
    let mut checked_rules = BTreeSet::new();
    let scale = UnitScale::one();
    // A raw table cell would otherwise inherit the unit of the final observation.
    // Evaluate without an implicit row, so a scalar bound cannot certify that guess.
    let ev = Ev {
        plan: Some(plan),
        ..Ev::root(ctx, None, &scale)
    };
    for run in runs {
        for &index in &run.selected {
            let Some(role) = &run.rows[index].role else {
                continue;
            };
            if !checked_roles.insert(role) {
                continue;
            }
            for owner in plan.closure_owners(std::slice::from_ref(role)) {
                let Owner::Reduction(rule) = owner else {
                    continue;
                };
                if !checked_rules.insert(&rule.name) {
                    continue;
                }
                for guard in &rule.valid_when {
                    let refuse = |why: String| {
                        Halt::Blocked(
                            RefusalReason::DomainViolation,
                            Some(rule.name.clone()),
                            format!("rule `{}` on `{}` row {index}: {why}", rule.name, run.name),
                        )
                    };
                    let bound = guard.rule_input_bound().ok_or_else(|| {
                        refuse("expected a bound on a declared rule input".into())
                    })?;
                    let input = bound.role;
                    check_input_units(plan, &ev, input, &bindings).map_err(&refuse)?;
                    let value = |expr| {
                        eval(&ev, expr).map_err(|err| {
                            refuse(format!("cannot evaluate validity of `{input}`: {err}"))
                        })
                    };
                    let why = match cmp3(bound.op, &value(bound.input)?, &value(bound.limit)?) {
                        Some(true) => continue,
                        Some(false) => "input is outside the required domain",
                        None => "cannot certify the full input range",
                    };
                    let required = crate::syntax::parser::input_bound_text(&bound);
                    return Err(refuse(format!("{why} (`{required}`)")));
                }
            }
        }
    }
    Ok(())
}

fn check_input_units(
    plan: &Plan<'_>,
    ev: &Ev<'_>,
    input: &str,
    bindings: &BTreeMap<&str, Vec<&Expr>>,
) -> Result<(), String> {
    let producers = plan.closure_producers(&[input.to_owned()]);
    for producer in &producers {
        // Even a binder-free arm can call another arm at an untyped coordinate.
        if !producer.arm.binders.is_empty() {
            return Err(format!(
                "cannot certify coordinate-dependent input `{input}`"
            ));
        }
        if !certifies_scalar_input(
            &ev.cx.program.resolved,
            ev.arm_theory(producer.owner),
            &producer.arm.body,
        ) {
            return Err(format!(
                "cannot certify the physical dimension of input `{input}`"
            ));
        }
    }
    for name in plan.parameters_read_by(producers.into_iter()) {
        if bindings.get(name).is_some_and(|exprs| {
            exprs
                .iter()
                .any(|e| !certifies_scalar_input(&ev.cx.program.resolved, None, e))
        }) {
            return Err(format!(
                "parameter `{name}` supplies an uncertified dimension to input `{input}`"
            ));
        }
    }
    Ok(())
}
