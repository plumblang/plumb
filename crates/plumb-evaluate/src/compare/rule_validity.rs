//! Certify input domains on the selected role plan before scoring or searching for a witness.

use super::*;
use plumb_syntax::elab::certifies_scalar_input;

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
    eval: impl Fn(&Ev<'_>, &Expr) -> EvalResult<Real>,
) -> Run<()> {
    let bindings = input_bindings(&ctx.program.resolved, compare, plan);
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
            check_role_domain(
                plan,
                &ev,
                role,
                &bindings,
                &mut checked_rules,
                &eval,
                &format!("`{}` row {index}", run.name),
            )?;
        }
    }
    Ok(())
}

pub(super) fn check_roles(
    ctx: &Ctx<'_>,
    compare: &ResolvedCompare,
    plan: &Plan<'_>,
    roles: &[String],
) -> Run<()> {
    let bindings = input_bindings(&ctx.program.resolved, compare, plan);
    let scale = UnitScale::one();
    let ev = Ev {
        plan: Some(plan),
        ..Ev::root(ctx, None, &scale)
    };
    let mut checked_rules = BTreeSet::new();
    for role in roles {
        check_role_domain(
            plan,
            &ev,
            role,
            &bindings,
            &mut checked_rules,
            &|ev, expr| ev.real(expr, &Env::new()),
            role,
        )?;
    }
    Ok(())
}

fn input_bindings<'p>(
    program: &ResolvedProgram,
    compare: &'p ResolvedCompare,
    plan: &Plan<'p>,
) -> BTreeMap<&'p str, Vec<&'p Expr>> {
    let mut bindings = BTreeMap::new();
    for judge in &compare.judges {
        if let Judge::At(list) = &judge.node {
            for b in list {
                bindings.insert(b.name.text.as_str(), b.value.exprs());
            }
        }
    }
    for (name, lo, hi) in crate::ledger::default_boxes(program, compare, plan) {
        bindings.insert(name, vec![lo, hi]);
    }
    bindings
}

fn check_role_domain<'p>(
    plan: &Plan<'p>,
    ev: &Ev<'_>,
    role: &str,
    bindings: &BTreeMap<&str, Vec<&Expr>>,
    checked_rules: &mut BTreeSet<&'p String>,
    eval: &impl Fn(&Ev<'_>, &Expr) -> EvalResult<Real>,
    location: &str,
) -> Run<()> {
    for owner in plan.closure_owners(&[role.to_owned()]) {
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
                    format!("rule `{}` on {location}: {why}", rule.name),
                )
            };
            let bound = guard
                .rule_input_bound()
                .ok_or_else(|| refuse("expected a bound on a declared rule input".into()))?;
            let input = bound.role;
            check_input_units(plan, ev, input, bindings).map_err(|err| refuse(err.to_string()))?;
            let value = |expr| {
                eval(ev, expr).map_err(|err| {
                    err.halt_with(|err| {
                        refuse(format!("cannot evaluate validity of `{input}`: {err}"))
                    })
                })
            };
            let why = match cmp3(bound.op, &value(bound.input)?, &value(bound.limit)?) {
                Some(true) => continue,
                Some(false) => "input is outside the required domain",
                None => "cannot certify the full input range",
            };
            let required = plumb_syntax::parser::input_bound_text(&bound);
            return Err(refuse(format!("{why} (`{required}`)")));
        }
    }
    Ok(())
}

pub(super) fn check_model_coordinate(
    ctx: &Ctx<'_>,
    compare: &ResolvedCompare,
    plan: &Plan<'_>,
    role: &str,
) -> Run<()> {
    let bindings = input_bindings(&ctx.program.resolved, compare, plan);
    check_scalar(ctx, plan, role, &bindings)
}

pub(super) fn check_scalar(
    ctx: &Ctx<'_>,
    plan: &Plan<'_>,
    role: &str,
    bindings: &BTreeMap<&str, Vec<&Expr>>,
) -> Run<()> {
    let scale = UnitScale::one();
    let ev = Ev {
        plan: Some(plan),
        ..Ev::root(ctx, None, &scale)
    };
    let refuse =
        |why: String| Halt::Blocked(RefusalReason::DomainViolation, Some(role.to_owned()), why);
    check_input_units(plan, &ev, role, bindings).map_err(|err| refuse(err.to_string()))?;
    check_role_domain(
        plan,
        &ev,
        role,
        bindings,
        &mut BTreeSet::new(),
        &|e, x| e.real(x, &Env::new()),
        &format!("model coordinate `{role}`"),
    )
}

/// The selector can use only a single physical role value certified across the comparison domain.
pub(super) fn model_coordinate(ctx: &Ctx<'_>, plan: &Plan<'_>, role: &str) -> Run<Real> {
    let value = scalar(ctx, plan, role)?;
    if value.parts().is_none() {
        return Err(Halt::Blocked(
            RefusalReason::DomainViolation,
            Some(role.to_owned()),
            format!(
                "model coordinate `{role}` has no certified fixed value over the full comparison domain"
            ),
        ));
    }
    Ok(value)
}

pub(super) fn scalar(ctx: &Ctx<'_>, plan: &Plan<'_>, role: &str) -> Run<Real> {
    let scale = UnitScale::one();
    let ev = Ev {
        plan: Some(plan),
        ..Ev::root(ctx, None, &scale)
    };
    let refuse =
        |why: String| Halt::Blocked(RefusalReason::DomainViolation, Some(role.to_owned()), why);
    let (owner, arm) = ev.role_arm(role).map_err(|err| err.halt_with(refuse))?;
    ev.call_arm::<V>(owner, arm, Vec::new())
        .and_then(V::into_real)
        .map_err(|err| err.halt_with(refuse))
}

fn check_input_units(
    plan: &Plan<'_>,
    ev: &Ev<'_>,
    input: &str,
    bindings: &BTreeMap<&str, Vec<&Expr>>,
) -> EvalResult<()> {
    let program = ev.cx.program;
    let producers = plan.closure_producers(&[input.to_owned()]);
    for producer in &producers {
        // Even a binder-free arm can call another arm at an untyped coordinate.
        if !producer.arm.binders.is_empty() {
            return Err(format!("cannot certify coordinate-dependent input `{input}`").into());
        }
        if !certifies_scalar_input(
            &program.resolved,
            &program.typed_tables,
            ev.arm_theory(producer.owner),
            &producer.arm.body,
        ) {
            return Err(format!("cannot certify the physical dimension of input `{input}`").into());
        }
    }
    for name in plan.parameters_read_by(producers.into_iter()) {
        if bindings.get(name).is_some_and(|exprs| {
            exprs
                .iter()
                .any(|e| !certifies_scalar_input(&program.resolved, &program.typed_tables, None, e))
        }) {
            return Err(format!(
                "parameter `{name}` supplies an uncertified dimension to input `{input}`"
            )
            .into());
        }
    }
    Ok(())
}
