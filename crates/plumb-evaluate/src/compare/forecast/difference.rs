//! Predict two scalar readings at the same parameter assignment. Subtract
//! loadings before taking absolute values, including at a feasible witness.
use super::*;

pub fn predict_difference(
    program: &ElaboratedProgram,
    name: &str,
    roles: [&str; 2],
    audit: &AuditSummary,
    findings: &BTreeMap<String, Finding>,
) -> Result<Prediction, String> {
    let a = predict(program, name, roles[0], audit, findings)?;
    let b = predict(program, name, roles[1], audit, findings)?;
    difference(&a, &b)
}

pub(super) fn difference(a: &Prediction, b: &Prediction) -> Result<Prediction, String> {
    if a.role == b.role {
        return Err("select two distinct roles for a difference".into());
    }
    if a.unit != b.unit {
        return Err(format!(
            "a difference needs identical declared units, found `{}` and `{}`",
            a.unit, b.unit
        ));
    }
    if a.theory != b.theory
        || a.parameters != b.parameters
        || a.witness_obligation != b.witness_obligation
    {
        return Err("a difference requires one surviving theory and parameter domain".into());
    }
    let mut route = a.route.clone();
    for (role, producer) in &b.route {
        if route
            .insert(role.clone(), producer.clone())
            .is_some_and(|p| p != *producer)
        {
            return Err(format!(
                "the two readings use different producers for `{role}`"
            ));
        }
    }

    let mut biases = BTreeMap::new();
    for key in a
        .biases
        .keys()
        .chain(b.biases.keys())
        .collect::<BTreeSet<_>>()
    {
        let left = a.biases.get(key);
        let right = b.biases.get(key);
        if let (Some(x), Some(y)) = (left, right)
            && (x.outer != y.outer || x.inner != y.inner || x.strict != y.strict)
        {
            return Err(format!("inconsistent bounds on `{key}`"));
        }
        let x = left.map_or_else(q_zero, |v| v.weight.clone());
        let y = right.map_or_else(q_zero, |v| v.weight.clone());
        let mut bias = left.or(right).expect("key in at least one reading").clone();
        bias.component_loadings = Some([q_canonical(&x), q_canonical(&y)]);
        bias.weight = x - y;
        bias.coefficient = q_canonical(&bias.weight);
        bias.used_in_audit =
            left.is_some_and(|v| v.used_in_audit) || right.is_some_and(|v| v.used_in_audit);
        biases.insert(key.clone(), bias);
    }

    let (alo, ahi) = a.nominal.rationals().ok_or("invalid first prediction")?;
    let (blo, bhi) = b.nominal.rationals().ok_or("invalid second prediction")?;
    let affine = a
        .affine
        .as_ref()
        .zip(b.affine.as_ref())
        .map(|(x, y)| x.difference(y));
    let nominal = affine::tighten(Interval::new(alo - bhi, ahi - blo), &affine, &a.parameters)?;
    let (lo, hi) = (nominal.lo, nominal.hi);
    let radius: Q = biases.values().map(|b| b.weight.abs() * &b.outer).sum();
    let mut points = Vec::new();
    for left in &a.points {
        let Some(right) = b.points.iter().find(|r| r.parameters == left.parameters) else {
            continue;
        };
        let x = left.enclosure().ok_or("invalid first witness")?;
        let y = right.enclosure().ok_or("invalid second witness")?;
        let value = x.sub(&y);
        points.push(Point {
            parameters: left.parameters.clone(),
            value: if value.is_point() {
                q_canonical(&value.lo).into()
            } else {
                IntervalBound::exact(&value.lo, &value.hi).into()
            },
        });
    }
    Ok(Prediction {
        theory: a.theory.clone(),
        role: format!("{} - {}", a.role, b.role),
        unit: a.unit.clone(),
        parameters: a.parameters.clone(),
        witness_obligation: a.witness_obligation.clone(),
        route,
        premises: a.premises.union(&b.premises).cloned().collect(),
        inputs: a.inputs.union(&b.inputs).cloned().collect(),
        nominal: IntervalBound::exact(&lo, &hi),
        affine,
        biases,
        outer: IntervalBound::exact(&(lo - &radius), &(hi + &radius)),
        points,
    })
}
