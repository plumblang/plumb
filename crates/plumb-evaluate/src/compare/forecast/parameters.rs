use super::*;

type Values = BTreeMap<String, Real>;

pub(super) struct Parameters {
    pub outer: Values,
    pub points: Vec<(Values, BTreeMap<String, String>)>,
    pub report: BTreeMap<String, Parameter>,
}

impl Parameters {
    pub fn read(
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        audit: &AuditSummary,
        findings: &BTreeMap<String, Finding>,
    ) -> Result<Self, String> {
        let mut outer = Values::new();
        let mut exact = Values::new();
        let mut report = BTreeMap::new();
        let mut values = BTreeMap::new();
        let mut endpoints = vec![];
        let ctx = Ctx::new(program);
        let one = UnitScale::one();
        let ev = Ev::root(&ctx, None, &one);
        let domain = &audit.tested_domain;
        // A joint witness can differ from every separate optimum.
        let witness = domain
            .witness_obligation
            .as_ref()
            .and_then(|id| findings.get(id));
        for param in &theory.params {
            let name = &param.name.text;
            let (unit, scale) = consistency::declared_unit(&program.resolved.units, &param.ty)
                .ok_or_else(|| format!("unsupported parameter type on `{name}`"))?;
            let (lo, hi) = param
                .bounds
                .as_ref()
                .ok_or_else(|| format!("`{name}` needs a finite parameter box"))?;
            let eval = |e| {
                ev.real(e, &Env::new())
                    .map_err(|e| e.to_string())?
                    .unscale_unit(&scale)
                    .ok_or_else(|| format!("invalid unit on `{name}`"))
            };
            let (a, b) = (eval(lo)?, eval(hi)?);
            if a.lo() > b.hi() {
                return Err(format!("unordered box for `{name}`"));
            }
            let mut range = Interval::new(a.lo(), b.hi());
            let mut narrowed_by = None;
            let measure = |key: &str| {
                let f = witness?;
                let id = format!("{key}.{name}");
                (f.measures.get(&format!("{id}.unit"))?.as_str()? == unit)
                    .then(|| f.measures.get(&id))
                    .flatten()
            };
            if domain.profiled.contains_key(name)
                && let Some((low, high)) = measure("param")
                    .and_then(Measure::as_interval)
                    .and_then(IntervalBound::rationals)
            {
                let next = range
                    .intersection(&Interval::new(low, high))
                    .ok_or_else(|| format!("empty support for `{name}`"))?;
                if next != range {
                    narrowed_by = domain.witness_obligation.clone();
                }
                range = next;
            }
            let point = measure("witness")
                .and_then(Measure::as_rational)
                .or_else(|| {
                    if range.is_point()
                        || domain.unprobed.contains(name)
                        || (!domain.profiled.contains_key(name)
                            && domain.whole_box.contains_key(name))
                    {
                        Some(range.midpoint())
                    } else {
                        None
                    }
                });
            if let Some(q) = point
                && q >= a.hi()
                && q <= b.lo()
                && q >= range.lo
                && q <= range.hi
            {
                values.insert(name.clone(), q_canonical(&q));
                exact.insert(name.clone(), Real::Exact(q).scale_unit(&scale));
            }
            // Never move a coordinate fitted by the old observations.
            if domain.unprobed.contains(name)
                && !range.is_point()
                && !domain.profiled.contains_key(name)
            {
                for q in [&range.lo, &range.hi] {
                    if *q >= a.hi() && *q <= b.lo() {
                        endpoints.push((
                            name.clone(),
                            Real::Exact(q.clone()).scale_unit(&scale),
                            q_canonical(q),
                        ));
                    }
                }
            }
            report.insert(
                name.clone(),
                Parameter {
                    unit,
                    outer: IntervalBound::exact(&range.lo, &range.hi),
                    narrowed_by,
                },
            );
            outer.insert(name.clone(), Real::from_interval(range).scale_unit(&scale));
        }
        let mut points = Vec::new();
        if outer.len() == exact.len() {
            points.push((exact.clone(), values.clone()));
            for (name, q, value) in endpoints.into_iter().take(32) {
                let mut at = exact.clone();
                at.insert(name.clone(), q);
                let mut assignment = values.clone();
                assignment.insert(name, value);
                points.push((at, assignment));
            }
        }
        Ok(Self {
            outer,
            points,
            report,
        })
    }
}
