//! Exact dependence on one model's parameters, in the declared input and output units.
use super::*;

#[derive(Debug, Clone, Serialize)]
pub struct Affine {
    #[serde(serialize_with = "rational")]
    pub intercept: Q,
    pub coefficients: BTreeMap<String, Loading>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Loading {
    #[serde(serialize_with = "rational")]
    pub coefficient: Q,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub component_loadings: Option<[String; 2]>,
}

fn rational<S: serde::Serializer>(value: &Q, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&q_canonical(value))
}

impl Affine {
    pub(super) fn read(
        program: &ElaboratedProgram,
        plan: &Plan<'_>,
        role: &str,
        scale: &UnitScale,
    ) -> Option<Self> {
        let theory = plan.theory?;
        if theory.params.is_empty() {
            return None;
        }
        let ctx = Ctx::new(program);
        let mut globals = Env::new();
        let mut ids = Vec::new();
        for param in &theory.params {
            let (_, unit) = consistency::declared_unit(&program.resolved.units, &param.ty)?;
            let id = ctx.fresh_var();
            ids.push(id);
            let value = MPoly::var(id).mul(&MPoly::lift(&Real::unit(&unit))?)?;
            globals.insert(param.name.text.clone(), value);
        }
        let one = UnitScale::one();
        let root = Ev {
            plan: Some(plan),
            ..Ev::root(&ctx, None, &one)
        };
        let (owner, arm) = root.role_arm(role).ok()?;
        if !arm.binders.is_empty() {
            return None;
        }
        let ev = Ev {
            owner: Some(owner),
            theory: root.arm_theory(owner),
            ..root
        };
        let graph = consistency::GraphEval::new(ev, Some(theory), &globals);
        let poly = graph
            .eval(&arm.body, &Env::new())
            .ok()?
            .div(&MPoly::lift(&Real::unit(scale))?)?;
        if poly.pi_pow().is_some_and(|power| power != 0) {
            return None;
        }
        let (intercept, weights) = poly.affine_terms(&ids)?;
        let coefficients = theory
            .params
            .iter()
            .zip(weights)
            .filter(|(_, w)| !w.is_zero())
            .map(|(p, coefficient)| {
                (
                    p.name.text.clone(),
                    Loading {
                        coefficient,
                        component_loadings: None,
                    },
                )
            })
            .collect();
        Some(Self {
            intercept,
            coefficients,
        })
    }

    pub(super) fn difference(&self, other: &Self) -> Self {
        let mut coefficients = BTreeMap::new();
        for key in self
            .coefficients
            .keys()
            .chain(other.coefficients.keys())
            .collect::<BTreeSet<_>>()
        {
            let weight = |a: &Self| {
                a.coefficients
                    .get(key)
                    .map_or_else(q_zero, |v| v.coefficient.clone())
            };
            let (left, right) = (weight(self), weight(other));
            coefficients.insert(
                key.clone(),
                Loading {
                    component_loadings: Some([q_canonical(&left), q_canonical(&right)]),
                    coefficient: left - right,
                },
            );
        }
        Self {
            intercept: &self.intercept - &other.intercept,
            coefficients,
        }
    }

    fn range(&self, parameters: &BTreeMap<String, Parameter>) -> Result<Interval, String> {
        let mut result = Interval::point(self.intercept.clone());
        for (name, term) in &self.coefficients {
            let (lo, hi) = parameters
                .get(name)
                .and_then(|p| p.outer.rationals())
                .ok_or_else(|| format!("no parameter bounds for `{name}`"))?;
            result =
                result.add(&Interval::new(lo, hi).mul(&Interval::point(term.coefficient.clone())));
        }
        Ok(result)
    }
}

pub(super) fn tighten(
    outer: Interval,
    affine: &Option<Affine>,
    parameters: &BTreeMap<String, Parameter>,
) -> Result<Interval, String> {
    let Some(form) = affine else { return Ok(outer) };
    let exact = form.range(parameters)?;
    if exact.lo < outer.lo || exact.hi > outer.hi {
        return Err("the affine forecast is inconsistent with its interval enclosure".into());
    }
    Ok(exact)
}
