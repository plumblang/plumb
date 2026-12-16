//! Validate a design without reading the measurements to be scored.
use super::*;
use plumb_syntax::ast::{Correlation, ForecastClause, ForecastPlan, StrLit};
use plumb_syntax::span::Span;

#[derive(Serialize)]
pub struct Design {
    pub scope: String,
    pub role: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub minus: Option<String>,
    pub null: String,
    pub alternative: String,
    pub unit: String,
    pub release: String,
    pub datasets: BTreeSet<String>,
    pub selection: String,
    pub rows: Vec<Row>,
    pub constraints: BTreeMap<String, Constraint>,
    pub weight_check: &'static str,
    #[serde(serialize_with = "rational")]
    pub bias: Q,
    pub effects: BTreeMap<String, Effect>,
    pub correlation: Correlation,
    #[serde(serialize_with = "rational")]
    pub variance_factor: Q,
    #[serde(serialize_with = "rational")]
    pub sigma: Q,
    pub repeats: u32,
    #[serde(serialize_with = "rational")]
    pub size: Q,
    #[serde(serialize_with = "rational")]
    pub power: Q,
}

#[derive(Serialize)]
pub struct Row {
    pub label: String,
    #[serde(serialize_with = "rational")]
    pub weight: Q,
}

#[derive(Serialize)]
pub struct Constraint {
    pub coefficients: Vec<String>,
    pub target: String,
    pub multiplier: Option<String>,
}

#[derive(Serialize)]
pub struct Effect {
    #[serde(serialize_with = "rational")]
    pub bound: Q,
    pub responses: Vec<String>,
    #[serde(serialize_with = "rational")]
    pub loading: Q,
}

fn rational<S: serde::Serializer>(q: &Q, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&q_canonical(q))
}

struct Variance {
    value: Q,
    product: Option<Vec<Q>>,
}

fn variance(mode: &Correlation, rows: &[Row], span: Span) -> Result<Variance, (Span, String)> {
    let n = rows.len();
    let product: Vec<Q> = match mode {
        Correlation::Independent => rows.iter().map(|r| r.weight.clone()).collect(),
        Correlation::Arbitrary => {
            return Ok(Variance {
                value: rows.iter().map(|r| r.weight.abs()).sum::<Q>().pow(2),
                product: None,
            });
        }
        Correlation::Matrix(matrix) => {
            if matrix.len() != n || matrix.iter().any(|r| r.len() != n) {
                return Err((
                    span,
                    format!("expected a square {n} by {n} correlation matrix in row order"),
                ));
            }
            if n > 128 {
                return Err((
                    span,
                    "the exact correlation matrix check supports at most 128 rows".into(),
                ));
            }
            let c = matrix
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|v| number(v, span))
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()?;
            if (0..n).any(|i| c[i][i] != q_one()) || !fit::positive_semidefinite(&c) {
                return Err((span,"a correlation matrix must be symmetric, positive semidefinite and have unit diagonal".into()));
            }
            c.iter()
                .map(|row| row.iter().zip(rows).map(|(v, r)| v * &r.weight).sum::<Q>())
                .collect()
        }
    };
    Ok(Variance {
        value: product.iter().zip(rows).map(|(v, r)| v * &r.weight).sum(),
        product: Some(product),
    })
}

impl Variance {
    fn verify_weights(
        &self,
        constraints: &BTreeMap<String, Constraint>,
        rows: &[Row],
        span: Span,
    ) -> Result<&'static str, (Span, String)> {
        if constraints.is_empty() {
            return Ok("no_constraints");
        }
        let certify = constraints.values().any(|c| c.multiplier.is_some());
        let mut dual = vec![q_zero(); rows.len()];
        for (name, constraint) in constraints {
            if constraint.coefficients.len() != rows.len() {
                return Err((
                    span,
                    format!("constraint `{name}` needs one coefficient per row"),
                ));
            }
            let multiplier = match &constraint.multiplier {
                Some(x) => number(x, span)?,
                None if certify => {
                    return Err((
                        span,
                        format!("constraint `{name}` needs a multiplier. Supply all or none"),
                    ));
                }
                None => q_zero(),
            };
            let mut achieved = q_zero();
            for ((coefficient, row), value) in
                constraint.coefficients.iter().zip(rows).zip(&mut dual)
            {
                let a = number(coefficient, span)?;
                achieved += &a * &row.weight;
                *value += a * &multiplier;
            }
            if achieved != number(&constraint.target, span)? {
                return Err((
                    span,
                    format!(
                        "constraint `{name}` gives {}, expected {}",
                        q_canonical(&achieved),
                        constraint.target
                    ),
                ));
            }
        }
        if !certify {
            return Ok("feasible");
        }
        // A^T lambda = R c proves minimum variance on A c = b. With arbitrary
        // correlation it suffices to exhibit a subgradient of ||c||_1 instead.
        for (i, (v, row)) in dual.iter().zip(rows).enumerate() {
            let valid = match &self.product {
                Some(product) => *v == product[i],
                None if row.weight.is_zero() => v.abs() <= q_one(),
                None => *v == row.weight.signum(),
            };
            if !valid {
                return Err((
                    span,
                    format!(
                        "multipliers do not certify minimum variance at row `{}`",
                        row.label
                    ),
                ));
            }
        }
        Ok(if self.product.is_some() {
            "minimum_variance"
        } else {
            "minimum_worst_case_variance"
        })
    }
}

fn number(s: &str, span: Span) -> Result<Q, (Span, String)> {
    q_from_str(s).ok_or_else(|| (span, format!("invalid exact number `{s}`")))
}

fn label(s: &StrLit) -> Result<String, (Span, String)> {
    if s.value.trim() != s.value || s.value.is_empty() || s.value.contains(char::is_control) {
        return Err((
            s.span,
            "use nonempty text without surrounding whitespace or control characters".into(),
        ));
    }
    Ok(s.value.clone())
}

fn put<T>(slot: &mut Option<T>, v: T, span: Span, key: &str) -> Result<(), (Span, String)> {
    match slot.replace(v) {
        Some(_) => Err((span, format!("duplicate forecast clause `{key}`"))),
        None => Ok(()),
    }
}

impl Design {
    pub fn resolve(
        plan: &ForecastPlan,
        declared: &BTreeSet<String>,
    ) -> Result<Self, (Span, String)> {
        let (mut null, mut alternative, mut unit, mut sample, mut selection) =
            (None, None, None, None, None);
        let (mut bias, mut noise, mut test) = (None, None, None);
        let mut rows = vec![];
        let mut labels = BTreeSet::new();
        let mut effects = BTreeMap::new();
        let mut constraints = BTreeMap::new();
        let missing = |key: &str| (plan.role.span, format!("forecast requires `{key}`"));
        for c in &plan.clauses {
            let span = c.span;
            match &c.node {
                ForecastClause::Null(t) => put(&mut null, t.text.clone(), span, "null")?,
                ForecastClause::Alternative(t) => {
                    put(&mut alternative, t.text.clone(), span, "alternative")?
                }
                ForecastClause::Unit(u) => put(&mut unit, label(u)?, span, "unit")?,
                ForecastClause::Selection(s) => put(&mut selection, label(s)?, span, "selection")?,
                ForecastClause::Sample { release, datasets } => {
                    let mut families = BTreeSet::new();
                    for d in datasets {
                        if !declared.contains(&d.value) || !families.insert(d.value.clone()) {
                            return Err((
                                d.span,
                                format!("unknown or repeated sample dataset `{}`", d.value),
                            ));
                        }
                    }
                    put(&mut sample, (label(release)?, families), span, "sample")?;
                }
                ForecastClause::Row { label: id, weight } => {
                    let name = label(id)?;
                    if !labels.insert(name.clone()) {
                        return Err((id.span, format!("duplicate forecast row `{name}`")));
                    }
                    rows.push(Row {
                        label: name,
                        weight: number(weight, span)?,
                    });
                }
                ForecastClause::Constraint {
                    label: id,
                    coefficients,
                    target,
                    multiplier,
                } => {
                    let name = label(id)?;
                    let constraint = Constraint {
                        coefficients: coefficients.clone(),
                        target: target.clone(),
                        multiplier: multiplier.clone(),
                    };
                    if constraints.insert(name.clone(), constraint).is_some() {
                        return Err((span, format!("duplicate weight constraint `{name}`")));
                    }
                }
                ForecastClause::Bias(b) => {
                    let limit = number(b, span)?;
                    if limit.is_negative() {
                        return Err((span, "the per-row bias limit cannot be negative".into()));
                    }
                    put(&mut bias, limit, span, "bias")?;
                }
                ForecastClause::Effect {
                    label: id,
                    bound,
                    responses,
                } => {
                    let name = label(id)?;
                    let bound = number(bound, span)?;
                    if bound.is_negative() {
                        return Err((span, "an effect limit cannot be negative".into()));
                    }
                    if effects
                        .insert(name.clone(), (span, bound, responses))
                        .is_some()
                    {
                        return Err((span, format!("duplicate forecast effect `{name}`")));
                    }
                }
                ForecastClause::Gaussian {
                    correlation,
                    sigma,
                    repeats,
                } => {
                    let sigma = number(sigma, span)?;
                    let n = number(repeats, span)?;
                    let Some(repeats) = n.to_u32().filter(|n| *n > 0) else {
                        return Err((
                            span,
                            "repeats must be a positive integer within the 32-bit range".into(),
                        ));
                    };
                    if !n.is_integer() || !sigma.is_positive() {
                        return Err((
                            span,
                            "sigma must be positive and repeats a positive integer".into(),
                        ));
                    }
                    put(
                        &mut noise,
                        (correlation.clone(), sigma, repeats, span),
                        span,
                        "gaussian",
                    )?;
                }
                ForecastClause::Test { size, power } => {
                    let (a, p) = (number(size, span)?, number(power, span)?);
                    power::check_target(&a, &p).map_err(|e| (span, e))?;
                    put(&mut test, (a, p), span, "size")?;
                }
            }
        }
        let null = null.ok_or_else(|| missing("null"))?;
        let alternative = alternative.ok_or_else(|| missing("alternative"))?;
        if null == alternative {
            return Err((
                plan.role.span,
                "select two distinct forecast theories".into(),
            ));
        }
        if rows.iter().all(|r| r.weight.is_zero()) {
            return Err((
                plan.role.span,
                "a forecast needs at least one nonzero row weight".into(),
            ));
        }
        let role = plan.role.dotted();
        let minus = plan.minus.as_ref().map(Path::dotted);
        if let Some(other) = &minus
            && (role == *other
                || rows.len() != 2
                || !rows.iter().any(|r| r.label == role && r.weight == q_one())
                || !rows
                    .iter()
                    .any(|r| r.label == *other && r.weight == -q_one()))
        {
            return Err((
                plan.role.span,
                format!(
                    "a difference requires two distinct roles and exactly the rows `{role}` with weight 1 and `{other}` with weight -1"
                ),
            ));
        }
        let (release, datasets) = sample.ok_or_else(|| missing("sample"))?;
        let (correlation, sigma, repeats, span) = noise.ok_or_else(|| missing("gaussian"))?;
        let variance = variance(&correlation, &rows, span)?;
        let weight_check = variance.verify_weights(&constraints, &rows, plan.role.span)?;
        let (size, power) = test.ok_or_else(|| missing("size"))?;
        let mut resolved = BTreeMap::new();
        for (name, (span, bound, v)) in effects {
            if v.len() != rows.len() {
                return Err((
                    span,
                    format!("effect `{name}` needs one loading per forecast row"),
                ));
            }
            let mut loading = q_zero();
            for (s, row) in v.iter().zip(&rows) {
                loading += number(s, span)? * &row.weight;
            }
            resolved.insert(
                name,
                Effect {
                    bound,
                    responses: v.clone(),
                    loading,
                },
            );
        }
        Ok(Self {
            scope: plan.scope.dotted(),
            role,
            minus,
            null,
            alternative,
            unit: unit.ok_or_else(|| missing("unit"))?,
            release,
            datasets,
            selection: selection.ok_or_else(|| missing("selection"))?,
            rows,
            constraints,
            weight_check,
            bias: bias.ok_or_else(|| missing("bias"))?,
            effects: resolved,
            correlation,
            variance_factor: variance.value,
            sigma,
            repeats,
            size,
            power,
        })
    }

    pub fn magnitude(&self) -> Q {
        self.rows.iter().map(|r| r.weight.abs()).sum()
    }

    pub fn allowance(&self) -> Q {
        &self.bias * self.magnitude()
            + self
                .effects
                .values()
                .map(|e| &e.bound * e.loading.abs())
                .sum::<Q>()
    }
}
