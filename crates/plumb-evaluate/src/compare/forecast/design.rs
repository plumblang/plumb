//! Validate a design without reading the measurements to be scored.
use super::*;
use plumb_syntax::ast::{Correlation, ForecastClause, ForecastPlan, StrLit};
use plumb_syntax::span::Span;

#[derive(Serialize)]
pub struct Design {
    pub scope: String,
    pub role: String,
    pub null: String,
    pub alternative: String,
    pub unit: String,
    pub release: String,
    pub datasets: BTreeSet<String>,
    pub selection: String,
    pub rows: Vec<Row>,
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

fn variance(mode: &Correlation, rows: &[Row], span: Span) -> Result<Q, (Span, String)> {
    let n = rows.len();
    match mode {
        Correlation::Independent => Ok(rows.iter().map(|r| &r.weight * &r.weight).sum()),
        Correlation::Arbitrary => Ok(rows.iter().map(|r| r.weight.abs()).sum::<Q>().pow(2)),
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
            Ok(c.iter()
                .zip(rows)
                .map(|(row, left)| {
                    &left.weight * row.iter().zip(rows).map(|(v, r)| v * &r.weight).sum::<Q>()
                })
                .sum())
        }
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
                    if !a.is_positive() || a >= q_rat(1, 2) || p <= q_rat(1, 2) || p >= q_one() {
                        return Err((
                            span,
                            "a one-sided design requires 0 < size < 1/2 and 1/2 < power < 1".into(),
                        ));
                    }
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
        let (release, datasets) = sample.ok_or_else(|| missing("sample"))?;
        let (correlation, sigma, repeats, span) = noise.ok_or_else(|| missing("gaussian"))?;
        let variance_factor = variance(&correlation, &rows, span)?;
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
            role: plan.role.dotted(),
            null,
            alternative,
            unit: unit.ok_or_else(|| missing("unit"))?,
            release,
            datasets,
            selection: selection.ok_or_else(|| missing("selection"))?,
            rows,
            bias: bias.ok_or_else(|| missing("bias"))?,
            effects: resolved,
            correlation,
            variance_factor,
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
