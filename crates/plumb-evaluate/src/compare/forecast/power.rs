//! One-sided Gaussian test on a preselected linear statistic.
use super::design::Design;
use super::*;

#[derive(Serialize)]
pub struct Power {
    pub comparison: Comparison,
    pub adjusted: BTreeMap<String, IntervalBound>,
    pub prediction_regions: BTreeMap<String, IntervalBound>,
    pub per_model_allowance: String,
    pub row_bias_limits: Option<RowBiasLimits>,
    pub absolute_weight_sum: String,
    pub signed_weight_sum: String,
    pub standard_error_upper: String,
    pub size_quantile: IntervalBound,
    pub power_quantile: IntervalBound,
    pub verdict: &'static str,
    pub test: Option<Test>,
}

#[derive(Serialize)]
pub struct RowBiasLimits {
    pub contact: String,
    pub sufficient: Option<String>,
    pub inclusive: bool,
}

#[derive(Serialize)]
pub struct Test {
    pub reject_null_if: &'static str,
    pub threshold: String,
    pub sufficient_sigma: Option<String>,
    pub sufficient_repeats: String,
    pub minimum_repeats_for_envelopes: Option<String>,
    pub power_lower: String,
}

fn expand(model: &Prediction, design: &Design) -> Result<Prediction, String> {
    if design.unit != model.unit {
        return Err(format!(
            "forecast unit `{}` does not match the declared role unit `{}`",
            design.unit, model.unit
        ));
    }
    let mut result = model.clone();
    let mut add = |name: String, weight: Q, bound: &Q| {
        result.biases.insert(
            name,
            Bias {
                coefficient: q_canonical(&weight),
                component_loadings: None,
                bound: q_canonical(bound),
                weight,
                inner: bound.clone(),
                outer: bound.clone(),
                strict: false,
                used_in_audit: false,
            },
        );
    };
    if !design.bias.is_zero() {
        for row in &design.rows {
            add(
                format!("row:{}", row.label),
                row.weight.clone(),
                &design.bias,
            );
        }
    }
    for (key, e) in &design.effects {
        add(format!("effect:{key}"), e.loading.clone(), &e.bound);
    }
    let (a, b) = endpoints(&model.outer)?;
    let width = design.allowance();
    result.outer = IntervalBound::exact(&(a - &width), &(b + &width));
    Ok(result)
}

fn endpoints(range: &IntervalBound) -> Result<(Q, Q), String> {
    range
        .rationals()
        .ok_or_else(|| "invalid prediction enclosure".into())
}

// For p < 1/2, z(1-p)^2 is the upper 2p critical value of chi-square with one degree of freedom.
fn quantile(tail: &Q) -> Result<Interval, String> {
    chi_square::critical(1, &(q_int(2) * tail))
        .and_then(|x| x.sqrt())
        .ok_or_else(|| "could not enclose a normal quantile at this probability".into())
}

pub(super) fn check_target(size: &Q, power: &Q) -> Result<(), String> {
    let half = q_rat(1, 2);
    if !size.is_positive() || size >= &half || power <= &half || power >= &q_one() {
        return Err("a one-sided design requires 0 < size < 1/2 and 1/2 < power < 1".into());
    }
    Ok(())
}

#[derive(Serialize)]
pub struct GaussianTarget {
    pub size: String,
    pub power: String,
    pub size_quantile: IntervalBound,
    pub power_quantile: IntervalBound,
    #[serde(skip)]
    pub(super) factor_upper: Q,
}

impl GaussianTarget {
    pub fn parse(size: &str, power: &str) -> Result<Self, String> {
        let a = q_from_str(size).ok_or("expected an exact size")?;
        let p = q_from_str(power).ok_or("expected an exact power")?;
        check_target(&a, &p)?;
        let z = quantile(&a)?;
        let zp = quantile(&(q_one() - &p))?;
        Ok(Self {
            size: q_canonical(&a),
            power: q_canonical(&p),
            size_quantile: IntervalBound::exact(&z.lo, &z.hi),
            power_quantile: IntervalBound::exact(&zp.lo, &zp.hi),
            factor_upper: z.hi + zp.hi,
        })
    }
}

fn minimum(x: Q) -> String {
    x.ceil().to_integer().max(BigInt::one()).to_string()
}

fn lower_power(distance: Q, se: &Q) -> Q {
    if !distance.is_positive() {
        return q_zero();
    }
    if se.is_zero() {
        return q_one();
    }
    let x = (distance / se).pow(2) / q_int(2);
    // A smaller argument still gives a rigorous lower bound and limits tail work.
    chi_square::survival(1, &x.min(q_int(100))).map_or(q_rat(1, 2), |iv| q_one() - iv.hi / q_int(2))
}

impl Design {
    pub fn assess(&self, models: &BTreeMap<String, Prediction>) -> Result<Power, String> {
        let get = |name: &str| {
            expand(
                models
                    .get(name)
                    .ok_or_else(|| format!("no accepted prediction for `{name}`"))?,
                self,
            )
        };
        let null = get(&self.null)?;
        let alternative = get(&self.alternative)?;
        let comparison = compare(&null, &alternative);
        let z = quantile(&self.size)?;
        let power = quantile(&(q_one() - &self.power))?;
        let variance = Interval::point(&self.variance_factor / q_int(i128::from(self.repeats)));
        let factor = variance.sqrt().ok_or("negative forecast variance")?;
        let se = &self.sigma * &factor.hi;
        let z_hi = &z.hi + &power.hi;
        let (a, b) = endpoints(&null.outer)?;
        let (c, d) = endpoints(&alternative.outer)?;
        // Undo only the per-row box under both models. Keep all other effects fixed.
        let rate = q_int(2) * self.magnitude();
        let room = (&c - &b).max(&a - &d) + &rate * &self.bias;
        let row_bias_limits = room.is_positive().then(|| {
            let available = &room - &z_hi * &se;
            RowBiasLimits {
                contact: q_canonical(&(&room / &rate)),
                sufficient: (!available.is_negative()).then(|| q_canonical(&(available / &rate))),
                inclusive: !se.is_zero(),
            }
        });
        let margin = quantile(&(&self.size / q_int(2)))?.hi * &se;
        let region = |p: &Prediction| -> Result<IntervalBound, String> {
            let (lo, hi) = endpoints(&p.outer)?;
            Ok(IntervalBound::exact(&(lo - &margin), &(hi + &margin)))
        };
        let mut report = Power {
            prediction_regions: BTreeMap::from([
                (self.null.clone(), region(&null)?),
                (self.alternative.clone(), region(&alternative)?),
            ]),
            adjusted: BTreeMap::from([
                (self.null.clone(), null.outer.clone()),
                (self.alternative.clone(), alternative.outer.clone()),
            ]),
            per_model_allowance: q_canonical(&self.allowance()),
            row_bias_limits,
            absolute_weight_sum: q_canonical(&self.magnitude()),
            signed_weight_sum: q_canonical(&self.rows.iter().map(|r| &r.weight).sum()),
            standard_error_upper: q_canonical(&se),
            size_quantile: IntervalBound::exact(&z.lo, &z.hi),
            power_quantile: IntervalBound::exact(&power.lo, &power.hi),
            verdict: match &comparison {
                Comparison::Overlap { .. } => "indistinguishable_pair",
                _ => "unresolved",
            },
            comparison,
            test: None,
        };
        let Comparison::Separated { higher, .. } = &report.comparison else {
            return Ok(report);
        };
        let (gap, cut, rule) = if higher == &self.alternative {
            (c - &b, b + &z.hi * &se, "greater_than")
        } else {
            (&a - d, a - &z.hi * &se, "less_than")
        };
        let z_lo = &z.lo + &power.lo;
        let required = |v: &Q| minimum((v * &self.sigma / &gap).pow(2) * &self.variance_factor);
        let n = required(&z_hi);
        let sufficient_sigma =
            (!factor.hi.is_zero()).then(|| q_canonical(&(&gap / (&z_hi * &factor.hi))));
        let power_lower = lower_power(&gap - &z.hi * &se, &se);
        let sufficient = &z_hi * &se <= gap;
        report.verdict = if sufficient || power_lower >= self.power {
            "sufficient"
        } else if &z_lo * &self.sigma * &factor.lo > gap {
            "precision_shortfall"
        } else {
            "unresolved"
        };
        report.test = Some(Test {
            reject_null_if: rule,
            threshold: q_canonical(&cut),
            sufficient_sigma,
            minimum_repeats_for_envelopes: (n == required(&z_lo)).then(|| n.clone()),
            sufficient_repeats: n,
            power_lower: q_canonical(&if sufficient {
                power_lower.max(self.power.clone())
            } else {
                power_lower
            }),
        });
        Ok(report)
    }
}
