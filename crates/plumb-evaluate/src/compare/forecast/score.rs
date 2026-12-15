//! Evaluate the fixed statistic on the exact set of labelled raw measurements.
use super::design::Design;
use super::power::Power;
use super::*;
use plumb_domain::data::csv;

#[derive(Serialize)]
pub struct Score {
    pub outcomes_sha256: String,
    pub observations: usize,
    pub statistic: String,
    pub unit: String,
    pub decision: &'static str,
    pub within_prediction_region: BTreeMap<String, bool>,
}

pub fn score(
    design: &Design,
    power: &Power,
    bytes: &[u8],
    digest: String,
) -> Result<Score, String> {
    let cfg = csv::Config {
        labels: ["release", "row", "repeat", "unit"]
            .map(String::from)
            .to_vec(),
        ..Default::default()
    };
    let csv::Data::Table(table) = csv::decode(bytes, &cfg).map_err(|e| e.to_string())? else {
        return Err("expected a CSV table".into());
    };
    if table.header != ["release", "row", "repeat", "unit", "value"] {
        return Err("expected exactly the columns release,row,repeat,unit,value".into());
    }
    let weights = design
        .rows
        .iter()
        .map(|r| (&r.label, &r.weight))
        .collect::<BTreeMap<_, _>>();
    let mut seen = BTreeSet::new();
    let mut sum = q_zero();
    for row in &table.rows {
        let [release, label, repeat, unit, value] = row.as_slice() else {
            return Err("invalid outcome row".into());
        };
        if release != &design.release || unit != &design.unit {
            return Err(format!(
                "expected sample `{}` in `{}`",
                design.release, design.unit
            ));
        }
        let weight = weights
            .get(label)
            .ok_or_else(|| format!("unplanned outcome row `{label}`"))?;
        let n = repeat
            .parse::<u32>()
            .ok()
            .filter(|i| *i >= 1 && *i <= design.repeats && i.to_string() == *repeat)
            .ok_or_else(|| format!("invalid repetition `{repeat}`"))?;
        if !seen.insert((label, n)) {
            return Err(format!("repeated row `{label}` for repetition {n}"));
        }
        sum += *weight * q_from_str(value).ok_or_else(|| format!("invalid value for `{label}`"))?;
    }
    let expected = weights
        .len()
        .checked_mul(design.repeats as usize)
        .ok_or("outcome count overflow")?;
    if seen.len() != expected {
        return Err(format!(
            "expected {expected} outcomes for the frozen sample, found {}",
            seen.len()
        ));
    }
    let statistic = sum / q_int(i128::from(design.repeats));
    let decision = if let Some(test) = &power.test {
        let cut = q_from_str(&test.threshold).ok_or("invalid rejection threshold")?;
        let rejects = match test.reject_null_if {
            "greater_than" => statistic > cut,
            "less_than" => statistic < cut,
            _ => return Err("unknown test direction".into()),
        };
        if rejects {
            "reject_null"
        } else {
            "do_not_reject_null"
        }
    } else {
        "no_directional_test"
    };
    let mut within_prediction_region = BTreeMap::new();
    for (theory, range) in &power.prediction_regions {
        let (lo, hi) = range.rationals().ok_or("invalid prediction region")?;
        within_prediction_region.insert(theory.clone(), lo <= statistic && statistic <= hi);
    }
    Ok(Score {
        outcomes_sha256: digest,
        observations: expected,
        statistic: q_canonical(&statistic),
        unit: design.unit.clone(),
        decision,
        within_prediction_region,
    })
}
