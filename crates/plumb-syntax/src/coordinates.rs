//! Parse the manifest number and unit once, retaining the release's original label.
use crate::ast::Coordinate;
use crate::ir::{DimRatVec, Frac};
use num_rational::BigRational;
use plumb_domain::data::rational::q_from_str;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    pub name: String,
    pub source: Option<String>,
    pub role: Option<String>,
    pub unit: String,
    pub value: BigRational,
    pub dim: DimRatVec,
}

fn decimal_prefix(text: &str) -> usize {
    let bytes = text.as_bytes();
    let mut end = 0;
    while end < bytes.len() {
        let c = bytes[end];
        let exp_start = (c == b'e' || c == b'E')
            && bytes
                .get(end + 1)
                .is_some_and(|n| n.is_ascii_digit() || *n == b'-' || *n == b'+');
        if c.is_ascii_digit() || c == b'.' || ((c == b'-' || c == b'+') && end == 0) {
            end += 1;
        } else if exp_start {
            end += 2;
        } else {
            break;
        }
    }
    end
}

pub fn parse(text: &str, declared: &[Coordinate]) -> Result<Vec<Value>, String> {
    if !text.contains('=') {
        return Ok(Vec::new());
    }
    let named = text.contains(',');
    let mut seen = BTreeSet::new();
    text.split(',')
        .map(|segment| {
            let (name, rest) = segment.split_once('=').ok_or_else(|| {
                format!(
                    "expected a key=value coordinate, found `{}`",
                    segment.trim()
                )
            })?;
            let name = name.trim();
            let mapping = declared.iter().find(|c| c.source_key() == name);
            let mut chars = name.chars();
            let identifier = chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
                && chars.all(|c| c.is_alphanumeric() || c == '_');
            if name.is_empty() || (named && !identifier && mapping.is_none()) {
                return Err(format!("invalid coordinate key `{name}`"));
            }
            if !seen.insert(name) {
                return Err(format!("duplicate coordinate key `{name}`"));
            }
            if !declared.is_empty() && mapping.is_none() {
                return Err(format!("undeclared source coordinate `{name}`"));
            }
            let rest = rest.trim();
            let mut end = decimal_prefix(rest);
            if let Some(denominator) = rest[end..].strip_prefix('/') {
                let digits = decimal_prefix(denominator);
                if digits > 0 {
                    end += 1 + digits;
                }
            }
            let value = q_from_str(&rest[..end])
                .ok_or_else(|| format!("coordinate `{name}` needs a number"))?;
            let unit = &rest[end..];
            let dim =
                plumb_domain::units::fold_unit_text(unit, DimRatVec::ZERO, |acc, sym, exp| {
                    acc.checked_add(
                        DimRatVec::from_unit_symbol(sym)?.checked_scale(Frac::from_int(exp))?,
                    )
                })
                .ok_or_else(|| format!("invalid unit on coordinate `{name}`: `{}`", unit.trim()))?;
            let binder = mapping.map_or(name, |c| c.name.text.as_str());
            Ok(Value {
                name: binder.to_owned(),
                source: (binder != name).then(|| name.to_owned()),
                role: None,
                unit: unit.trim().to_owned(),
                value,
                dim,
            })
        })
        .collect()
}
