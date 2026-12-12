use std::collections::BTreeMap;

/// Fold a manifest's product or quotient of unit symbols with integer powers.
pub fn fold_unit_text<T>(
    text: &str,
    mut value: T,
    mut combine: impl FnMut(T, &str, i32) -> Option<T>,
) -> Option<T> {
    let text = text.trim();
    if text.is_empty() || text == "1" {
        return Some(value);
    }
    let mut rest = text;
    let mut dividing = false;
    loop {
        let end = rest.find(['*', '/']).unwrap_or(rest.len());
        let factor = &rest[..end];
        let (symbol, exponent) = match factor.split_once('^') {
            Some((symbol, e)) => (
                symbol.trim(),
                e.trim()
                    .parse::<i32>()
                    .ok()
                    .filter(|e| e.unsigned_abs() <= 4096)?,
            ),
            None => (factor.trim(), 1),
        };
        if symbol != "1" {
            value = combine(value, symbol, if dividing { -exponent } else { exponent })?;
        }
        if end == rest.len() {
            break;
        }
        dividing = rest.as_bytes()[end] == b'/';
        rest = &rest[end + 1..];
    }
    Some(value)
}

pub fn normalize_unit_factors(factors: &[(String, i8)]) -> BTreeMap<String, i64> {
    let mut acc: BTreeMap<String, i64> = BTreeMap::new();
    for (sym, exp) in factors {
        if sym == "1" || *exp == 0 {
            continue;
        }
        let next = acc.get(sym).copied().unwrap_or(0) + i64::from(*exp);
        if next == 0 {
            acc.remove(sym);
        } else {
            acc.insert(sym.clone(), next);
        }
    }
    acc
}
