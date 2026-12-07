use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

pub(crate) const MAX_EXP10: u32 = 10_000;

fn q_from_decimal_str(text: &str) -> Option<BigRational> {
    let s = text.trim();
    let (mantissa, exp) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], s[i + 1..].parse::<i32>().ok()?),
        None => (s, 0),
    };
    let (neg, body) = match mantissa.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, mantissa.strip_prefix('+').unwrap_or(mantissa)),
    };
    let (int_part, frac_part) = body.split_once('.').unwrap_or((body, ""));
    if int_part.is_empty() && frac_part.is_empty() {
        return None;
    }
    if !int_part
        .bytes()
        .chain(frac_part.bytes())
        .all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let shift = exp.checked_sub(i32::try_from(frac_part.len()).ok()?)?;
    if shift.unsigned_abs() > MAX_EXP10 {
        return None;
    }
    let combined = format!("{int_part}{frac_part}");
    let mut digits = BigInt::parse_bytes(combined.as_bytes(), 10)?;
    if neg {
        digits = -digits;
    }
    let ten = BigInt::from(10u8);
    if shift >= 0 {
        Some(BigRational::from_integer(digits * ten.pow(shift as u32)))
    } else {
        Some(BigRational::new(digits, ten.pow(shift.unsigned_abs())))
    }
}

pub fn q_from_str(text: &str) -> Option<BigRational> {
    let s = text.trim();
    if let Some((n, d)) = s.split_once('/') {
        if d.contains('/') {
            return None;
        }
        let n = q_from_decimal_str(n)?;
        let d = q_from_decimal_str(d)?;
        return if d.is_zero() { None } else { Some(n / d) };
    }
    q_from_decimal_str(s)
}
