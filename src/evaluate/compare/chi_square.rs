use crate::evaluate::num::{Interval, Q, q_int, q_one, q_rat, q_zero};
use num_traits::Zero;

const MAX_DOF: usize = 16_384;

pub(super) fn critical(dof: usize, alpha: &Q) -> Option<Interval> {
    if !(1..=MAX_DOF).contains(&dof) || *alpha <= q_zero() || *alpha >= q_one() {
        return None;
    }
    let mut lo = q_zero();
    // At t=1/4 the chi-square moment generating function gives
    // Pr(X >= h) <= 2^(dof/2) exp(-h/4) <= 2^(ceil(dof/2) - h/4).
    let mut hi = q_int(4 * (dof.div_ceil(2) as i128 + alpha.denom().bits() as i128));
    for _ in 0..44 {
        let mid = (&lo + &hi) / q_int(2);
        let tail = survival(dof, &(mid.clone() / q_int(2)))?;
        if tail.lo > *alpha {
            lo = mid;
        } else if tail.hi < *alpha {
            hi = mid;
        } else {
            break;
        }
    }
    Some(Interval::new(lo, hi))
}

// Q(a+1,x) = Q(a,x) + exp(-x) x^a / Gamma(a+1), with a = dof/2.
// Keep the exponential outside the recurrence to preserve relative accuracy in the tail.
fn survival(dof: usize, x: &Q) -> Option<Interval> {
    if x.is_zero() {
        return Some(Interval::from_int(1));
    }
    let exp = Interval::point(x.clone()).exp();
    let ratio = |den| Interval::point(x / den);
    let mut scaled = Interval::from_int(0);
    let half = dof % 2 == 1;
    let half_prefactor = if half {
        Some(
            Interval::point(x.clone())
                .div(&Interval::pi())?
                .sqrt()?
                .mul(&Interval::from_int(2)),
        )
    } else {
        None
    };
    let mut term = half_prefactor
        .clone()
        .unwrap_or_else(|| Interval::from_int(1));
    for k in 0..dof / 2 {
        scaled = scaled.add(&term);
        let den = if half {
            q_rat(2 * k as i128 + 3, 2)
        } else {
            q_int(k as i128 + 1)
        };
        term = term.mul(&ratio(den));
    }
    let result = match half_prefactor {
        None => divide_by_exp(&scaled, &exp),
        Some(prefactor) if *x <= q_int(32) => Interval::from_int(1)
            .sub(&divide_by_exp(&prefactor.mul(&lower_gamma_series(x)), &exp))
            .add(&divide_by_exp(&scaled, &exp)),
        Some(_) => divide_by_exp(&scaled.add(&scaled_erfc(x)?), &exp),
    };
    Some(Interval::new(
        result.lo.max(q_zero()),
        result.hi.min(q_one()),
    ))
}

fn divide_by_exp(numerator: &Interval, exp: &Interval) -> Interval {
    // Divide positive endpoints directly so a tiny reciprocal never rounds to zero.
    Interval::new(&numerator.lo / &exp.hi, &numerator.hi / &exp.lo)
}

fn lower_gamma_series(x: &Q) -> Interval {
    // DLMF 8.7.1, a = 1/2. Once the next ratio is at most 1/2, the
    // remaining positive series is bounded by the last retained term.
    let mut term = Interval::from_int(1);
    let mut sum = term.clone();
    let stop = q_rat(1, 1_i128 << 96);
    for k in 1..=128 {
        term = term.mul(&Interval::point(x / q_rat(2 * k + 1, 2)));
        sum = sum.add(&term);
        if term.hi <= stop && x <= &q_rat(2 * k + 3, 4) {
            break;
        }
    }
    sum.hi += term.hi;
    sum
}

fn scaled_erfc(x: &Q) -> Option<Interval> {
    // DLMF 7.12.1. For positive x, integration by parts bounds erfc(sqrt(x))
    // between successive truncations of the alternating asymptotic series.
    let mut term = q_one();
    let mut upper = q_one();
    let mut lower = q_zero();
    for k in 1..=24 {
        term *= q_rat(2 * k - 1, 2) / x;
        if k % 2 == 1 {
            lower = &upper - &term;
        } else {
            upper = &lower + &term;
        }
    }
    let denominator = Interval::pi().mul(&Interval::point(x.clone())).sqrt()?;
    Interval::new(lower, upper).div(&denominator)
}

pub(super) fn read_cutoff(
    measures: &mut std::collections::BTreeMap<String, String>,
    prefix: &str,
    alpha: &str,
    dof: usize,
) -> super::Run<Interval> {
    use crate::evaluate::num::{q_canonical, q_from_str};
    let value = q_from_str(alpha)
        .and_then(|p| critical(dof, &p))
        .ok_or_else(|| {
            super::Halt::Unresolved(format!(
                "could not certify the chi2 cutoff for alpha {alpha} with {dof} degrees of freedom"
            ))
        })?;
    measures.insert(format!("{prefix}.alpha"), alpha.to_owned());
    measures.insert(format!("{prefix}.dof"), dof.to_string());
    measures.insert(format!("{prefix}.cutoff.lo"), q_canonical(&value.lo));
    measures.insert(format!("{prefix}.cutoff.hi"), q_canonical(&value.hi));
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluate::num::q_from_str;

    #[test]
    fn encloses_even_and_large_odd_degree_cutoffs() {
        for (dof, lo, hi) in [(2, "5.991464", "5.991465"), (61, "80.232097", "80.232098")] {
            let alpha = q_rat(1, 20);
            let cutoff = critical(dof, &alpha).unwrap();
            assert!(cutoff.lo > q_from_str(lo).unwrap(), "{dof}: {cutoff:?}");
            assert!(cutoff.hi < q_from_str(hi).unwrap(), "{dof}: {cutoff:?}");
            assert!(survival(dof, &(&cutoff.lo / q_int(2))).unwrap().lo > alpha);
            assert!(survival(dof, &(&cutoff.hi / q_int(2))).unwrap().hi < alpha);
        }
    }
}
