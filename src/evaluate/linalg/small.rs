use crate::evaluate::num::{Interval, Q, q_one, q_zero};
use num_traits::{Signed, ToPrimitive, Zero};

fn midpoint(v: &Interval) -> Q {
    (&v.lo + &v.hi) / Q::from_integer(2.into())
}
fn norm(a: &[Vec<Interval>]) -> Q {
    a.iter()
        .map(|row| row.iter().map(|v| v.lo.abs().max(v.hi.abs())).sum())
        .max()
        .unwrap_or_else(q_zero)
}

fn multiply(a: &[Vec<Interval>], b: &[Vec<Interval>]) -> Vec<Vec<Interval>> {
    a.iter()
        .map(|row| {
            (0..b.len())
                .map(|j| {
                    row.iter()
                        .zip(b)
                        .fold(Interval::from_int(0), |s, (x, y)| s.add(&x.mul(&y[j])))
                })
                .collect()
        })
        .collect()
}

/// Lemma R, using the exact midpoint inverse as the proposal.
pub fn inverse(nbox: &[Vec<Interval>]) -> Option<Vec<Vec<Interval>>> {
    inverse_with_alpha(nbox).map(|(inv, _)| inv)
}
pub fn inverse_with_alpha(nbox: &[Vec<Interval>]) -> Option<(Vec<Vec<Interval>>, Q)> {
    let n = nbox.len();
    if n == 0 || nbox.iter().any(|row| row.len() != n) {
        return None;
    }
    if n > 8 {
        return validated_float_inverse(nbox);
    }
    let mut aug: Vec<Vec<Q>> = nbox
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row.iter()
                .map(midpoint)
                .chain((0..n).map(|j| if j == i { q_one() } else { q_zero() }))
                .collect()
        })
        .collect();
    for i in 0..n {
        let p = (i..n).find(|&j| !aug[j][i].is_zero())?;
        aug.swap(i, p);
        let pivot = aug[i][i].clone();
        for v in &mut aug[i] {
            *v /= &pivot;
        }
        let row = aug[i].clone();
        for (j, target) in aug.iter_mut().enumerate() {
            if i != j {
                let k = target[i].clone();
                for (x, y) in target.iter_mut().zip(&row) {
                    *x -= &k * y;
                }
            }
        }
    }
    let r: Vec<Vec<_>> = aug
        .into_iter()
        .map(|row| row.into_iter().skip(n).map(Interval::point).collect())
        .collect();
    let mut m = multiply(&r, nbox);
    for (i, row) in m.iter_mut().enumerate() {
        for (j, x) in row.iter_mut().enumerate() {
            *x = Interval::from_int(i128::from(i == j)).sub(x);
        }
    }
    let alpha = norm(&m);
    if alpha >= q_one() {
        return None;
    }
    let rem = &alpha * &alpha * norm(&r) / (q_one() - &alpha);
    let slack = Interval::new(-&rem, rem);
    Some((
        multiply(&m, &r)
            .into_iter()
            .zip(r)
            .map(|(mr, row)| {
                mr.iter()
                    .zip(row)
                    .map(|(a, b)| b.add(a).add(&slack))
                    .collect()
            })
            .collect(),
        alpha,
    ))
}

// Binary64 supplies a proposal. Directed products certify the Neumann residual
// of the symmetrically equilibrated matrix, including conversion of each endpoint.
fn validated_float_inverse(a: &[Vec<Interval>]) -> Option<(Vec<Vec<Interval>>, Q)> {
    let n = a.len();
    let scales = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let d = midpoint(&row[i]).abs().to_f64()?;
            if !d.is_normal() {
                return None;
            }
            let e = ((d.to_bits() >> 52) as i32 - 1023).div_euclid(2);
            Q::from_float(2f64.powi(-e))
        })
        .collect::<Option<Vec<_>>>()?;
    let mut bounds = vec![vec![(0., 0.); n]; n];
    let mut aug = vec![vec![0.; 2 * n]; n];
    for (i, row) in a.iter().enumerate() {
        for (j, v) in row.iter().enumerate() {
            let scale = &scales[i] * &scales[j];
            let l = (&v.lo * &scale).to_f64()?.next_down();
            let h = (&v.hi * scale).to_f64()?.next_up();
            bounds[i][j] = (l, h);
            aug[i][j] = 0.5 * l + 0.5 * h;
        }
        aug[i][n + i] = 1.;
    }
    for j in 0..n {
        let pivot = (j..n).max_by(|&i, &k| aug[i][j].abs().total_cmp(&aug[k][j].abs()))?;
        aug.swap(j, pivot);
        let d = aug[j][j];
        if !d.is_normal() {
            return None;
        }
        for v in &mut aug[j] {
            *v /= d;
        }
        let base = aug[j].clone();
        for (i, row) in aug.iter_mut().enumerate() {
            if i == j {
                continue;
            }
            let k = row[j];
            for (x, y) in row.iter_mut().zip(&base) {
                *x -= k * y;
            }
        }
    }
    let mut err = vec![vec![(0., 0.); n]; n];
    let mut alpha = 0f64;
    let mut rnorm = 0f64;
    for (i, row) in aug.iter().enumerate() {
        let mut es = 0f64;
        let mut rs = 0f64;
        for j in 0..n {
            rs = (rs + row[n + j].abs()).next_up();
            let mut l = if i == j { 1. } else { 0. };
            let mut h = l;
            for (k, &v) in row[n..].iter().enumerate() {
                let (a, b) = bounds[k][j];
                let (x, y) = if v >= 0. { (a, b) } else { (b, a) };
                l = (l - (v * y).next_up()).next_down();
                h = (h - (v * x).next_down()).next_up();
            }
            if !l.is_finite() || !h.is_finite() {
                return None;
            }
            err[i][j] = (l, h);
            es = (es + l.abs().max(h.abs())).next_up();
        }
        alpha = alpha.max(es);
        rnorm = rnorm.max(rs);
    }
    if alpha >= 1. {
        return None;
    }
    let tail = (((alpha * alpha).next_up() * rnorm).next_up() / (1. - alpha).next_down()).next_up();
    let inverse = err
        .iter()
        .enumerate()
        .map(|(i, row)| {
            (0..n)
                .map(|j| {
                    let mut l = (aug[i][n + j] - tail).next_down();
                    let mut h = (aug[i][n + j] + tail).next_up();
                    for (k, &(a, b)) in row.iter().enumerate() {
                        let v = aug[k][n + j];
                        let (x, y) = if v >= 0. { (a, b) } else { (b, a) };
                        l = (l + (x * v).next_down()).next_down();
                        h = (h + (y * v).next_up()).next_up();
                    }
                    let scale = &scales[i] * &scales[j];
                    Some(Interval::new(
                        Q::from_float(l)? * &scale,
                        Q::from_float(h)? * scale,
                    ))
                })
                .collect::<Option<_>>()
        })
        .collect::<Option<_>>()?;
    Some((inverse, Q::from_float(alpha)?))
}

/// Multipliers on the inverse of an SPD midpoint, in Loewner order.
pub fn inverse_inflation(inv_norm: &Q, radius_norm: &Q) -> Option<(Q, Q)> {
    let eps = inv_norm * radius_norm;
    if inv_norm.is_negative() || radius_norm.is_negative() || eps >= q_one() {
        return None;
    }
    Some((q_one() / (q_one() + &eps), q_one() / (q_one() - eps)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluate::num::q_int;
    #[test]
    fn inverse_contains_endpoint_inverses_and_refuses_singularity() {
        let n = Interval::new(q_int(3), q_int(5));
        let boxed = inverse(&[vec![n]]).unwrap();
        assert!(boxed[0][0].lo <= q_one() / q_int(5) && boxed[0][0].hi >= q_one() / q_int(3));
        assert!(inverse(&[vec![Interval::new(-q_one(), q_one())]]).is_none());
        assert_eq!(
            inverse_inflation(&(q_one() / q_int(4)), &q_one()),
            Some((q_int(4) / q_int(5), q_int(4) / q_int(3)))
        );
        assert!(inverse_inflation(&q_one(), &q_one()).is_none());
    }
}
