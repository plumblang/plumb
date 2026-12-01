use crate::evaluate::num::{Interval, Q, q_one, q_zero};
use num_traits::{Signed, Zero};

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
    let n = nbox.len();
    if n == 0 || nbox.iter().any(|row| row.len() != n) {
        return None;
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
    let rem = &alpha * &alpha * norm(&r) / (q_one() - alpha);
    let slack = Interval::new(-&rem, rem);
    Some(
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
    )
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
