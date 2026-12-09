use super::{
    Interval, Jet6, Q, interval_bits, q_add_sub_exact, q_mul_exact, q_one, q_zero, round_q_rel,
};
use num_traits::{Signed, Zero};
use std::collections::BTreeMap;

/// The order of a Taylor model is limited by the seven coefficients of `Jet6`: the Lagrange term of
/// an order-N expansion is coefficient N + 1.
pub const MAX_TAYLOR_ORDER: u8 = 5;

/// Exponents of one monomial in u_0, u_1, ...; trailing zeros are trimmed, so the constant is empty.
pub type Exponents = Vec<u8>;

/// A rigorous enclosure `p(u) + r` of a function on the normalized box u in [-1, 1]^d: `p` has exact
/// rational (dyadic after rounding) coefficients and total degree at most `order`; `r` collects every
/// truncated term, every coefficient rounding and every transcendental Lagrange remainder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaylorModel {
    terms: BTreeMap<Exponents, Q>,
    remainder: Interval,
    order: u8,
}

fn degree(e: &[u8]) -> u32 {
    e.iter().map(|&k| u32::from(k)).sum()
}

fn even(e: &[u8]) -> bool {
    e.iter().all(|k| k % 2 == 0)
}

fn monomial_product(a: &[u8], b: &[u8]) -> Exponents {
    let mut out = vec![0u8; a.len().max(b.len())];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0);
    }
    out
}

/// The range of `c * u^e` over the unit box.
fn monomial_bound(e: &[u8], c: &Q) -> Interval {
    if e.is_empty() {
        Interval::point(c.clone())
    } else if even(e) {
        if c.is_negative() {
            Interval::new(c.clone(), q_zero())
        } else {
            Interval::new(q_zero(), c.clone())
        }
    } else {
        Interval::new(-c.abs(), c.abs())
    }
}

impl TaylorModel {
    /// An enclosure of a value that does not depend on the box: its midpoint is the constant term.
    pub fn constant(value: &Interval) -> Self {
        let mut terms = BTreeMap::new();
        let remainder = if value.is_point() {
            if !value.lo.is_zero() {
                terms.insert(Vec::new(), value.lo.clone());
            }
            Interval::zero()
        } else {
            let (mid, radius) = value.mid_radius();
            if !mid.is_zero() {
                terms.insert(Vec::new(), mid);
            }
            Interval::new(-&radius, radius)
        };
        let mut model = Self {
            terms,
            remainder,
            order: 0,
        };
        model.normalize();
        model
    }

    /// The coordinate whose domain is `domain`: midpoint + radius * u_index.
    pub fn variable(index: usize, domain: &Interval, order: u8) -> Self {
        let order = order.clamp(1, MAX_TAYLOR_ORDER);
        let (mid, radius) = domain.mid_radius();
        let mut terms = BTreeMap::new();
        if !mid.is_zero() {
            terms.insert(Vec::new(), mid);
        }
        if !radius.is_zero() {
            let mut e = vec![0u8; index + 1];
            e[index] = 1;
            terms.insert(e, radius);
        }
        let mut model = Self {
            terms,
            remainder: Interval::zero(),
            order,
        };
        model.normalize();
        model
    }

    pub fn order(&self) -> u8 {
        self.order
    }

    pub fn remainder(&self) -> &Interval {
        &self.remainder
    }

    pub fn terms(&self) -> impl Iterator<Item = (&Exponents, &Q)> {
        self.terms.iter()
    }

    pub fn constant_term(&self) -> Q {
        self.terms.get(&Vec::new()).cloned().unwrap_or_else(q_zero)
    }

    /// True when the polynomial part is constant (the remainder may still be wide).
    pub fn is_constant(&self) -> bool {
        self.terms.keys().all(Vec::is_empty)
    }

    pub fn polynomial_bound(&self) -> Interval {
        self.terms.iter().fold(Interval::zero(), |sum, (e, c)| {
            sum.add(&monomial_bound(e, c))
        })
    }

    /// An enclosure of the modelled function over the whole box.
    pub fn range(&self) -> Interval {
        self.polynomial_bound().add(&self.remainder)
    }

    /// An enclosure of the modelled function at one normalized point of the box.
    pub fn evaluate(&self, u: &[Q]) -> Interval {
        self.terms
            .iter()
            .fold(self.remainder.clone(), |sum, (e, c)| {
                let mut value = c.clone();
                for (i, &k) in e.iter().enumerate() {
                    let Some(x) = u.get(i) else {
                        if k == 0 {
                            continue;
                        }
                        return sum.add(&Interval::zero());
                    };
                    for _ in 0..k {
                        value = q_mul_exact(&value, x);
                    }
                }
                sum.add(&Interval::point(value))
            })
    }

    // Long exact coefficients are rounded to dyadics; each rounding error enters the remainder.
    fn normalize(&mut self) {
        let bits = u64::from(interval_bits());
        let mut error = Interval::zero();
        self.terms.retain(|e, c| {
            if c.is_zero() {
                return false;
            }
            let rounded = round_q_rel(c, bits, false);
            if &rounded != c {
                let delta = &*c - &rounded;
                error = error.add(&monomial_bound(e, &delta));
                *c = rounded;
            }
            !c.is_zero()
        });
        if !error.is_zero() {
            self.remainder = self.remainder.add(&error);
        }
    }

    fn with_terms(terms: BTreeMap<Exponents, Q>, remainder: Interval, order: u8) -> Self {
        let mut model = Self {
            terms,
            remainder,
            order,
        };
        model.normalize();
        model
    }

    /// The polynomial part alone, as a function of u rather than an enclosure.
    pub fn polynomial(&self) -> Self {
        Self {
            remainder: Interval::zero(),
            ..self.clone()
        }
    }

    /// The same model with `error` added to its remainder.
    pub fn widen(&self, error: &Interval) -> Self {
        Self {
            remainder: self.remainder.add(error),
            ..self.clone()
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            terms: self.terms.iter().map(|(e, c)| (e.clone(), -c)).collect(),
            remainder: self.remainder.neg(),
            order: self.order,
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (e, c) in &rhs.terms {
            let term = terms.entry(e.clone()).or_insert_with(q_zero);
            *term = q_add_sub_exact(term, c, false);
        }
        Self::with_terms(
            terms,
            self.remainder.add(&rhs.remainder),
            self.order.max(rhs.order),
        )
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn scale(&self, factor: &Q) -> Self {
        if factor.is_zero() {
            return Self::constant(&Interval::zero());
        }
        Self::with_terms(
            self.terms
                .iter()
                .map(|(e, c)| (e.clone(), q_mul_exact(c, factor)))
                .collect(),
            self.remainder.mul(&Interval::point(factor.clone())),
            self.order,
        )
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let order = self.order.max(rhs.order);
        let mut terms: BTreeMap<Exponents, Q> = BTreeMap::new();
        let mut truncated = Interval::zero();
        let mut dropped: BTreeMap<Exponents, Q> = BTreeMap::new();
        for (a, x) in &self.terms {
            for (b, y) in &rhs.terms {
                let e = monomial_product(a, b);
                let target = if degree(&e) <= u32::from(order) {
                    &mut terms
                } else {
                    &mut dropped
                };
                let term = target.entry(e).or_insert_with(q_zero);
                *term = q_add_sub_exact(term, &q_mul_exact(x, y), false);
            }
        }
        for (e, c) in &dropped {
            truncated = truncated.add(&monomial_bound(e, c));
        }
        let times_error = |model: &Self, error: &Interval| {
            if error.is_zero() {
                Interval::zero()
            } else {
                model.polynomial_bound().mul(error)
            }
        };
        let remainder = truncated
            .add(&times_error(self, &rhs.remainder))
            .add(&times_error(rhs, &self.remainder))
            .add(&self.remainder.mul(&rhs.remainder));
        Self::with_terms(terms, remainder, order)
    }

    pub fn pow_int(&self, exponent: i32) -> Option<Self> {
        if exponent < 0 {
            return self.pow_int(exponent.checked_neg()?)?.recip();
        }
        let mut result = Self::constant(&Interval::from_int(1));
        result.order = self.order;
        let mut base = self.clone();
        let mut e = exponent as u32;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        Some(result)
    }

    /// The composition f(self) for a function given through its Taylor jet. The expansion runs about
    /// the constant term c of `self`; with h = self - c and H an enclosure of h and zero,
    /// f(c + h) = sum_{k <= N} f^(k)(c) / k! h^k + f^(N+1)(xi) / (N+1)! h^(N+1) with xi in c + H.
    pub fn compose(&self, f: impl Fn(&Jet6) -> Option<Jet6>) -> Option<Self> {
        self.compose_through(|x, _| f(x))
    }

    /// `compose` for a jet that may stop at the highest coefficient read: `f(x, k)` must agree with
    /// the full jet in coefficients `0..=k`.
    fn compose_through(&self, f: impl Fn(&Jet6, usize) -> Option<Jet6>) -> Option<Self> {
        if self.is_constant() {
            return Some(Self::constant(&f(&Jet6::constant(self.range()), 0)?.c[0]));
        }
        let n = usize::from(self.order.min(MAX_TAYLOR_ORDER));
        let center = self.constant_term();
        let mut h = self.clone();
        h.terms.remove(&Vec::new());
        let spread = h.range().hull(&Interval::zero());
        let at_center = f(&Jet6::var(Interval::point(center.clone())), n)?;
        let over = f(&Jet6::var(Interval::point(center).add(&spread)), n + 1)?;
        let lagrange = over.c[n + 1].mul(&spread.pow_int(i32::try_from(n + 1).ok()?)?);
        let mut result = Self::constant(&lagrange);
        result.order = self.order;
        let mut power = Self::constant(&Interval::from_int(1));
        power.order = self.order;
        for k in 0..=n {
            if k > 0 {
                power = power.mul(&h);
            }
            let coefficient = &at_center.c[k];
            let mid = coefficient.midpoint();
            let radius = Interval::new(&coefficient.lo - &mid, &coefficient.hi - &mid);
            let mut term = power.scale(&mid);
            term.remainder = term.remainder.add(&radius.mul(&power.range()));
            result = result.add(&term);
        }
        Some(result)
    }

    pub fn recip(&self) -> Option<Self> {
        if self.range().contains_zero() {
            return None;
        }
        self.compose_through(|x, k| Jet6::constant(Interval::from_int(1)).div_through(x, k))
    }

    pub fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_constant() && rhs.remainder.is_zero() {
            let c = rhs.constant_term();
            return (!c.is_zero()).then(|| self.scale(&(q_one() / c)));
        }
        Some(self.mul(&rhs.recip()?))
    }

    pub fn sqrt(&self) -> Option<Self> {
        if self.range().lo.is_negative() {
            return None;
        }
        self.compose_through(Jet6::sqrt_through)
    }

    pub fn exp(&self) -> Option<Self> {
        if !self.range().exp_is_bounded() {
            return None;
        }
        self.compose_through(|x, k| Some(x.exp_through(k)))
    }

    pub fn ln(&self) -> Option<Self> {
        if !self.range().lo.is_positive() {
            return None;
        }
        self.compose_through(Jet6::ln_through)
    }

    pub fn sin(&self) -> Option<Self> {
        self.compose(|x| Some(x.sin()))
    }

    pub fn cos(&self) -> Option<Self> {
        self.compose(|x| Some(x.cos()))
    }

    pub fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        if den == 1 {
            return self.pow_int(i32::try_from(num).ok()?);
        }
        if !self.range().lo.is_positive() {
            return None;
        }
        if den <= 0 || den == 2 {
            return self.compose(|x| x.pow_rat(num, den));
        }
        let exponent = Interval::point(Q::new(num.into(), den.into()));
        self.compose_through(|x, k| x.pow_constant_through(&exponent, k))
    }

    /// x^p for a constant exponent enclosure, on a strictly positive base.
    pub fn pow_constant(&self, exponent: &Interval) -> Option<Self> {
        if !self.range().lo.is_positive() {
            return None;
        }
        self.compose_through(|x, k| x.pow_constant_through(exponent, k))
    }
}
