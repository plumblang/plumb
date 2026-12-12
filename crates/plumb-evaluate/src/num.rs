use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use plumb_domain::data::rational::MAX_EXP10;
pub use plumb_domain::data::rational::q_from_str;
use plumb_syntax::ast::{Decimal, TypeArg, UnitExpr};
pub use plumb_syntax::ir::Units;
use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::OnceLock;

pub type Q = BigRational;

mod taylor;
pub use taylor::{Exponents, MAX_TAYLOR_ORDER, TaylorModel};

pub const INTERVAL_BITS: u32 = 80;
const MAX_INTERVAL_BITS: u32 = 384;
pub(super) const INTERVAL_RETRY_BITS: [u32; 3] = [160, 256, MAX_INTERVAL_BITS];

type QuadratureStop = Box<dyn Fn(&Interval) -> bool>;

thread_local! {
    static WORKING_BITS: Cell<u32> = const { Cell::new(INTERVAL_BITS) };
    #[doc(hidden)]
    pub static QUADRATURE_CAPPED: Cell<bool> = const { Cell::new(false) };
    static QUADRATURE_STOP: Cell<Option<QuadratureStop>> = const { Cell::new(None) };
    static QUADRATURE_BUDGET: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
    static ROOT_WORK: Cell<Option<usize>> = const { Cell::new(None) };
    static ROOT_WORK_LIMIT: Cell<usize> = const { Cell::new(ROOT_WORK_UNITS) };
    static ROOT_INTEGRATED: Cell<bool> = const { Cell::new(false) };
}

/// Integrand evaluations and slope cells one certified root may spend, nested roots included.
const ROOT_WORK_UNITS: usize = 1 << 16;

/// Runs `f` with a smaller certified root work allowance.
#[doc(hidden)]
pub fn with_root_work_limit<T>(units: usize, f: impl FnOnce() -> T) -> T {
    struct Restore(usize);

    impl Drop for Restore {
        fn drop(&mut self) {
            ROOT_WORK_LIMIT.set(self.0);
        }
    }

    let _restore = Restore(ROOT_WORK_LIMIT.replace(units));
    f()
}

fn spend_root_work(units: usize) -> bool {
    let Some(remaining) = ROOT_WORK.get() else {
        return true;
    };
    ROOT_WORK.set(Some(remaining.saturating_sub(units)));
    remaining >= units
}

pub(super) fn root_work_spent() -> bool {
    ROOT_WORK.get() == Some(0)
}

pub(super) fn with_quadrature_budget<T>(
    total: usize,
    per_integral: usize,
    f: impl FnOnce() -> T,
) -> (T, usize) {
    struct Restore(Option<(usize, usize)>);

    impl Drop for Restore {
        fn drop(&mut self) {
            QUADRATURE_BUDGET.set(self.0);
        }
    }

    let _restore = Restore(QUADRATURE_BUDGET.replace(Some((total, per_integral))));
    let result = f();
    let (remaining, _) = QUADRATURE_BUDGET.get().expect("active quadrature budget");
    (result, total - remaining)
}

pub(crate) fn spend_quadrature_panels(count: usize) -> bool {
    let Some((remaining, limit)) = QUADRATURE_BUDGET.get() else {
        return true;
    };
    let Some(remaining) = remaining.checked_sub(count) else {
        return false;
    };
    QUADRATURE_BUDGET.set(Some((remaining, limit)));
    true
}

pub(super) fn unrestricted_quadrature() -> bool {
    let stop = QUADRATURE_STOP.take();
    let unrestricted = stop.is_none() && QUADRATURE_BUDGET.get().is_none();
    QUADRATURE_STOP.set(stop);
    unrestricted
}

/// Runs `f` and reports whether its own integrals ran to their full tolerance, neither stopped
/// early, budgeted nor capped, so a value it returns can answer any later question. A capped
/// integral still marks the enclosing attempt.
pub(super) fn with_complete_quadrature<T>(f: impl FnOnce() -> T) -> (T, bool) {
    struct Merge(bool);

    impl Drop for Merge {
        fn drop(&mut self) {
            QUADRATURE_CAPPED.set(self.0 || QUADRATURE_CAPPED.get());
        }
    }

    let _merge = Merge(QUADRATURE_CAPPED.replace(false));
    let out = f();
    let complete = !QUADRATURE_CAPPED.get() && unrestricted_quadrature();
    (out, complete)
}

#[doc(hidden)]
pub fn interval_bits() -> u32 {
    WORKING_BITS.get()
}

#[doc(hidden)]
pub fn with_interval_bits<T>(bits: u32, f: impl FnOnce() -> T) -> T {
    struct Restore(u32);

    impl Drop for Restore {
        fn drop(&mut self) {
            WORKING_BITS.set(self.0);
        }
    }

    assert!((INTERVAL_BITS..=MAX_INTERVAL_BITS).contains(&bits));
    let _restore = Restore(WORKING_BITS.replace(bits));
    f()
}

#[doc(hidden)]
pub fn with_interval_attempt<T>(bits: u32, f: impl FnOnce() -> T) -> (T, bool) {
    struct Restore(bool);

    impl Drop for Restore {
        fn drop(&mut self) {
            QUADRATURE_CAPPED.set(self.0);
        }
    }

    let _restore = Restore(QUADRATURE_CAPPED.replace(false));
    let result = with_interval_bits(bits, f);
    (result, QUADRATURE_CAPPED.get())
}

#[doc(hidden)]
pub fn with_quadrature_stop<T>(
    decided: impl Fn(&Interval) -> bool + 'static,
    f: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<QuadratureStop>);

    impl Drop for Restore {
        fn drop(&mut self) {
            QUADRATURE_STOP.replace(self.0.take());
        }
    }

    let _restore = Restore(QUADRATURE_STOP.replace(Some(Box::new(decided))));
    f()
}

pub fn q_zero() -> Q {
    Q::zero()
}

pub fn q_one() -> Q {
    Q::one()
}

pub fn q_int(n: i128) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn q_rat(num: i128, den: i128) -> Q {
    Q::new(BigInt::from(num), BigInt::from(den))
}

const MAX_POW_INT: u32 = 4_096;

pub fn q_from_decimal(dec: &Decimal) -> Option<Q> {
    if dec.exp10.unsigned_abs() > MAX_EXP10 {
        return None;
    }
    let digits = BigInt::parse_bytes(dec.digits.as_bytes(), 10)?;
    let ten = BigInt::from(10u8);
    if dec.exp10 >= 0 {
        let scale = ten.pow(dec.exp10 as u32);
        Some(Q::from_integer(digits * scale))
    } else {
        let scale = ten.pow(dec.exp10.unsigned_abs());
        Some(Q::new(digits, scale))
    }
}

pub fn q_canonical(q: &Q) -> String {
    if q.denom().is_one() {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

pub(crate) fn exact_sqrt(value: &Q) -> Option<Q> {
    if value.is_negative() {
        return None;
    }
    let root = Q::new(value.numer().sqrt(), value.denom().sqrt());
    (&root * &root == *value).then_some(root)
}

pub fn q_pow_i32(base: &Q, exp: i32) -> Option<Q> {
    if exp == 0 {
        return Some(q_one());
    }
    let mag = exp.unsigned_abs();
    if mag > MAX_POW_INT {
        return None;
    }
    if exp < 0 {
        if base.is_zero() {
            return None;
        }
        let pos = exp.checked_neg()?;
        return Some(base.recip().pow(pos));
    }
    Some(base.pow(exp))
}

/// Exact Euclidean remainder `a mod m` for rational `a` and positive rational `m`.
pub fn q_mod(a: &Q, m: &Q) -> Option<Q> {
    if m.is_zero() {
        return None;
    }
    let ratio = a / m;
    let q = ratio.floor();
    Some(a - q * m)
}

/// A unit's exact size in coherent units, `exact * pi^pi_pow`: unit scales such as the parsec
/// (`648000 / pi` au) and the radian (`648000 / pi` arcsec) carry pi, so its powers are tracked
/// symbolically and only meet rationals through the certified enclosure of pi.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct UnitScale {
    pub exact: Q,
    pub pi_pow: i32,
}

impl UnitScale {
    pub fn rational(exact: Q) -> Self {
        Self { exact, pi_pow: 0 }
    }

    pub fn one() -> Self {
        Self::rational(q_one())
    }

    pub fn mul(&self, o: &Self) -> Option<Self> {
        Some(Self {
            exact: &self.exact * &o.exact,
            pi_pow: self.pi_pow.checked_add(o.pi_pow)?,
        })
    }

    pub fn pow(&self, n: i32) -> Option<Self> {
        Some(Self {
            exact: q_pow_i32(&self.exact, n)?,
            pi_pow: self.pi_pow.checked_mul(n)?,
        })
    }

    /// `self / o` as an exact rational, when both carry the same power of pi.
    pub fn ratio(&self, o: &Self) -> Option<Q> {
        (self.pi_pow == o.pi_pow && !o.exact.is_zero()).then(|| &self.exact / &o.exact)
    }

    pub fn interval(&self) -> Option<Interval> {
        if self.pi_pow.unsigned_abs() > MAX_POW_INT {
            return None;
        }
        let pi = Interval::pi();
        let mut acc = Interval::point(self.exact.clone());
        for _ in 0..self.pi_pow.unsigned_abs() {
            acc = if self.pi_pow > 0 {
                acc.mul(&pi)
            } else {
                acc.div(&pi)?
            };
        }
        Some(acc)
    }
}

pub fn unit_symbol_scale(units: &Units, sym: &str) -> Option<UnitScale> {
    if sym == "1" {
        return Some(UnitScale::one());
    }
    let unit = units.get(sym)?;
    Some(UnitScale {
        exact: unit.exact.clone(),
        pi_pow: unit.pi_pow,
    })
}

pub(crate) fn type_arg_scale(units: &Units, arg: &TypeArg) -> Option<UnitScale> {
    match arg {
        TypeArg::Unit(unit) => unit_scale(units, unit),
        TypeArg::Scaled(scaled) => {
            let unit = match &scaled.unit {
                Some(unit) => unit_scale(units, unit)?,
                None => UnitScale::one(),
            };
            Some(UnitScale {
                exact: q_from_decimal(&scaled.scale)? * unit.exact,
                pi_pow: unit.pi_pow,
            })
        }
        TypeArg::Name(path) if path.dotted() == "Dimensionless" => Some(UnitScale::one()),
        TypeArg::Name(_) => None,
    }
}

pub fn unit_scale(units: &Units, unit: &UnitExpr) -> Option<UnitScale> {
    let mut acc = UnitScale::one();
    for (ident, exp) in &unit.factors {
        acc = acc.mul(&unit_symbol_scale(units, &ident.text)?.pow(i32::from(*exp))?)?;
    }
    Some(acc)
}

// ---------------------------------------------------------------------------
// Validated outward-rounded rational interval arithmetic
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Eq, serde::Serialize)]
pub struct Interval {
    pub lo: Q,
    pub hi: Q,
}

impl PartialEq for Interval {
    fn eq(&self, other: &Self) -> bool {
        q_eq(&self.lo, &other.lo) && q_eq(&self.hi, &other.hi)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Elementary {
    Sin,
    Cos,
    Tan,
    Sinh,
    Cosh,
    Tanh,
    Atan,
    Asin,
    Acos,
}

impl Elementary {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "sin" => Self::Sin,
            "cos" => Self::Cos,
            "tan" => Self::Tan,
            "sinh" => Self::Sinh,
            "cosh" => Self::Cosh,
            "tanh" => Self::Tanh,
            "atan" => Self::Atan,
            "asin" => Self::Asin,
            "acos" => Self::Acos,

            _ => return None,
        })
    }

    pub fn interval(self, x: &Interval) -> Option<Interval> {
        match self {
            Self::Sin => Some(x.sin()),
            Self::Cos => Some(x.cos()),
            Self::Tan => x.tan(),
            Self::Sinh => x.sinh(),
            Self::Cosh => x.cosh(),
            Self::Tanh => x.tanh(),
            Self::Atan => x.atan(),
            Self::Asin => x.asin(),
            Self::Acos => x.acos(),
        }
    }

    pub fn jet(self, x: &Jet6) -> Option<Jet6> {
        match self {
            Self::Sin => Some(x.sin()),
            Self::Cos => Some(x.cos()),
            Self::Tan => x.tan(),
            Self::Sinh => x.sinh(),
            Self::Cosh => x.cosh(),
            Self::Tanh => x.tanh(),
            Self::Atan => x.atan(),
            Self::Asin => x.asin(),
            Self::Acos => x.acos(),
        }
    }

    pub fn circular(self) -> bool {
        matches!(self, Self::Sin | Self::Cos | Self::Tan)
    }
    pub fn inverse(self) -> bool {
        matches!(self, Self::Atan | Self::Asin | Self::Acos)
    }

    pub fn exact_value(self, input: &Q) -> Option<Q> {
        if self.circular() {
            return self.quarter_turn(input);
        }
        if input.is_zero() {
            return Some(q_int(match self {
                Self::Acos => 324000,
                Self::Cosh => 1,
                _ => 0,
            }));
        }
        if input.abs().is_one() && self.inverse() {
            let sign = input.signum();
            return Some(match self {
                Self::Atan => sign * q_int(162000),
                Self::Asin => sign * q_int(324000),
                Self::Acos => (q_one() - sign) * q_int(324000),
                _ => return None,
            });
        }
        None
    }

    // Multiples of a quarter turn have exact values before conversion to radians.
    pub fn quarter_turn(self, arcseconds: &Q) -> Option<Q> {
        let k = arcseconds / q_int(324000);
        if !k.is_integer() {
            return None;
        }
        let quadrant = q_mod(&k, &q_int(4))?.to_usize()?;
        let s = [0, 1, 0, -1][quadrant];
        let c = [1, 0, -1, 0][quadrant];
        match self {
            Self::Sin => Some(q_int(s)),
            Self::Cos => Some(q_int(c)),
            Self::Tan => (c != 0).then(q_zero),
            _ => None,
        }
    }
}

impl Interval {
    fn monotone(&self, f: impl Fn(&Q) -> Option<Self>) -> Option<Self> {
        let lower = f(&self.lo)?;
        if self.is_point() {
            return Some(lower);
        }
        Some(Self::new(lower.lo, f(&self.hi)?.hi))
    }

    fn hyperbolic(x: &Q, op: Elementary) -> Option<Self> {
        if x.is_zero() {
            return Some(Self::from_int(i128::from(op == Elementary::Cosh)));
        }
        let e = Self::point(x.clone()).try_exp()?;
        let inv = e.recip()?;
        let half = Self::point(q_rat(1, 2));
        match op {
            Elementary::Sinh => Some(e.sub(&inv).mul(&half)),
            Elementary::Cosh => Some(e.add(&inv).mul(&half)),
            Elementary::Tanh => e.sub(&inv).div(&e.add(&inv)),
            _ => None,
        }
    }
    pub fn sinh(&self) -> Option<Self> {
        self.monotone(|x| Self::hyperbolic(x, Elementary::Sinh))
    }
    pub fn cosh(&self) -> Option<Self> {
        self.abs()
            .monotone(|x| Self::hyperbolic(x, Elementary::Cosh))
    }
    pub fn tanh(&self) -> Option<Self> {
        self.monotone(|x| Self::hyperbolic(x, Elementary::Tanh))
    }

    fn atan_point(x: &Q) -> Option<Self> {
        if x.is_negative() {
            return Some(Self::atan_point(&(-x))?.neg());
        }
        if x > &q_one() {
            return Some(
                Self::pi()
                    .mul(&Self::point(q_rat(1, 2)))
                    .sub(&Self::atan_point(&x.recip())?),
            );
        }
        if x.is_one() {
            return Some(Self::pi().mul(&Self::point(q_rat(1, 4))));
        }
        // atan(x) = 2 atan(x / (1 + sqrt(1+x^2))). The reduced argument is <= sqrt(2)-1.
        let x = Self::point(x.clone());
        let one = Self::from_int(1);
        let r = x.div(&one.add(&one.add(&x.sq()).sqrt()?))?;
        let factor = r.sq().neg();
        let mut power = r.clone();
        let mut sum = r;
        let terms = 37 + interval_bits().saturating_sub(INTERVAL_BITS).div_ceil(2);
        for j in 1..terms {
            power = power.mul(&factor);
            sum = sum.add(&power.mul(&Self::point(q_rat(1, i128::from(2 * j + 1)))));
        }
        let tail = power
            .mul(&factor)
            .mul(&Self::point(q_rat(1, i128::from(2 * terms + 1))));
        Some(sum.hull(&sum.add(&tail)).mul(&Self::from_int(2)))
    }
    pub fn atan(&self) -> Option<Self> {
        self.monotone(Self::atan_point)
    }

    fn asin_point(x: &Q) -> Option<Self> {
        if x.abs() > q_one() {
            return None;
        }
        if x.abs().is_one() {
            return Some(Self::pi().mul(&Self::point(x / q_int(2))));
        }
        // Half-angle form stays finite throughout the closed domain.
        let x = Self::point(x.clone());
        let one = Self::from_int(1);
        Some(
            x.div(&one.add(&one.sub(&x.sq()).sqrt()?))?
                .atan()?
                .mul(&Self::from_int(2)),
        )
    }
    pub fn asin(&self) -> Option<Self> {
        self.monotone(Self::asin_point)
    }
    pub fn acos(&self) -> Option<Self> {
        if self.lo < -q_one() || self.hi > q_one() {
            return None;
        }
        // acos(x) = 2 asin(sqrt((1-x)/2)), including an exact zero at +1.
        let half = Self::point(q_rat(1, 2));
        Self::from_int(1)
            .sub(self)
            .mul(&half)
            .sqrt()?
            .asin()
            .map(|v| v.mul(&Self::from_int(2)))
    }

    pub(crate) fn compare(&self, op: plumb_syntax::ast::CmpOp, b: &Self) -> Option<bool> {
        use plumb_syntax::ast::CmpOp::*;
        use std::cmp::Ordering::*;
        let disjoint = q_cmp(&self.hi, &b.lo) == Less || q_cmp(&self.lo, &b.hi) == Greater;
        let equal = self.is_point() && q_eq(&self.lo, &b.lo) && q_eq(&self.hi, &b.hi);
        let (yes, no) = match op {
            Eq => (equal, disjoint),
            Ne => (disjoint, equal),
            Lt => (
                q_cmp(&self.hi, &b.lo) == Less,
                q_cmp(&self.lo, &b.hi) != Less,
            ),
            Le => (
                q_cmp(&self.hi, &b.lo) != Greater,
                q_cmp(&self.lo, &b.hi) == Greater,
            ),
            Gt => (
                q_cmp(&self.lo, &b.hi) == Greater,
                q_cmp(&self.hi, &b.lo) != Greater,
            ),
            Ge => (
                q_cmp(&self.lo, &b.hi) != Less,
                q_cmp(&self.hi, &b.lo) == Less,
            ),
        };
        if yes {
            Some(true)
        } else if no {
            Some(false)
        } else {
            None
        }
    }
    pub(crate) fn restrict(&self, op: plumb_syntax::ast::CmpOp, b: &Q, yes: bool) -> Self {
        use plumb_syntax::ast::CmpOp::*;
        match (op, yes) {
            (Ge | Gt, true) | (Le | Lt, false) => {
                Self::new(self.lo.clone().max(b.clone()), self.hi.clone())
            }
            (Le | Lt, true) | (Ge | Gt, false) => {
                Self::new(self.lo.clone(), self.hi.clone().min(b.clone()))
            }
            (Eq, true) | (Ne, false) => Self::point(b.clone()),
            _ => self.clone(),
        }
    }

    pub fn sin(&self) -> Self {
        self.circular(false)
    }
    pub fn cos(&self) -> Self {
        self.circular(true)
    }
    pub fn tan(&self) -> Option<Self> {
        self.sin().div(&self.cos())
    }

    fn circular(&self, cosine: bool) -> Self {
        let full = Self::new(-q_one(), q_one());
        let half_pi = Self::pi().mul(&Self::point(q_rat(1, 2)));
        let turns = self.div(&half_pi).expect("positive half pi");
        let (Some(lo), Some(hi)) = (turns.lo.floor().to_i64(), turns.hi.ceil().to_i64()) else {
            return full;
        };
        if hi.saturating_sub(lo) > 5 {
            return full;
        }
        let value = |x: &Q| -> Option<Self> {
            let k = (x / &half_pi.lo).round().to_i64()?;
            let r = Self::point(x.clone()).sub(&half_pi.mul(&Self::from_int(k.into())));
            if r.abs().hi > q_one() {
                return None;
            }
            let quadrant = (k.rem_euclid(4) + i64::from(cosine)) % 4;
            let start = if quadrant % 2 == 1 { 0 } else { 1 };
            let enclosure = circular_series(&r, start, interval_bits());
            Some(if quadrant >= 2 {
                enclosure.neg()
            } else {
                enclosure
            })
        };
        let Some(a) = value(&self.lo) else {
            return full;
        };
        let mut result = if self.is_point() {
            a
        } else {
            let Some(b) = value(&self.hi) else {
                return full;
            };
            a.hull(&b)
        };
        for k in lo..=hi {
            if turns.lo <= q_int(k.into()) && q_int(k.into()) <= turns.hi {
                let axis = (k.rem_euclid(4) + i64::from(cosine)) % 4;
                result = result.hull(&Self::from_int([0, 1, 0, -1][axis as usize]));
            }
        }
        Self::new(result.lo.max(-q_one()), result.hi.min(q_one()))
    }

    pub fn pi() -> Self {
        let bits = interval_bits();
        if bits > INTERVAL_BITS {
            static PRECISE_PI: OnceLock<Interval> = OnceLock::new();
            return PRECISE_PI
                .get_or_init(|| machin_pi(MAX_INTERVAL_BITS + 16))
                .round_outward(bits);
        }
        static PI: OnceLock<Interval> = OnceLock::new();
        PI.get_or_init(|| {
            Self::new(
                q_from_str("3.14159265358979323846264338327950288").expect("pi lo"),
                q_from_str("3.14159265358979323846264338327950289").expect("pi hi"),
            )
        })
        .clone()
    }

    pub fn new(lo: Q, hi: Q) -> Self {
        debug_assert!(
            q_cmp(&lo, &hi) != std::cmp::Ordering::Greater,
            "empty interval"
        );
        Self { lo, hi }
    }

    pub fn point(x: Q) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    pub fn from_int(n: i128) -> Self {
        Self::point(q_int(n))
    }

    pub fn zero() -> Self {
        Self::from_int(0)
    }

    /// The exact midpoint `(lo + hi) / 2`.
    pub fn midpoint(&self) -> Q {
        (&self.lo + &self.hi) / q_int(2)
    }

    /// The midpoint and the radius `hi - midpoint`.
    pub fn mid_radius(&self) -> (Q, Q) {
        let mid = self.midpoint();
        let radius = &self.hi - &mid;
        (mid, radius)
    }

    pub fn is_zero(&self) -> bool {
        self.lo.is_zero() && self.hi.is_zero()
    }

    pub fn is_point(&self) -> bool {
        q_eq(&self.lo, &self.hi)
    }

    pub fn width(&self) -> Q {
        q_add_sub_exact(&self.hi, &self.lo, true)
    }

    pub fn contains_zero(&self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    pub fn round_outward(&self, bits: u32) -> Self {
        Self {
            lo: round_q_outward(&self.lo, bits, false),
            hi: round_q_outward(&self.hi, bits, true),
        }
    }

    /// Compact receipt endpoints with at least 42 significant binary digits.
    pub fn round_for_measure(&self) -> Self {
        fn endpoint(q: &Q, upper: bool) -> Q {
            let bits = (42 + q.denom().bits())
                .saturating_sub(q.numer().bits())
                .max(34);
            if q.denom().bits() <= bits {
                return q.clone();
            }
            let bits = u32::try_from(bits).unwrap_or(u32::MAX);
            round_q_outward(q, bits, upper)
        }
        Self::new(endpoint(&self.lo, false), endpoint(&self.hi, true))
    }

    pub fn hull(&self, other: &Self) -> Self {
        Self {
            lo: q_min_clone(&self.lo, &other.lo),
            hi: q_max_clone(&self.hi, &other.hi),
        }
    }

    pub fn intersection(&self, other: &Self) -> Option<Self> {
        let lo = q_max_clone(&self.lo, &other.lo);
        let hi = q_min_clone(&self.hi, &other.hi);
        (q_cmp(&lo, &hi) != std::cmp::Ordering::Greater).then_some(Self { lo, hi })
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.exact_point_pair(rhs) {
            return Self::point(q_add_sub_exact(&self.lo, &rhs.lo, false));
        }
        Self {
            lo: q_add_bound(&self.lo, &rhs.lo, false),
            hi: q_add_bound(&self.hi, &rhs.hi, true),
        }
        .round_if_large()
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        if self.exact_point_pair(rhs) {
            return Self::point(q_add_sub_exact(&self.lo, &rhs.lo, true));
        }
        Self {
            lo: q_sub_bound(&self.lo, &rhs.hi, false),
            hi: q_sub_bound(&self.hi, &rhs.lo, true),
        }
        .round_if_large()
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.exact_point_pair(rhs) {
            return Self::point(q_mul_exact(&self.lo, &rhs.lo));
        }
        if rhs.is_point() {
            if rhs.lo.is_zero() {
                return Self::from_int(0);
            }
            let (lo, hi) = if rhs.lo.is_negative() {
                (&self.hi, &self.lo)
            } else {
                (&self.lo, &self.hi)
            };
            return Self::new(
                q_mul_bound(lo, &rhs.lo, false),
                q_mul_bound(hi, &rhs.lo, true),
            )
            .round_if_large();
        }
        if self.is_point() {
            return rhs.mul(self);
        }
        let a_nonneg = !self.lo.is_negative();
        let a_nonpos = !self.hi.is_positive();
        let b_nonneg = !rhs.lo.is_negative();
        let b_nonpos = !rhs.hi.is_positive();
        let (lo, hi) = match (a_nonneg, a_nonpos, b_nonneg, b_nonpos) {
            (true, _, true, _) => (
                q_mul_bound(&self.lo, &rhs.lo, false),
                q_mul_bound(&self.hi, &rhs.hi, true),
            ),
            (_, true, _, true) => (
                q_mul_bound(&self.hi, &rhs.hi, false),
                q_mul_bound(&self.lo, &rhs.lo, true),
            ),
            (true, _, _, true) => (
                q_mul_bound(&self.hi, &rhs.lo, false),
                q_mul_bound(&self.lo, &rhs.hi, true),
            ),
            (_, true, true, _) => (
                q_mul_bound(&self.lo, &rhs.hi, false),
                q_mul_bound(&self.hi, &rhs.lo, true),
            ),
            (true, _, false, false) => (
                q_mul_bound(&self.hi, &rhs.lo, false),
                q_mul_bound(&self.hi, &rhs.hi, true),
            ),
            (_, true, false, false) => (
                q_mul_bound(&self.lo, &rhs.hi, false),
                q_mul_bound(&self.lo, &rhs.lo, true),
            ),
            (false, false, true, _) => (
                q_mul_bound(&self.lo, &rhs.hi, false),
                q_mul_bound(&self.hi, &rhs.hi, true),
            ),
            (false, false, _, true) => (
                q_mul_bound(&self.hi, &rhs.lo, false),
                q_mul_bound(&self.lo, &rhs.lo, true),
            ),
            (false, false, false, false) => {
                let l1 = q_mul_bound(&self.lo, &rhs.hi, false);
                let l2 = q_mul_bound(&self.hi, &rhs.lo, false);
                let h1 = q_mul_bound(&self.lo, &rhs.lo, true);
                let h2 = q_mul_bound(&self.hi, &rhs.hi, true);
                let lo = if q_cmp(&l1, &l2) != std::cmp::Ordering::Greater {
                    l1
                } else {
                    l2
                };
                let hi = if q_cmp(&h1, &h2) != std::cmp::Ordering::Less {
                    h1
                } else {
                    h2
                };
                (lo, hi)
            }
        };
        Self { lo, hi }.round_if_large()
    }

    // Product denominators bound the bits needed by all three operations. Below this limit
    // neither endpoint rounds, so exact point arithmetic needs only one operation.
    fn exact_point_pair(&self, rhs: &Self) -> bool {
        self.lo.denom().bits() + rhs.lo.denom().bits() <= u64::from(interval_bits() + 32)
            && self.is_point()
            && rhs.is_point()
    }

    pub fn sq(&self) -> Self {
        if !self.lo.is_negative() {
            return Self {
                lo: q_mul_bound(&self.lo, &self.lo, false),
                hi: q_mul_bound(&self.hi, &self.hi, true),
            }
            .round_if_large();
        }
        if !self.hi.is_positive() {
            return Self {
                lo: q_mul_bound(&self.hi, &self.hi, false),
                hi: q_mul_bound(&self.lo, &self.lo, true),
            }
            .round_if_large();
        }
        let m = if q_cmp(&(-&self.lo), &self.hi) != std::cmp::Ordering::Less {
            &self.lo
        } else {
            &self.hi
        };
        Self {
            lo: q_zero(),
            hi: q_mul_bound(m, m, true),
        }
        .round_if_large()
    }

    pub fn recip(&self) -> Option<Self> {
        if self.contains_zero() {
            return None;
        }
        Some(
            Self {
                lo: self.hi.recip(),
                hi: self.lo.recip(),
            }
            .round_if_large(),
        )
    }

    pub fn div(&self, rhs: &Self) -> Option<Self> {
        Some(self.mul(&rhs.recip()?))
    }

    pub fn abs(&self) -> Self {
        if !self.lo.is_negative() {
            return self.clone();
        }
        if !self.hi.is_positive() {
            return self.neg();
        }
        let a = self.lo.abs();
        let b = self.hi.abs();
        Self {
            lo: q_zero(),
            hi: if q_cmp(&a, &b) != std::cmp::Ordering::Less {
                a
            } else {
                b
            },
        }
    }

    pub fn min(&self, rhs: &Self) -> Self {
        Self {
            lo: q_min_clone(&self.lo, &rhs.lo),
            hi: q_min_clone(&self.hi, &rhs.hi),
        }
    }

    pub fn max(&self, rhs: &Self) -> Self {
        Self {
            lo: q_max_clone(&self.lo, &rhs.lo),
            hi: q_max_clone(&self.hi, &rhs.hi),
        }
    }

    pub fn pow_int(&self, exp: i32) -> Option<Self> {
        if exp == 0 {
            return Some(Self::point(q_one()));
        }
        if exp.unsigned_abs() > MAX_POW_INT {
            return None;
        }
        if exp < 0 {
            let pos = self.pow_int(exp.checked_neg()?)?;
            return pos.recip();
        }
        let n = exp as u32;
        if n == 1 {
            return Some(self.clone());
        }
        if n == 2 {
            return Some(self.sq());
        }
        let lo_p = self.lo.pow(exp);
        let hi_p = self.hi.pow(exp);
        if n % 2 == 1 {
            Some(Self::new(lo_p, hi_p).round_if_large())
        } else {
            let hi = if lo_p >= hi_p {
                lo_p.clone()
            } else {
                hi_p.clone()
            };
            let lo = if self.contains_zero() {
                q_zero()
            } else if lo_p <= hi_p {
                lo_p
            } else {
                hi_p
            };
            Some(Self::new(lo, hi).round_if_large())
        }
    }

    /// Enclose (1 - t) * self + t * end for t in [0, 1].
    pub(crate) fn interpolate(&self, end: &Self, t: &Self) -> Self {
        debug_assert!(!t.lo.is_negative() && t.hi <= q_one());
        let blend = |a: &Q, b: &Q, x: &Q| a + (b - a) * x;
        Self::new(
            blend(&self.lo, &end.lo, &t.lo).min(blend(&self.lo, &end.lo, &t.hi)),
            blend(&self.hi, &end.hi, &t.lo).max(blend(&self.hi, &end.hi, &t.hi)),
        )
        .round_if_large()
    }

    pub fn sqrt(&self) -> Option<Self> {
        if self.lo.is_negative() {
            return None;
        }
        let bits = interval_bits();
        let lo = sqrt_point_lo(&self.lo, bits);
        let hi = sqrt_point_hi(&self.hi, bits);
        Some(Self::new(lo, hi))
    }

    pub fn exp(&self) -> Self {
        let bits = interval_bits();
        if self.is_point() {
            return exp_point(&self.lo, bits);
        }
        let lo = exp_point(&self.lo, bits).lo;
        let hi = exp_point(&self.hi, bits).hi;
        Self::new(lo, hi)
    }

    pub fn try_exp(&self) -> Option<Self> {
        self.exp_is_bounded().then(|| self.exp())
    }

    fn exp_is_bounded(&self) -> bool {
        let limit = q_int(1024);
        self.lo.abs() <= limit && self.hi.abs() <= limit
    }

    pub fn ln(&self) -> Option<Self> {
        if !self.lo.is_positive() {
            return None;
        }
        let bits = interval_bits();
        let lower = ln_point(&self.lo, bits)?;
        if self.is_point() {
            return Some(lower);
        }
        Some(Self::new(lower.lo, ln_point(&self.hi, bits)?.hi))
    }

    pub fn log10(&self) -> Option<Self> {
        let num = self.ln()?;
        let den = ln_point(&q_int(10), interval_bits())?;
        num.div(&den)
    }

    pub fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        if den <= 0 {
            return None;
        }
        if den == 1 {
            return self.pow_int(i32::try_from(num).ok()?);
        }
        if den == 2 {
            let root = self.sqrt()?;
            return root.pow_int(i32::try_from(num).ok()?);
        }
        let exponent = Self::point(Q::new(BigInt::from(num), BigInt::from(den)));
        self.pow_real(&exponent)
    }

    pub fn pow_interval(&self, exp: &Self) -> Option<Self> {
        if self.contains_zero() && !exp.lo.is_positive() {
            return None;
        }
        if exp.is_point()
            && let (Some(n), Some(d)) = (exp.lo.numer().to_i64(), exp.lo.denom().to_i64())
            && d <= 4
            && n.unsigned_abs() <= u64::from(MAX_POW_INT)
        {
            return self.pow_rat(n, d);
        }
        self.pow_real(exp)
    }

    fn pow_real(&self, exp: &Self) -> Option<Self> {
        if self.lo.is_zero() && exp.lo.is_positive() {
            if self.hi.is_zero() {
                return Some(Self::from_int(0));
            }
            let power = if self.hi <= q_one() { &exp.lo } else { &exp.hi };
            let log_hi = ln_point(&self.hi, interval_bits())?.hi * power;
            // A lower clamp keeps very small powers within the exponential work limit.
            let upper = Self::point(log_hi.max(q_int(-1024))).try_exp()?.hi;
            return Some(Self::new(q_zero(), upper));
        }
        self.ln()?.mul(exp).try_exp()
    }

    fn round_if_large(self) -> Self {
        let mag_exp = |q: &Q| -> Option<i64> {
            if q.is_zero() {
                None
            } else {
                Some(q.numer().bits() as i64 - q.denom().bits() as i64)
            }
        };
        let bits = i64::from(interval_bits());
        let magnitude = mag_exp(&self.lo).into_iter().chain(mag_exp(&self.hi)).max();
        let req_bits = (bits - magnitude.unwrap_or(0)).clamp(bits, 1024) as u32;
        if self.lo.denom().bits() > u64::from(req_bits + 32)
            || self.hi.denom().bits() > u64::from(req_bits + 32)
        {
            self.round_outward(req_bits)
        } else {
            self
        }
    }
}

fn machin_pi(bits: u32) -> Interval {
    fn atan_inverse(n: i128, terms: u32) -> (Q, Q) {
        let x = q_rat(1, n);
        let factor = -(&x * &x);
        let mut power = x;
        let mut sum = q_zero();
        for j in 0..terms {
            sum += &power / q_int(i128::from(2 * j + 1));
            power *= &factor;
        }
        // An even partial sum is a lower bound; the first omitted term bounds the tail.
        let upper = &sum + power / q_int(i128::from(2 * terms + 1));
        (sum, upper)
    }

    let (a_lo, a_hi) = atan_inverse(5, 2 * bits.div_ceil(8));
    let (b_lo, b_hi) = atan_inverse(239, 2 * bits.div_ceil(28));
    // Machin's identity uses exact rationals so the cache is independent of the calling scope.
    Interval::new(
        q_int(16) * a_lo - q_int(4) * b_hi,
        q_int(16) * a_hi - q_int(4) * b_lo,
    )
    .round_outward(bits)
}

/// If `d == 2^k` for `d > 0`, returns `Some(k)`.
#[inline]
fn dyadic_shift(d: &BigInt) -> Option<u32> {
    let bits = d.bits();
    if bits == 0 {
        return None;
    }
    let tz = d.trailing_zeros()?;
    (tz + 1 == bits).then_some(tz as u32)
}

/// Fast exact equality for reduced `BigRational` without calling `Ratio::cmp`.
#[inline]
#[doc(hidden)]
pub fn q_eq(a: &Q, b: &Q) -> bool {
    a.numer() == b.numer() && a.denom() == b.denom()
}

/// Fast exact comparison for `BigRational` without `num_rational`'s recursive continued-fraction
/// `div_mod_floor` loop.
#[doc(hidden)]
pub fn q_cmp(a: &Q, b: &Q) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let sa = a.numer().sign();
    let sb = b.numer().sign();
    if sa != sb {
        return sa.cmp(&sb);
    }
    if sa == num_bigint::Sign::NoSign {
        return Ordering::Equal;
    }
    if a.denom() == b.denom() {
        return a.numer().cmp(b.numer());
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        return if ka < kb {
            (a.numer() << (kb - ka)).cmp(b.numer())
        } else {
            a.numer().cmp(&(b.numer() << (ka - kb)))
        };
    }
    let ab = a.numer().bits() + b.denom().bits();
    let ba = b.numer().bits() + a.denom().bits();
    let mag_ord = if ab + 2 <= ba {
        Some(Ordering::Less)
    } else if ba + 2 <= ab {
        Some(Ordering::Greater)
    } else {
        None
    };
    if let Some(ord) = mag_ord {
        return if sa == num_bigint::Sign::Minus {
            ord.reverse()
        } else {
            ord
        };
    }
    (a.numer() * b.denom()).cmp(&(b.numer() * a.denom()))
}

#[inline]
fn q_min_clone(a: &Q, b: &Q) -> Q {
    if q_cmp(a, b) != std::cmp::Ordering::Greater {
        a.clone()
    } else {
        b.clone()
    }
}

#[inline]
fn q_max_clone(a: &Q, b: &Q) -> Q {
    if q_cmp(a, b) != std::cmp::Ordering::Less {
        a.clone()
    } else {
        b.clone()
    }
}

fn req_bits_for_ratio(num_bits: u64, den_bits: u64, is_zero: bool) -> u32 {
    let bits = i64::from(interval_bits());
    let mag = if is_zero {
        0
    } else {
        num_bits as i64 - den_bits as i64
    };
    (bits - mag).clamp(bits, 1024) as u32
}

fn round_dyadic_outward(num: BigInt, shift: u32, bits: u32, upper: bool) -> Q {
    if num.is_zero() || shift <= bits {
        return q_dyadic(num, shift);
    }
    let drop = shift - bits;
    let rounded = if upper {
        if num.is_negative() {
            -((-num) >> drop)
        } else {
            ceil_pow2(num, drop)
        }
    } else if num.is_negative() {
        -ceil_pow2(-num, drop)
    } else {
        num >> drop
    };
    q_dyadic(rounded, bits)
}

fn round_ratio_outward(num: BigInt, den: &BigInt, bits: u32, upper: bool) -> Q {
    if let Some(shift) = dyadic_shift(den) {
        return round_dyadic_outward(num, shift, bits, upper);
    }
    let down = |n: BigInt, d: &BigInt| {
        if n.is_negative() {
            -ceil_positive(-n, d)
        } else {
            n / d
        }
    };
    let scaled = if upper {
        -down((-num) << bits, den)
    } else {
        down(num << bits, den)
    };
    q_dyadic(scaled, bits)
}

fn round_q_outward(q: &Q, bits: u32, upper: bool) -> Q {
    if let Some(shift) = dyadic_shift(q.denom()) {
        if shift <= bits {
            return q.clone();
        }
        return round_dyadic_outward(q.numer().clone(), shift, bits, upper);
    }
    round_ratio_outward(q.numer().clone(), q.denom(), bits, upper)
}

fn q_add_sub_bound(a: &Q, b: &Q, sub: bool, upper: bool) -> Q {
    if b.is_zero() {
        return a.clone();
    }
    if a.is_zero() {
        return if sub { -b } else { b.clone() };
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        let (sum, k) = if ka == kb {
            let s = if sub {
                a.numer() - b.numer()
            } else {
                a.numer() + b.numer()
            };
            (s, ka)
        } else if ka > kb {
            let shifted = b.numer() << (ka - kb);
            let s = if sub {
                a.numer() - shifted
            } else {
                a.numer() + shifted
            };
            (s, ka)
        } else {
            let shifted = a.numer() << (kb - ka);
            let s = if sub {
                shifted - b.numer()
            } else {
                shifted + b.numer()
            };
            (s, kb)
        };
        let req = req_bits_for_ratio(sum.bits(), u64::from(k) + 1, sum.is_zero());
        return if k > req + 32 {
            round_dyadic_outward(sum, k, req, upper)
        } else {
            q_dyadic(sum, k)
        };
    }
    if a.denom() == b.denom() {
        let sum = if sub {
            a.numer() - b.numer()
        } else {
            a.numer() + b.numer()
        };
        let req = req_bits_for_ratio(sum.bits(), a.denom().bits(), sum.is_zero());
        return if a.denom().bits() > u64::from(req + 32) {
            round_ratio_outward(sum, a.denom(), req, upper)
        } else {
            Q::new(sum, a.denom().clone())
        };
    }
    let den_bits_est = a.denom().bits() + b.denom().bits();
    let max_req = u64::from(interval_bits() + 32);
    if den_bits_est > max_req {
        let ad = a.numer() * b.denom();
        let bd = b.numer() * a.denom();
        let sum = if sub { ad - bd } else { ad + bd };
        let den = a.denom() * b.denom();
        let req = req_bits_for_ratio(sum.bits(), den.bits(), sum.is_zero());
        if den.bits() > u64::from(req + 32) {
            return round_ratio_outward(sum, &den, req, upper);
        }
        return Q::new(sum, den);
    }
    if sub { a - b } else { a + b }
}

fn q_add_bound(a: &Q, b: &Q, upper: bool) -> Q {
    q_add_sub_bound(a, b, false, upper)
}

fn q_sub_bound(a: &Q, b: &Q, upper: bool) -> Q {
    q_add_sub_bound(a, b, true, upper)
}

fn q_add_sub_exact(a: &Q, b: &Q, subtract: bool) -> Q {
    if b.is_zero() {
        return a.clone();
    }
    if a.is_zero() {
        return if subtract { -b } else { b.clone() };
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        let add = |a: &BigInt, b: &BigInt| if subtract { a - b } else { a + b };
        let (sum, k) = if ka == kb {
            (add(a.numer(), b.numer()), ka)
        } else if ka > kb {
            (add(a.numer(), &(b.numer() << (ka - kb))), ka)
        } else {
            (add(&(a.numer() << (kb - ka)), b.numer()), kb)
        };
        return q_dyadic(sum, k);
    }
    if subtract { a - b } else { a + b }
}

fn q_mul_exact(a: &Q, b: &Q) -> Q {
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        return q_dyadic(a.numer() * b.numer(), ka + kb);
    }
    a * b
}

fn q_mul_bound(a: &Q, b: &Q, upper: bool) -> Q {
    if a.is_zero() || b.is_zero() {
        return q_zero();
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        let prod = a.numer() * b.numer();
        let k = ka + kb;
        let req = req_bits_for_ratio(prod.bits(), u64::from(k) + 1, false);
        return if k > req + 32 {
            round_dyadic_outward(prod, k, req, upper)
        } else if ka > 0 && kb > 0 {
            // Reduced dyadic fractions with positive shift have odd numerators, so their product is odd.
            Q::new_raw(prod, BigInt::one() << k)
        } else {
            q_dyadic(prod, k)
        };
    }
    let den_bits_est = a.denom().bits() + b.denom().bits();
    if den_bits_est > u64::from(interval_bits() + 32) {
        let num = a.numer() * b.numer();
        let den = a.denom() * b.denom();
        let req = req_bits_for_ratio(num.bits(), den.bits(), false);
        if den.bits() > u64::from(req + 32) {
            return round_ratio_outward(num, &den, req, upper);
        }
        return Q::new(num, den);
    }
    a * b
}

/// Exact `q * 2^shift` without running Euclidean GCD when scaling by a power of 2.
pub(crate) fn q_scale_pow2(q: &Q, shift: i64) -> Q {
    if q.is_zero() || shift == 0 {
        return q.clone();
    }
    let abs = shift.unsigned_abs();
    if shift > 0 {
        if let Some(tz) = q.denom().trailing_zeros() {
            let cancel = tz.min(abs);
            let rem = abs - cancel;
            let numer = if rem > 0 {
                q.numer() << (rem as usize)
            } else {
                q.numer().clone()
            };
            let denom = if cancel > 0 {
                q.denom() >> (cancel as usize)
            } else {
                q.denom().clone()
            };
            return Q::new_raw(numer, denom);
        }
        return Q::new_raw(q.numer() << (abs as usize), q.denom().clone());
    }
    if let Some(tz) = q.numer().trailing_zeros() {
        let cancel = tz.min(abs);
        let rem = abs - cancel;
        let numer = if cancel > 0 {
            q.numer() >> (cancel as usize)
        } else {
            q.numer().clone()
        };
        let denom = if rem > 0 {
            q.denom() << (rem as usize)
        } else {
            q.denom().clone()
        };
        return Q::new_raw(numer, denom);
    }
    Q::new_raw(q.numer().clone(), q.denom() << (abs as usize))
}

fn round_rel_dyadic(num: BigInt, shift: u32, rel_bits: u64, upper: bool) -> Q {
    if num.is_zero() {
        return q_zero();
    }
    if num.bits() + u64::from(shift) < 3 * rel_bits {
        return q_dyadic(num, shift);
    }
    let g = num.bits() as i64 - (i64::from(shift) + 1) - rel_bits as i64;
    if g >= 0 {
        let e = g as u32;
        let drop = shift.saturating_add(e);
        let rounded = if upper {
            if num.is_negative() {
                -((-num) >> drop)
            } else {
                ceil_pow2(num, drop)
            }
        } else if num.is_negative() {
            -ceil_pow2(-num, drop)
        } else {
            num >> drop
        };
        Q::from_integer(rounded << (e as usize))
    } else {
        round_dyadic_outward(num, shift, (-g) as u32, upper)
    }
}

fn round_rel_ratio(num: BigInt, den: &BigInt, rel_bits: u64, upper: bool) -> Q {
    if num.is_zero() {
        return q_zero();
    }
    if let Some(shift) = dyadic_shift(den) {
        return round_rel_dyadic(num, shift, rel_bits, upper);
    }
    if num.bits() + den.bits() <= 3 * rel_bits {
        return Q::new(num, den.clone());
    }
    let g = num.bits() as i64 - den.bits() as i64 - rel_bits as i64;
    let div_bound = |n: BigInt, d: &BigInt| {
        if upper {
            if n.is_negative() {
                -((-n) / d)
            } else {
                ceil_positive(n, d)
            }
        } else if n.is_negative() {
            -ceil_positive(-n, d)
        } else {
            n / d
        }
    };
    if g >= 0 {
        let e = g as u32;
        let scaled_den = den << (e as usize);
        Q::from_integer(div_bound(num, &scaled_den) << (e as usize))
    } else {
        let e = (-g) as u32;
        let scaled_num = num << (e as usize);
        q_dyadic(div_bound(scaled_num, den), e)
    }
}

pub(crate) fn round_q_rel(q: &Q, rel_bits: u64, upper: bool) -> Q {
    if q.is_zero() || q.numer().bits() + q.denom().bits() <= 3 * rel_bits {
        return q.clone();
    }
    round_rel_ratio(q.numer().clone(), q.denom(), rel_bits, upper)
}

fn q_add_sub_rel_bound(a: &Q, b: &Q, subtract: bool, rel_bits: u64, upper: bool) -> Q {
    if b.is_zero() {
        return round_q_rel(a, rel_bits, upper);
    }
    if a.is_zero() {
        let val = if subtract { -b } else { b.clone() };
        return round_q_rel(&val, rel_bits, upper);
    }
    if a.denom() == b.denom() {
        let sum = if subtract {
            a.numer() - b.numer()
        } else {
            a.numer() + b.numer()
        };
        return round_rel_ratio(sum, a.denom(), rel_bits, upper);
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        let (sum, k) = if ka < kb {
            let scaled = a.numer() << ((kb - ka) as usize);
            let sum = if subtract {
                scaled - b.numer()
            } else {
                scaled + b.numer()
            };
            (sum, kb)
        } else {
            let scaled = b.numer() << ((ka - kb) as usize);
            let sum = if subtract {
                a.numer() - scaled
            } else {
                a.numer() + scaled
            };
            (sum, ka)
        };
        return round_rel_dyadic(sum, k, rel_bits, upper);
    }
    let an_bd = a.numer() * b.denom();
    let bn_ad = b.numer() * a.denom();
    let sum = if subtract {
        an_bd - bn_ad
    } else {
        an_bd + bn_ad
    };
    let den = a.denom() * b.denom();
    round_rel_ratio(sum, &den, rel_bits, upper)
}

fn q_mul_rel_bound(a: &Q, b: &Q, rel_bits: u64, upper: bool) -> Q {
    if a.is_zero() || b.is_zero() {
        return q_zero();
    }
    if let (Some(ka), Some(kb)) = (dyadic_shift(a.denom()), dyadic_shift(b.denom())) {
        return round_rel_dyadic(a.numer() * b.numer(), ka + kb, rel_bits, upper);
    }
    let num = a.numer() * b.numer();
    let den = a.denom() * b.denom();
    round_rel_ratio(num, &den, rel_bits, upper)
}

fn q_div_rel_bound(a: &Q, b: &Q, rel_bits: u64, upper: bool) -> Q {
    if a.is_zero() {
        return q_zero();
    }
    let mut num = a.numer() * b.denom();
    let mut den = a.denom() * b.numer();
    if den.is_negative() {
        num = -num;
        den = -den;
    }
    round_rel_ratio(num, &den, rel_bits, upper)
}

pub(crate) fn interval_add_rel(a: &Interval, b: &Interval, rel_bits: u64) -> Interval {
    Interval::new(
        q_add_sub_rel_bound(&a.lo, &b.lo, false, rel_bits, false),
        q_add_sub_rel_bound(&a.hi, &b.hi, false, rel_bits, true),
    )
}

pub(crate) fn interval_sub_rel(a: &Interval, b: &Interval, rel_bits: u64) -> Interval {
    Interval::new(
        q_add_sub_rel_bound(&a.lo, &b.hi, true, rel_bits, false),
        q_add_sub_rel_bound(&a.hi, &b.lo, true, rel_bits, true),
    )
}

pub(crate) fn interval_mul_rel(a: &Interval, b: &Interval, rel_bits: u64) -> Interval {
    let a_lo_neg = a.lo.is_negative();
    let a_hi_pos = a.hi.is_positive();
    let b_lo_neg = b.lo.is_negative();
    let b_hi_pos = b.hi.is_positive();
    let (lo, hi) = if !a_lo_neg && !b_lo_neg {
        (
            q_mul_rel_bound(&a.lo, &b.lo, rel_bits, false),
            q_mul_rel_bound(&a.hi, &b.hi, rel_bits, true),
        )
    } else if !a_hi_pos && !b_hi_pos {
        (
            q_mul_rel_bound(&a.hi, &b.hi, rel_bits, false),
            q_mul_rel_bound(&a.lo, &b.lo, rel_bits, true),
        )
    } else if !a_lo_neg && !b_hi_pos {
        (
            q_mul_rel_bound(&a.hi, &b.lo, rel_bits, false),
            q_mul_rel_bound(&a.lo, &b.hi, rel_bits, true),
        )
    } else if !a_hi_pos && !b_lo_neg {
        (
            q_mul_rel_bound(&a.lo, &b.hi, rel_bits, false),
            q_mul_rel_bound(&a.hi, &b.lo, rel_bits, true),
        )
    } else if !a_lo_neg {
        (
            q_mul_rel_bound(&a.hi, &b.lo, rel_bits, false),
            q_mul_rel_bound(&a.hi, &b.hi, rel_bits, true),
        )
    } else if !a_hi_pos {
        (
            q_mul_rel_bound(&a.lo, &b.hi, rel_bits, false),
            q_mul_rel_bound(&a.lo, &b.lo, rel_bits, true),
        )
    } else if !b_lo_neg {
        (
            q_mul_rel_bound(&a.lo, &b.hi, rel_bits, false),
            q_mul_rel_bound(&a.hi, &b.hi, rel_bits, true),
        )
    } else if !b_hi_pos {
        (
            q_mul_rel_bound(&a.hi, &b.lo, rel_bits, false),
            q_mul_rel_bound(&a.lo, &b.lo, rel_bits, true),
        )
    } else {
        let lo1 = q_mul_rel_bound(&a.lo, &b.hi, rel_bits, false);
        let lo2 = q_mul_rel_bound(&a.hi, &b.lo, rel_bits, false);
        let hi1 = q_mul_rel_bound(&a.lo, &b.lo, rel_bits, true);
        let hi2 = q_mul_rel_bound(&a.hi, &b.hi, rel_bits, true);
        (q_min_clone(&lo1, &lo2), q_max_clone(&hi1, &hi2))
    };
    Interval::new(lo, hi)
}

pub(crate) fn interval_sq_rel(a: &Interval, rel_bits: u64) -> Interval {
    if !a.lo.is_negative() {
        Interval::new(
            q_mul_rel_bound(&a.lo, &a.lo, rel_bits, false),
            q_mul_rel_bound(&a.hi, &a.hi, rel_bits, true),
        )
    } else if !a.hi.is_positive() {
        Interval::new(
            q_mul_rel_bound(&a.hi, &a.hi, rel_bits, false),
            q_mul_rel_bound(&a.lo, &a.lo, rel_bits, true),
        )
    } else {
        let neg_lo = -a.lo.clone();
        let hi_base = if q_cmp(&neg_lo, &a.hi).is_ge() {
            &a.lo
        } else {
            &a.hi
        };
        Interval::new(q_zero(), q_mul_rel_bound(hi_base, hi_base, rel_bits, true))
    }
}

pub(crate) fn interval_div_rel(a: &Interval, b: &Interval, rel_bits: u64) -> Option<Interval> {
    if b.contains_zero() {
        return None;
    }
    let (lo, hi) = if b.lo.is_positive() {
        let lo = if a.lo.is_negative() {
            q_div_rel_bound(&a.lo, &b.lo, rel_bits, false)
        } else {
            q_div_rel_bound(&a.lo, &b.hi, rel_bits, false)
        };
        let hi = if a.hi.is_positive() {
            q_div_rel_bound(&a.hi, &b.lo, rel_bits, true)
        } else {
            q_div_rel_bound(&a.hi, &b.hi, rel_bits, true)
        };
        (lo, hi)
    } else {
        let lo = if a.hi.is_positive() {
            q_div_rel_bound(&a.hi, &b.hi, rel_bits, false)
        } else {
            q_div_rel_bound(&a.hi, &b.lo, rel_bits, false)
        };
        let hi = if a.lo.is_negative() {
            q_div_rel_bound(&a.lo, &b.hi, rel_bits, true)
        } else {
            q_div_rel_bound(&a.lo, &b.lo, rel_bits, true)
        };
        (lo, hi)
    };
    Some(Interval::new(lo, hi))
}

/// Reduced exact rational `numer / 2^shift` without running Euclidean GCD.
#[doc(hidden)]
pub fn q_dyadic(numer: BigInt, shift: u32) -> Q {
    if numer.is_zero() || shift == 0 {
        return Q::from_integer(numer);
    }
    let tz = numer
        .trailing_zeros()
        .map_or(0, |z| z.min(u64::from(shift)) as u32);
    Q::new_raw(numer >> tz, BigInt::one() << (shift - tz))
}

/// Exact `ceil(n / 2^shift)` for `n >= 0`.
fn ceil_pow2(n: BigInt, shift: u32) -> BigInt {
    if shift == 0 || n.is_zero() {
        return n;
    }
    ((n - 1u8) >> shift) + 1u8
}

/// Exact `ceil(n / d)` for `n >= 0` and `d > 0`.
fn ceil_positive_u64(n: BigInt, d: u64) -> BigInt {
    if n.is_zero() {
        return n;
    }
    (n + (d - 1)) / d
}

fn sqrt_point_lo(x: &Q, bits: u32) -> Q {
    if x.is_zero() {
        return q_zero();
    }
    let scaled = (x.numer() << (2 * bits)) / x.denom();
    let r = scaled.sqrt();
    q_dyadic(r, bits)
}

fn sqrt_point_hi(x: &Q, bits: u32) -> Q {
    if x.is_zero() {
        return q_zero();
    }
    let scaled = ceil_positive(x.numer() << (2 * bits), x.denom());
    let r = scaled.sqrt();
    let r = if &r * &r < scaled { r + 1 } else { r };
    q_dyadic(r, bits)
}

fn exp_point(x: &Q, bits: u32) -> Interval {
    if x.is_zero() {
        return Interval::point(q_one());
    }
    if x.is_negative() {
        let pos = exp_point(&(-x), bits);
        return pos.recip().expect("exp is strictly positive");
    }
    // Find minimal shifts >= 0 so r = x / 2^shifts <= 1/2, i.e. 2 * x.numer() <= x.denom() << shifts.
    let num2 = x.numer() << 1usize;
    let mut shifts = num2.bits().saturating_sub(x.denom().bits()) as u32;
    let mut r_den = x.denom() << shifts;
    if num2 > r_den {
        shifts += 1;
        r_den <<= 1usize;
    }
    let precision = bits + shifts + 16;
    let r_shifted = x.numer() << precision;
    let r_lo = &r_shifted / &r_den;
    let r_hi = ceil_positive(r_shifted, &r_den);
    let scale = BigInt::one() << precision;
    let mut lower = scale.clone();
    let mut upper = scale;
    let mut sum_lo = lower.clone();
    let mut sum_hi = upper.clone();
    let terms = 44 + bits.saturating_sub(INTERVAL_BITS).div_ceil(6);
    for k in 1..=terms {
        lower = ((lower * &r_lo) >> precision) / k;
        upper = ceil_positive_u64(ceil_pow2(upper * &r_hi, precision), u64::from(k));
        sum_lo += &lower;
        sum_hi += &upper;
    }
    // The nonnegative Taylor tail is at most twice the next term.
    sum_hi += ceil_positive_u64(
        ceil_pow2(upper * &r_hi * 2u32, precision),
        u64::from(terms + 1),
    );
    for _ in 0..shifts {
        sum_lo = (&sum_lo * &sum_lo) >> precision;
        sum_hi = ceil_pow2(&sum_hi * &sum_hi, precision);
    }
    let drop = precision - bits;
    Interval::new(
        q_dyadic(sum_lo >> drop, bits),
        q_dyadic(ceil_pow2(sum_hi, drop), bits),
    )
}

// Factor out r for sine so rounding the series preserves the scale near zero.
fn circular_series(r: &Interval, start: i128, bits: u32) -> Interval {
    let precision = bits + 16;
    let scale = BigInt::one() << precision;
    let factor = r.sq();
    let factor_lo = (factor.lo.numer() << precision) / factor.lo.denom();
    let factor_hi = ceil_positive(factor.hi.numer() << precision, factor.hi.denom());
    let mut lower = scale.clone();
    let mut upper = scale.clone();
    let mut sum_lo = scale.clone();
    let mut sum_hi = scale;
    let terms = 16 + i128::from(bits.saturating_sub(INTERVAL_BITS).div_ceil(10));
    for j in 1..=terms {
        let n = start + 2 * j;
        let denom = (n * (n - 1)) as u64;
        lower = ((lower * &factor_lo) >> precision) / denom;
        upper = ceil_positive_u64(ceil_pow2(upper * &factor_hi, precision), denom);
        if j % 2 == 0 {
            sum_lo += &lower;
            sum_hi += &upper;
        } else {
            sum_lo -= &upper;
            sum_hi -= &lower;
        }
    }
    // On |r| <= 1 the first omitted alternating term bounds the tail.
    let n = start + 2 * (terms + 1);
    let denom = (n * (n - 1)) as u64;
    let error = ceil_positive_u64(ceil_pow2(upper * factor_hi, precision), denom);
    let enclosure = Interval::new(
        q_dyadic(sum_lo - &error, precision),
        q_dyadic(sum_hi + error, precision),
    );
    if start == 0 {
        enclosure
    } else {
        r.mul(&enclosure)
    }
}

fn ln_point(x: &Q, bits: u32) -> Option<Interval> {
    if bits == INTERVAL_BITS && x == &q_int(10) {
        static LN_TEN: OnceLock<Interval> = OnceLock::new();
        return Some(
            LN_TEN
                .get_or_init(|| ln_point_uncached(x, bits).expect("positive ten"))
                .clone(),
        );
    }
    ln_point_uncached(x, bits)
}

fn ln_point_uncached(x: &Q, bits: u32) -> Option<Interval> {
    if !x.is_positive() {
        return None;
    }
    if x.is_one() {
        return Some(Interval::point(q_zero()));
    }
    // Scale x = 2^k * m with m in [2/3, 4/3] using bit-length estimate (O(1) shifts, never looping).
    let n_bits = x.numer().bits() as i64;
    let d_bits = x.denom().bits() as i64;
    let mut k = n_bits - d_bits;
    if k.unsigned_abs() > 100_000 {
        return None;
    }
    let (mut m_num, mut m_den) = if k >= 0 {
        (x.numer().clone(), x.denom() << (k as usize))
    } else {
        (x.numer() << ((-k) as usize), x.denom().clone())
    };
    while &m_num * 3u8 > &m_den << 2usize {
        m_den <<= 1usize;
        k += 1;
    }
    while &m_num * 3u8 < &m_den << 1usize {
        m_num <<= 1usize;
        k -= 1;
    }
    let work_bits = bits + 24;
    // Keep simple ratios exact. Bound the series cost for large denominators by rounding outward.
    let ln_m = if m_den.bits() <= u64::from(work_bits + 16) {
        ln_reduced_ratio(&m_num, &m_den, work_bits)
    } else {
        let round_bits = work_bits + 16;
        let lo = round_ratio_outward(m_num.clone(), &m_den, round_bits, false);
        let hi = round_ratio_outward(m_num, &m_den, round_bits, true);
        Interval::new(
            ln_reduced_ratio(lo.numer(), lo.denom(), work_bits).lo,
            ln_reduced_ratio(hi.numer(), hi.denom(), work_bits).hi,
        )
    };
    if k == 0 {
        return Some(ln_m.round_outward(bits));
    }
    let ln2 = ln_two(work_bits);
    Some(
        ln_m.add(&ln2.mul(&Interval::from_int(i128::from(k))))
            .round_outward(bits),
    )
}

fn ln_reduced(m: &Q, bits: u32) -> Interval {
    ln_reduced_ratio(m.numer(), m.denom(), bits)
}

fn ln_reduced_ratio(m_num: &BigInt, m_den: &BigInt, bits: u32) -> Interval {
    let precision = bits + 16;
    let diff = m_num - m_den;
    let negative = diff.is_negative();
    let u_num = diff.abs();
    let u_den = m_num + m_den;
    let ratio_num = &u_num * &u_num;
    let ratio_den = &u_den * &u_den;
    let ratio_shifted = &ratio_num << precision;
    let r_lo = &ratio_shifted / &ratio_den;
    let r_hi = ceil_positive(ratio_shifted, &ratio_den);
    let u_shifted = &u_num << precision;
    let mut lower = &u_shifted / &u_den;
    let mut upper = ceil_positive(u_shifted, &u_den);
    let mut lo = BigInt::zero();
    let mut hi = BigInt::zero();
    let terms = 32 + bits.saturating_sub(INTERVAL_BITS + 24).div_ceil(4);
    for j in 0..terms {
        let divisor = u64::from(2 * j + 1);
        lo += &lower / divisor;
        hi += ceil_positive_u64(upper.clone(), divisor);
        lower = (&lower * &r_lo) >> precision;
        upper = ceil_pow2(&upper * &r_hi, precision);
    }
    // Bound the first omitted power and its geometric tail before restoring the sign.
    hi += ceil_positive(
        upper * &ratio_den,
        &((&ratio_den - &ratio_num) * u64::from(2 * terms + 1)),
    );
    // Multiply by 2 and round from `bits + 16` down to `bits` (net shift right by 15).
    let positive = Interval::new(q_dyadic(lo >> 15, bits), q_dyadic(ceil_pow2(hi, 15), bits));
    if negative { positive.neg() } else { positive }
}

fn ceil_positive(n: BigInt, d: &BigInt) -> BigInt {
    (n + d - 1) / d
}

fn ln_two(bits: u32) -> Interval {
    static STANDARD: OnceLock<Interval> = OnceLock::new();
    if bits == INTERVAL_BITS + 24 {
        STANDARD.get_or_init(|| compute_ln_two(bits)).clone()
    } else {
        compute_ln_two(bits)
    }
}

fn compute_ln_two(bits: u32) -> Interval {
    // ln(2) = 2 * ln(4/3) + ln(9/8), both arguments inside [2/3, 4/3].
    let a = ln_reduced(&q_rat(4, 3), bits + 8);
    let b = ln_reduced(&q_rat(9, 8), bits + 8);
    let two = q_int(2);
    Interval::new(a.lo * &two + b.lo, a.hi * &two + b.hi).round_outward(bits)
}

// ---------------------------------------------------------------------------
// 7-term Interval Taylor Jet (Jet6) + 3-point Gauss-Legendre certified quadrature
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Jet6 {
    pub c: [Interval; 7],
}

impl Jet6 {
    pub fn sin(&self) -> Self {
        self.sin_cos().0
    }
    pub fn cos(&self) -> Self {
        self.sin_cos().1
    }
    pub fn tan(&self) -> Option<Self> {
        let (s, c) = self.sin_cos();
        s.div(&c)
    }
    fn sinh_cosh(&self) -> Option<(Self, Self)> {
        Some(self.paired(self.c[0].sinh()?, self.c[0].cosh()?, true))
    }
    pub fn sinh(&self) -> Option<Self> {
        Some(self.sinh_cosh()?.0)
    }
    pub fn cosh(&self) -> Option<Self> {
        Some(self.sinh_cosh()?.1)
    }
    pub fn tanh(&self) -> Option<Self> {
        let (s, c) = self.sinh_cosh()?;
        s.div(&c)
    }
    pub fn atan(&self) -> Option<Self> {
        self.inverse_jet(Elementary::Atan)
    }
    pub fn asin(&self) -> Option<Self> {
        self.inverse_jet(Elementary::Asin)
    }
    pub fn acos(&self) -> Option<Self> {
        self.inverse_jet(Elementary::Acos)
    }
    pub fn abs(&self) -> Option<Self> {
        if self.c[0].lo.is_positive() {
            Some(self.clone())
        } else if self.c[0].hi.is_negative() {
            Some(self.neg())
        } else {
            None
        }
    }

    fn sin_cos(&self) -> (Self, Self) {
        self.paired(self.c[0].sin(), self.c[0].cos(), false)
    }
    fn inverse_jet(&self, op: Elementary) -> Option<Self> {
        let mut square = self.mul(self);
        square.c[0] = self.c[0].sq();
        let one = Self::constant(Interval::from_int(1));
        let denom = if op == Elementary::Atan {
            one.add(&square)
        } else {
            one.sub(&square).sqrt()?
        };
        let mut du = Self::constant(Interval::from_int(0));
        for j in 1..7 {
            du.c[j - 1] = self.c[j].mul(&Interval::from_int(j as i128));
        }
        let slope = du.div(&denom)?;
        let mut out = Self::constant(op.interval(&self.c[0])?);
        let sign = if op == Elementary::Acos { -1 } else { 1 };
        for j in 1..7 {
            out.c[j] = slope.c[j - 1].mul(&Interval::point(q_rat(sign, j as i128)));
        }
        Some(out)
    }
    fn paired(&self, s0: Interval, c0: Interval, hyperbolic: bool) -> (Self, Self) {
        let mut s = Self::constant(s0);
        let mut c = Self::constant(c0);
        for n in 1..7 {
            for j in 1..=n {
                if self.c[j].is_zero() {
                    continue;
                }
                let term = self.c[j].mul(&Interval::point(q_rat(j as i128, n as i128)));
                s.c[n] = s.c[n].add(&term.mul(&c.c[n - j]));
                let v = term.mul(&s.c[n - j]);
                c.c[n] = if hyperbolic {
                    c.c[n].add(&v)
                } else {
                    c.c[n].sub(&v)
                };
            }
        }
        (s, c)
    }

    pub fn is_constant(&self) -> bool {
        self.c[1..].iter().all(Interval::is_zero)
    }

    pub fn constant(v: Interval) -> Self {
        let z = Interval::point(q_zero());
        Self {
            c: [v, z.clone(), z.clone(), z.clone(), z.clone(), z.clone(), z],
        }
    }

    pub fn var(x: Interval) -> Self {
        let z = Interval::point(q_zero());
        Self {
            c: [
                x,
                Interval::point(q_one()),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z,
            ],
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            c: std::array::from_fn(|i| self.c[i].neg()),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| self.c[i].add(&rhs.c[i])),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| self.c[i].sub(&rhs.c[i])),
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_constant() {
            let s = &self.c[0];
            return Self {
                c: std::array::from_fn(|k| {
                    if rhs.c[k].is_zero() {
                        Interval::point(q_zero())
                    } else {
                        s.mul(&rhs.c[k])
                    }
                }),
            };
        }
        if rhs.is_constant() {
            let s = &rhs.c[0];
            return Self {
                c: std::array::from_fn(|k| {
                    if self.c[k].is_zero() {
                        Interval::point(q_zero())
                    } else {
                        self.c[k].mul(s)
                    }
                }),
            };
        }
        let c = std::array::from_fn(|k| {
            let mut acc = Interval::point(q_zero());
            for j in 0..=k {
                if self.c[j].is_zero() || rhs.c[k - j].is_zero() {
                    continue;
                }
                acc = acc.add(&self.c[j].mul(&rhs.c[k - j]));
            }
            acc
        });
        Self { c }
    }

    pub fn div(&self, rhs: &Self) -> Option<Self> {
        self.div_through(rhs, 6)
    }

    // Each `*_through(order)` recurrence fills coefficients 0..=order exactly as the full jet does
    // and leaves the rest zero: coefficient k reads only coefficients below k.
    fn div_through(&self, rhs: &Self, order: usize) -> Option<Self> {
        let inv_b0 = rhs.c[0].recip()?;
        if rhs.is_constant() {
            return Some(Self {
                c: std::array::from_fn(|k| {
                    if k > order || self.c[k].is_zero() {
                        Interval::point(q_zero())
                    } else {
                        self.c[k].mul(&inv_b0)
                    }
                }),
            });
        }
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        for k in 0..=order {
            let mut sum = self.c[k].clone();
            for j in 1..=k {
                if rhs.c[j].is_zero() || out[k - j].is_zero() {
                    continue;
                }
                sum = sum.sub(&rhs.c[j].mul(&out[k - j]));
            }
            if !sum.is_zero() {
                out[k] = sum.mul(&inv_b0);
            }
        }
        Some(Self { c: out })
    }

    pub fn pow_int(&self, exp: i32) -> Option<Self> {
        if exp == 0 {
            return Some(Self::constant(Interval::point(q_one())));
        }
        if self.is_constant() {
            return Some(Self::constant(self.c[0].pow_int(exp)?));
        }
        if exp < 0 {
            let pos = self.pow_int(exp.checked_neg()?)?;
            return Self::constant(Interval::point(q_one())).div(&pos);
        }
        let mut acc = Self::constant(Interval::point(q_one()));
        let mut base = self.clone();
        let mut e = exp as u32;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        Some(acc)
    }

    pub fn sqrt(&self) -> Option<Self> {
        self.sqrt_through(6)
    }

    fn sqrt_through(&self, order: usize) -> Option<Self> {
        let s0 = self.c[0].sqrt()?;
        if self.is_constant() {
            return Some(Self::constant(s0));
        }
        if s0.contains_zero() {
            return None;
        }
        let two_s0 = s0.mul(&Interval::from_int(2));
        let inv = two_s0.recip()?;
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = s0;
        for k in 1..=order {
            let mut sum = self.c[k].clone();
            for j in 1..k {
                if out[j].is_zero() || out[k - j].is_zero() {
                    continue;
                }
                sum = sum.sub(&out[j].mul(&out[k - j]));
            }
            if !sum.is_zero() {
                out[k] = sum.mul(&inv);
            }
        }
        Some(Self { c: out })
    }

    fn exp_with_c0(&self, e0: Interval) -> Self {
        self.exp_with_c0_through(e0, 6)
    }

    fn exp_with_c0_through(&self, e0: Interval, order: usize) -> Self {
        if self.is_constant() {
            return Self::constant(e0);
        }
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = e0;
        for k in 1..=order {
            let mut sum = Interval::point(q_zero());
            for j in 1..=k {
                if self.c[j].is_zero() || out[k - j].is_zero() {
                    continue;
                }
                let term = self.c[j]
                    .mul(&out[k - j])
                    .mul(&Interval::from_int(j as i128));
                sum = sum.add(&term);
            }
            out[k] = sum.mul(&Interval::point(q_rat(1, k as i128)));
        }
        Self { c: out }
    }

    pub fn exp(&self) -> Self {
        self.exp_with_c0(self.c[0].exp())
    }

    fn exp_through(&self, order: usize) -> Self {
        self.exp_with_c0_through(self.c[0].exp(), order)
    }

    pub(crate) fn try_exp(&self) -> Option<Self> {
        Some(self.exp_with_c0(self.c[0].try_exp()?))
    }

    pub fn ln(&self) -> Option<Self> {
        self.ln_through(6)
    }

    fn ln_through(&self, order: usize) -> Option<Self> {
        let l0 = self.c[0].ln()?;
        if self.is_constant() {
            return Some(Self::constant(l0));
        }
        let inv_a0 = self.c[0].recip()?;
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = l0;
        for k in 1..=order {
            let mut sum = self.c[k].mul(&Interval::from_int(k as i128));
            for j in 1..k {
                let term = self.c[j]
                    .mul(&out[k - j])
                    .mul(&Interval::from_int((k - j) as i128));
                sum = sum.sub(&term);
            }
            out[k] = sum.mul(&inv_a0).mul(&Interval::point(q_rat(1, k as i128)));
        }
        Some(Self { c: out })
    }

    pub fn pow_rat(&self, num: i64, den: i64) -> Option<Self> {
        if den <= 0 {
            return None;
        }
        if den == 1 {
            return self.pow_int(i32::try_from(num).ok()?);
        }
        if den == 2 {
            let root = self.sqrt()?;
            return root.pow_int(i32::try_from(num).ok()?);
        }
        self.pow_constant(&Interval::point(Q::new(
            BigInt::from(num),
            BigInt::from(den),
        )))
    }

    pub(crate) fn pow_constant(&self, p: &Interval) -> Option<Self> {
        self.pow_constant_through(p, 6)
    }

    fn pow_constant_through(&self, p: &Interval, order: usize) -> Option<Self> {
        if self.is_constant() {
            return Some(Self::constant(self.c[0].pow_interval(p)?));
        }
        if self.c[0].lo.is_positive() {
            let log = self.ln_through(order)?.mul(&Self::constant(p.clone()));
            let e0 = log.c[0].try_exp()?;
            return Some(log.exp_with_c0_through(e0, order));
        }
        let value = self.c[0].pow_interval(p)?;
        if p.lo <= q_int(6) {
            return None;
        }

        // For p > 6, x^p has a C^6 extension by zero to the left of x = 0.
        // Compose its Taylor coefficients with the increment of the base jet.
        let mut increment = self.clone();
        increment.c[0] = Interval::from_int(0);
        let mut choose = Interval::from_int(1);
        let mut term = Self::constant(Interval::from_int(1));
        let mut result = Self::constant(value);
        for k in 1..7 {
            let exponent = p.sub(&Interval::from_int(k as i128));
            choose = choose
                .mul(&exponent.add(&Interval::from_int(1)))
                .mul(&Interval::point(q_rat(1, k as i128)));
            term = term.mul(&increment);
            let coefficient = choose.mul(&self.c[0].pow_interval(&exponent)?);
            for j in k..7 {
                result.c[j] = result.c[j].add(&term.c[j].mul(&coefficient));
            }
        }
        Some(result)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RootFailure {
    Uncertified(&'static str),
    /// Proven invalid over every point of the endpoint intervals (e.g. same strict sign at both ends).
    Domain(&'static str),
    /// The work allowance ran out while an integral kept the residual's slope undecided.
    WorkLimit,
}

impl From<&'static str> for RootFailure {
    fn from(detail: &'static str) -> Self {
        Self::Uncertified(detail)
    }
}

const NO_STRICT_SLOPE: &str =
    "could not certify a derivative with one strict sign throughout the bracket";
const OPPOSITE_SIGNS: &str = "could not certify opposite endpoint signs";
const SLOPE_SPLITS: u8 = 5;
/// Integrals in the slope trade panels against cells, so their cells may split further.
const INTEGRAL_SLOPE_SPLITS: u8 = 7;

/// Covers the bracket with closed cells on which the slope has one common strict sign.
/// Undecided cells are refined breadth first, so opposite signs are found before the finest cells.
fn monotone_slope(
    bracket: &Interval,
    slope: &impl Fn(Interval) -> Option<RootSlope>,
) -> Result<RootSlope, RootFailure> {
    let mut pending = VecDeque::from([(bracket.clone(), 0)]);
    let mut certified: Option<RootSlope> = None;
    while let Some((cell, depth)) = pending.pop_front() {
        if !spend_root_work(1) {
            return Err(RootFailure::WorkLimit);
        }
        let outer_integrated = ROOT_INTEGRATED.replace(false);
        let evaluated = slope(cell.clone());
        let integrated = ROOT_INTEGRATED.replace(outer_integrated);
        let splits = match &evaluated {
            Some(d) if !d.first.contains_zero() => {
                let joined = match certified.take() {
                    Some(c) if c.first.lo.is_positive() != d.first.lo.is_positive() => {
                        return Err(NO_STRICT_SLOPE.into());
                    }
                    Some(c) => RootSlope {
                        first: c.first.hull(&d.first),
                        second: c.second.zip(d.second.as_ref()).map(|(a, b)| a.hull(b)),
                    },
                    None => RootSlope {
                        first: d.first.clone(),
                        second: d.second.clone(),
                    },
                };
                certified = Some(joined);
                continue;
            }
            Some(_) if integrated => INTEGRAL_SLOPE_SPLITS,
            _ => SLOPE_SPLITS,
        };
        if root_work_spent() {
            return Err(RootFailure::WorkLimit);
        }
        if depth >= splits {
            return Err(if evaluated.is_some() && integrated {
                RootFailure::WorkLimit
            } else {
                NO_STRICT_SLOPE.into()
            });
        }
        let mid = cell.midpoint();
        let left = (Interval::new(cell.lo.clone(), mid.clone()), depth + 1);
        let right = (Interval::new(mid, cell.hi), depth + 1);
        if evaluated.is_some() {
            pending.extend([left, right]);
        } else {
            // A failed evaluation usually fails again, so reach the finest such cell first.
            pending.push_front(right);
            pending.push_front(left);
        }
    }
    certified.ok_or_else(|| NO_STRICT_SLOPE.into())
}

pub(super) fn certified_root(
    lo: &Interval,
    hi: &Interval,
    residual: impl Fn(Interval) -> Option<Interval>,
    slope: impl Fn(Interval) -> Option<RootSlope>,
) -> Result<Interval, RootFailure> {
    struct Restore;

    impl Drop for Restore {
        fn drop(&mut self) {
            ROOT_WORK.set(None);
        }
    }

    if lo.hi >= hi.lo {
        return Err("bracket endpoints are not strictly ordered".into());
    }
    // Nested roots draw on the allowance of the outermost one.
    let _restore = ROOT_WORK.get().is_none().then(|| {
        ROOT_WORK.set(Some(ROOT_WORK_LIMIT.get()));
        Restore
    });
    let derivative = match monotone_slope(&Interval::new(lo.lo.clone(), hi.hi.clone()), &slope) {
        Ok(derivative) => derivative,
        Err(RootFailure::WorkLimit) => {
            // A residual with one strict sign at both ends has no bracketed root to certify.
            let sign = |x: &Interval| {
                residual(x.clone())
                    .filter(|r| !r.contains_zero())
                    .map(|r| r.lo.is_positive())
            };
            return Err(match (sign(lo), sign(hi)) {
                (Some(a), Some(b)) if a == b => RootFailure::Domain(OPPOSITE_SIGNS),
                _ => RootFailure::WorkLimit,
            });
        }
        Err(failure) => return Err(failure),
    };
    refine_root(lo, hi, &residual, derivative)
}

fn refine_root(
    lo: &Interval,
    hi: &Interval,
    residual: &impl Fn(Interval) -> Option<Interval>,
    derivative: RootSlope,
) -> Result<Interval, RootFailure> {
    let mut bracket = Interval::new(lo.lo.clone(), hi.hi.clone());
    let increasing = derivative.first.lo.is_positive();
    let signed = |x| -> Result<Interval, RootFailure> {
        let fx = residual(x).ok_or("residual is not defined throughout the bracket")?;
        Ok(if increasing { fx } else { fx.neg() })
    };
    let left = signed(lo.clone())?;
    let right = signed(hi.clone())?;
    if left.lo.is_positive() || right.hi.is_negative() {
        return Err(RootFailure::Domain(OPPOSITE_SIGNS));
    }
    if left.hi.is_positive() || right.lo.is_negative() {
        return Err(OPPOSITE_SIGNS.into());
    }
    if left.is_zero() {
        return Ok(lo.clone());
    }
    if right.is_zero() {
        return Ok(hi.clone());
    }

    let target = bracket.width() / q_int(1 << 44);
    let curvature = derivative.second.map(|d| d.abs().hi);
    let derivative = if increasing {
        derivative.first
    } else {
        derivative.first.neg()
    };
    let mut samples = [(lo.clone(), left), (hi.clone(), right)];
    for _ in 0..48 {
        let width = bracket.width();
        if width <= target {
            break;
        }
        let mid = bracket.midpoint();
        let center = Interval::point(mid.clone());
        let fx = signed(center.clone())?;
        let mut slope = derivative.clone();
        if let Some(curvature) = &curvature {
            let current = (center.clone(), fx.clone());
            let [first, second] = &samples;
            for (a, b) in [(first, second), (first, &current), (second, &current)] {
                if let Some(secant) = secant_slope(a, b, &bracket, curvature) {
                    slope = slope
                        .intersection(&secant)
                        .ok_or("inconsistent derivative enclosures")?;
                }
            }
            samples[0] = std::mem::replace(&mut samples[1], current);
        }
        let step = fx.div(&slope).ok_or("derivative enclosure contains zero")?;
        let newton = center.sub(&step);
        bracket.lo = bracket.lo.max(newton.lo);
        bracket.hi = bracket.hi.min(newton.hi);
        if !fx.hi.is_positive() {
            bracket.lo = bracket.lo.max(mid);
        } else if !fx.lo.is_negative() {
            bracket.hi = bracket.hi.min(mid);
        }
        if bracket.lo > bracket.hi {
            return Err("inconsistent root enclosures".into());
        }
        if bracket.width() == width {
            break;
        }
    }
    Ok(bracket)
}

pub(super) struct RootSlope {
    pub(super) first: Interval,
    pub(super) second: Option<Interval>,
}

fn secant_slope(
    (a, fa): &(Interval, Interval),
    (b, fb): &(Interval, Interval),
    bracket: &Interval,
    curvature: &Q,
) -> Option<Interval> {
    let slope = fb.sub(fa).div(&b.sub(a))?;
    // At some point between the samples the derivative equals the secant. The
    // second derivative bounds its change from there to any point in the bracket.
    let distance = a.hull(b).sub(bracket).abs().hi;
    let error = Interval::point(curvature.clone()).mul(&Interval::point(distance));
    Some(slope.add(&Interval::new(-error.hi.clone(), error.hi)))
}

/// When certified quadrature stops refining: once the enclosure `[lo, hi]` of the whole integral satisfies
/// `hi - lo <= abs + rel * max(|lo|, |hi|)`. An absolute width alone is unreachable for a large dimensional
/// integral (a distance in metres) and meaningless for a small one. The tolerance only trades tightness
/// for work: the result encloses the integral at any setting.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct QuadTolerance {
    pub abs: Q,
    pub rel: Q,
}

impl QuadTolerance {
    pub fn standard() -> Self {
        Self {
            abs: Q::new(BigInt::one(), BigInt::from(10u8).pow(18)),
            rel: Q::new(BigInt::one(), BigInt::from(10u8).pow(12)),
        }
    }

    pub fn width_for(&self, total: &Interval) -> Q {
        let (lo, hi) = (total.lo.abs(), total.hi.abs());
        &self.abs + &self.rel * if lo >= hi { lo } else { hi }
    }

    #[doc(hidden)]
    pub fn at_working_precision(&self) -> Self {
        let rel_digits = match interval_bits() {
            bits if bits <= INTERVAL_BITS => return self.clone(),
            bits if bits <= INTERVAL_RETRY_BITS[0] => 16,
            bits if bits <= INTERVAL_RETRY_BITS[1] => 17,
            _ => 18,
        };
        if self != &Self::standard() {
            return self.clone();
        }
        let limit = |digits| Q::new(BigInt::one(), BigInt::from(10u8).pow(digits));
        Self {
            abs: limit(rel_digits + 6),
            rel: limit(rel_digits),
        }
    }
}

const MAX_BISECTIONS: u32 = 24;
const MAX_PANELS: usize = 16_384;
// Count initial panels and both children of every bisection.
const MAX_QUAD_EVALS: usize = 2_048;
const MAX_QUAD_RETRY_EVALS: usize = 96;

struct Panel {
    x0: Q,
    x1: Q,
    depth: u32,
    enclosure: Interval,
    floor: Q,
}

/// A panel enclosure and the width bisection cannot remove: the rule estimate's own width, from
/// interval parameters, interval limits or nested enclosures. Splitting pays only while the remainder
/// exceeds `1 / FLOOR_SHARE` of it.
#[doc(hidden)]
pub struct PanelEnclosure {
    pub enclosure: Interval,
    pub floor: Q,
}

impl From<Interval> for PanelEnclosure {
    fn from(enclosure: Interval) -> Self {
        Self {
            enclosure,
            floor: q_zero(),
        }
    }
}

const FLOOR_SHARE: i128 = 16;

/// Validated composite 3-point Gauss-Legendre quadrature over `[a, b]` with proved Peano remainder
/// `R_panel in (h^7 / 2800) * c6([x_i, x_{i+1}])`, refined to `QuadTolerance::standard()`.
#[doc(hidden)]
pub fn gauss_legendre_3_integrate<F>(a: &Q, b: &Q, panels: usize, f: F) -> Option<Interval>
where
    F: Fn(Jet6) -> Option<Jet6>,
{
    gauss_legendre_3_adaptive(a, b, panels, &QuadTolerance::standard(), &f)
}

/// Bisects, round by round, every panel wider than its share of the tolerance for the current enclosure,
/// until the enclosure meets `tolerance` or refinement reaches its work limits.
#[doc(hidden)]
pub fn gauss_legendre_3_adaptive<F>(
    a: &Q,
    b: &Q,
    initial_panels: usize,
    tolerance: &QuadTolerance,
    f: &F,
) -> Option<Interval>
where
    F: Fn(Jet6) -> Option<Jet6>,
{
    quadrature(
        a,
        b,
        initial_panels,
        tolerance,
        &|x| Some(f(Jet6::constant(x))?.c[0].clone()),
        f,
    )
    .ok()
}

const LEIBNIZ_FIRST_PANELS: i128 = 4;
const LEIBNIZ_MAX_PANELS: usize = 128;
/// A coefficient is settled once its enclosure is this many times narrower than its magnitude.
const LEIBNIZ_SETTLED_RATIO: i128 = 1024;
pub(super) const LEIBNIZ_MOVING_LIMIT: &str = "certified_root cannot differentiate an integral whose limits move with the root variable; substitute t = a + (b - a) * u to integrate over fixed limits";
pub(super) const ROOT_WORK_LIMIT_DETAIL: &str = "certified_root: the slope of an integral in the residual kept both signs when the root's work limit ran out; narrow the bracket";

/// One panel `[u0, u1]` of the unit integration coordinate and the enclosures of its
/// contribution to each Taylor coefficient in the root variable.
struct LeibnizPanel {
    u0: Q,
    u1: Q,
    terms: [Interval; 7],
    /// The width of the midpoint terms of the value and slope, which splitting cannot remove.
    floor: [Q; 2],
}

impl LeibnizPanel {
    fn reducible(&self, k: usize) -> Q {
        (self.terms[k].width() - &self.floor[k]).max(q_zero())
    }
}

/// Leibniz rule for `integral(t in range(lo, hi), f(t, x))` with limits independent of `x`: each
/// Taylor coefficient `g_k` in `x` is integrated separately. `range` encloses the jet in `x` over
/// an interval of `t`, so a panel of width `h` contributes `h * g_k(panel)`. `at` evaluates the
/// integrand at a jet in `t`, from which the panel also gets the midpoint rule
/// `h * g_k(m) + h^3 / 24 * g_k''(panel)` for `k <= 2`, with `g_k''` taken along the unit
/// coordinate. With `t = T + beta * s^2` the coefficient `k + 4` of the integrand is
/// `[s^(k+4)] f + beta * [s^(k+2)] f_t + beta^2 / 2 * g_k'' + ...`, whose odd powers of `beta`
/// cancel between `+beta` and `-beta`. Panels with the most refinable error in the value and
/// slope bisect until that error is below the spread of the midpoint terms or the magnitude.
pub fn leibniz_jet(
    lo: &Interval,
    hi: &Interval,
    range: impl Fn(Interval) -> Option<Jet6>,
    at: impl Fn(Jet6) -> Option<Jet6>,
) -> Result<Jet6, QuadratureFailure> {
    ROOT_INTEGRATED.set(true);
    let span = hi.sub(lo);
    let beta = Some(span.midpoint())
        .filter(|beta| !beta.is_zero())
        .unwrap_or_else(q_one);
    let scale = span.div(&Interval::point(beta.clone())).map(|r| r.sq());
    let evaluate = |f: &dyn Fn() -> Option<Jet6>| spend_root_work(1).then(f).flatten();
    let panel = |u0: Q, u1: Q| -> Result<LeibnizPanel, QuadratureFailure> {
        let h = &u1 - &u0;
        let width = Interval::point(h.clone());
        let cell = lo.interpolate(hi, &Interval::new(u0.clone(), u1.clone()));
        let whole = evaluate(&|| range(cell.clone())).ok_or(QuadratureFailure::Undefined)?;
        let mut terms = std::array::from_fn(|k| whole.c[k].mul(&width));
        let mut floor = [q_zero(), q_zero()];
        let middle = lo.interpolate(hi, &Interval::point((&u0 + &u1) / q_int(2)));
        let directed = |sign: i128| {
            let mut t = Jet6::constant(cell.clone());
            t.c[2] = Interval::point(&beta * q_int(sign));
            evaluate(&|| at(t.clone()))
        };
        let refined = scale.as_ref().and_then(|scale| {
            let mid = evaluate(&|| at(Jet6::constant(middle.clone())))?;
            Some((scale, mid, directed(1)?, directed(-1)?))
        });
        if let Some((scale, mid, up, down)) = refined {
            let cube = Interval::point(h.pow(3) / q_int(24));
            for (k, term) in terms.iter_mut().enumerate().take(3) {
                let curvature = up.c[k + 4]
                    .add(&down.c[k + 4])
                    .sub(&whole.c[k + 4].mul(&Interval::from_int(2)))
                    .mul(scale);
                let value = mid.c[k].mul(&width);
                if let Some(floor) = floor.get_mut(k) {
                    *floor = value.width();
                }
                *term = term
                    .intersection(&value.add(&cube.mul(&curvature)))
                    .ok_or(QuadratureFailure::InconsistentEnclosure)?;
            }
        }
        Ok(LeibnizPanel {
            u0,
            u1,
            terms,
            floor,
        })
    };
    let mut panels = (0..LEIBNIZ_FIRST_PANELS)
        .map(|i| {
            panel(
                q_rat(i, LEIBNIZ_FIRST_PANELS),
                q_rat(i + 1, LEIBNIZ_FIRST_PANELS),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut previous: Option<([Interval; 7], Q)> = None;
    let totals = loop {
        let mut totals: [Interval; 7] = std::array::from_fn(|k| {
            panels
                .iter()
                .fold(Interval::from_int(0), |acc, p| acc.add(&p.terms[k]))
        });
        if let Some((before, _)) = &previous {
            for (total, before) in totals.iter_mut().zip(before) {
                *total = total
                    .intersection(before)
                    .ok_or(QuadratureFailure::InconsistentEnclosure)?;
            }
        }
        // The error each coefficient may keep: a share of its unremovable spread, or of its magnitude.
        let allowed: [Q; 2] = std::array::from_fn(|k| {
            let floor = panels.iter().fold(q_zero(), |acc, p| acc + &p.floor[k]);
            let magnitude = totals[k].lo.abs().max(totals[k].hi.abs());
            (floor / q_int(FLOOR_SHARE)).max(magnitude / q_int(LEIBNIZ_SETTLED_RATIO))
        });
        // Each panel's refinable error relative to what its coefficient may keep; zero once settled.
        let share = |p: &LeibnizPanel| {
            (0..2)
                .filter(|&k| allowed[k].is_positive())
                .map(|k| p.reducible(k) / &allowed[k])
                .fold(q_zero(), Q::max)
        };
        let excess = panels.iter().fold(q_zero(), |acc, p| acc + share(p));
        let stalled = previous
            .as_ref()
            .is_some_and(|(_, before)| &excess * q_int(4) > before * q_int(3));
        let count = q_int(panels.len() as i128);
        let mut splits: Vec<_> = panels
            .iter()
            .enumerate()
            .map(|(index, p)| (index, share(p)))
            .filter(|(_, share)| share * &count > q_one())
            .collect();
        let capacity = LEIBNIZ_MAX_PANELS - panels.len();
        if excess <= q_one() || stalled || splits.is_empty() || capacity == 0 || root_work_spent() {
            break totals;
        }
        if splits.len() > capacity {
            splits.sort_unstable_by(|(i, a), (j, b)| b.cmp(a).then(i.cmp(j)));
            splits.truncate(capacity);
            splits.sort_unstable_by_key(|(index, _)| *index);
        }
        let mut splits = splits.into_iter().map(|(index, _)| index).peekable();
        let mut next = Vec::with_capacity(panels.len() + capacity);
        let mut incomplete = false;
        for (index, p) in panels.into_iter().enumerate() {
            if incomplete || splits.next_if_eq(&index).is_none() {
                next.push(p);
                continue;
            }
            let mid = (&p.u0 + &p.u1) / q_int(2);
            match (panel(p.u0.clone(), mid.clone()), panel(mid, p.u1.clone())) {
                (Ok(left), Ok(right)) => next.extend([left, right]),
                (Err(QuadratureFailure::InconsistentEnclosure), _)
                | (_, Err(QuadratureFailure::InconsistentEnclosure)) => {
                    return Err(QuadratureFailure::InconsistentEnclosure);
                }
                // A narrower panel can fail only when the work allowance runs out.
                _ => {
                    incomplete = true;
                    next.push(p);
                }
            }
        }
        panels = next;
        previous = Some((totals, excess));
    };
    Ok(Jet6 {
        c: std::array::from_fn(|k| totals[k].mul(&span).round_outward(interval_bits())),
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub enum QuadratureFailure {
    Undefined,
    InconsistentEnclosure,
}

impl QuadratureFailure {
    pub const INCONSISTENT_DETAIL: &'static str = "quadrature: refined enclosure is disjoint from its parent enclosure (internal numerical inconsistency)";
}

// The scalar and jet evaluators must interpret the same integrand.
#[doc(hidden)]
pub fn quadrature<S, F>(
    a: &Q,
    b: &Q,
    initial_panels: usize,
    tolerance: &QuadTolerance,
    scalar: &S,
    f: &F,
) -> Result<Interval, QuadratureFailure>
where
    S: Fn(Interval) -> Option<Interval>,
    F: Fn(Jet6) -> Option<Jet6>,
{
    // Consume the predicate before evaluating any nested integrals.
    let stop = QUADRATURE_STOP.take();
    if a == b {
        return Ok(Interval::point(q_zero()));
    }
    let reversed = a > b;
    let (a, b) = if reversed { (b, a) } else { (a, b) };
    let orient = |total: Interval| if reversed { total.neg() } else { total };
    let max_evals = if interval_bits() == INTERVAL_BITS {
        MAX_QUAD_EVALS
    } else {
        MAX_QUAD_RETRY_EVALS
    };
    let budget = QUADRATURE_BUDGET.get();
    let max_evals = budget.map_or(max_evals, |(remaining, limit)| {
        max_evals.min(remaining).min(limit)
    });
    if max_evals == 0 {
        return Err(QuadratureFailure::Undefined);
    }
    let n = initial_panels.clamp(1, max_evals);
    if !spend_quadrature_panels(n) {
        return Err(QuadratureFailure::Undefined);
    }
    let span = b - a;
    let h = &span / q_int(n as i128);
    let rule = GaussLegendre3::new().ok_or(QuadratureFailure::Undefined)?;

    let initial = (0..n)
        .map(|i| (a + &h * q_int(i as i128), a + &h * q_int((i + 1) as i128)))
        .collect();
    let (total, capped) = adaptive_enclosure(
        initial,
        &tolerance.at_working_precision(),
        &QuadLimits {
            max_evals,
            stall_after: if budget.is_some() { 2 } else { 12 },
            retain_on_failure: budget.is_some(),
        },
        |lo, hi| rule.panel(lo, hi, scalar, |panel| f(Jet6::var(panel))),
        |total| {
            stop.as_ref()
                .is_some_and(|decided| decided(&orient(total.round_outward(interval_bits()))))
        },
        |splits| spend_quadrature_panels(2 * splits),
        Interval::add,
    )?;
    if capped {
        QUADRATURE_CAPPED.set(true);
    }
    Ok(orient(total.round_outward(interval_bits())))
}

#[doc(hidden)]
pub struct QuadLimits {
    pub max_evals: usize,
    pub stall_after: u32,
    pub retain_on_failure: bool,
}

#[doc(hidden)]
pub fn quadrature_unit(
    tolerance: &QuadTolerance,
    scalar: impl Fn(Interval) -> Option<Interval>,
    jet: impl Fn(Interval) -> Option<Jet6>,
    budget: impl FnMut(usize) -> bool,
    add: impl Fn(&Interval, &Interval) -> Interval,
) -> Result<Interval, QuadratureFailure> {
    let rule = GaussLegendre3::new().ok_or(QuadratureFailure::Undefined)?;
    let initial = (0..8).map(|i| (q_rat(i, 8), q_rat(i + 1, 8))).collect();
    adaptive_enclosure(
        initial,
        tolerance,
        &QuadLimits {
            max_evals: 2 * MAX_PANELS,
            stall_after: 0,
            retain_on_failure: true,
        },
        |lo, hi| rule.panel(lo, hi, &scalar, &jet),
        |_| false,
        budget,
        add,
    )
    .map(|(total, _)| total)
}

// The flag indicates a work or refinement limit was reached before settling.
#[doc(hidden)]
pub fn adaptive_enclosure(
    initial: Vec<(Q, Q)>,
    tolerance: &QuadTolerance,
    limits: &QuadLimits,
    mut panel: impl FnMut(&Q, &Q) -> Option<PanelEnclosure>,
    stop: impl Fn(&Interval) -> bool,
    mut budget: impl FnMut(usize) -> bool,
    add: impl Fn(&Interval, &Interval) -> Interval,
) -> Result<(Interval, bool), QuadratureFailure> {
    debug_assert!(
        initial.iter().all(|(a, b)| a < b),
        "adaptive_enclosure requires ascending panels"
    );
    let span = &initial.last().ok_or(QuadratureFailure::Undefined)?.1
        - &initial.first().ok_or(QuadratureFailure::Undefined)?.0;
    let mut remaining_evals = limits.max_evals - initial.len();
    let mut make = |x0: Q, x1: Q, depth| {
        let PanelEnclosure { enclosure, floor } = panel(&x0, &x1)?;
        Some(Panel {
            enclosure,
            floor,
            x0,
            x1,
            depth,
        })
    };
    let mut panels = initial
        .into_iter()
        .map(|(a, b)| make(a, b, 0))
        .collect::<Option<Vec<_>>>()
        .ok_or(QuadratureFailure::Undefined)?;
    let stall_ratio = q_rat(3, 4);
    let mut previous: Option<Interval> = None;
    loop {
        let mut total = panels
            .iter()
            .fold(Interval::from_int(0), |acc, p| add(&acc, &p.enclosure));
        // Sound enclosures of one integral always overlap; disjoint ones prove a panel unsound.
        if let Some(prev) = previous {
            total = total
                .intersection(&prev)
                .ok_or(QuadratureFailure::InconsistentEnclosure)?;
        }
        let allowed = tolerance.width_for(&total);
        if q_cmp(&total.width(), &allowed) != std::cmp::Ordering::Greater || stop(&total) {
            return Ok((total, false));
        }
        let capacity = (MAX_PANELS - panels.len()).min(remaining_evals / 2);
        if capacity == 0 {
            return Ok((total, true));
        }
        let mut splits: Vec<_> = panels
            .iter()
            .enumerate()
            .filter_map(|(index, p)| {
                let width = p.enclosure.width();
                (p.depth < MAX_BISECTIONS
                    && q_cmp(
                        &(&width * &span),
                        &(&allowed * q_add_sub_exact(&p.x1, &p.x0, true)),
                    ) == std::cmp::Ordering::Greater
                    && q_cmp(&((&width - &p.floor) * q_int(FLOOR_SHARE)), &p.floor)
                        == std::cmp::Ordering::Greater)
                    .then_some((index, width))
            })
            .collect();
        if splits.len() > capacity {
            splits.sort_unstable_by(|(i, a), (j, b)| q_cmp(b, a).then(i.cmp(j)));
            splits.truncate(capacity);
            splits.sort_unstable_by_key(|(index, _)| *index);
        }
        let count = splits.len();
        if count == 0 || !budget(count) {
            return Ok((total, true));
        }
        remaining_evals -= 2 * count;
        let mut splits = splits.into_iter().map(|(index, _)| index).peekable();
        let mut next = Vec::with_capacity(panels.len() + count);
        for (index, p) in panels.into_iter().enumerate() {
            if splits.next_if_eq(&index).is_none() {
                next.push(p);
                continue;
            }
            let mid = (&p.x0 + &p.x1) / q_int(2);
            let depth = p.depth + 1;
            let Some((mut left, mut right)) = make(p.x0, mid.clone(), depth)
                .and_then(|left| Some((left, make(mid, p.x1, depth)?)))
            else {
                return if limits.retain_on_failure {
                    Ok((total, true))
                } else {
                    Err(QuadratureFailure::Undefined)
                };
            };
            if p.depth >= limits.stall_after
                && q_cmp(
                    &(left.enclosure.width() + right.enclosure.width()),
                    &(&stall_ratio * p.enclosure.width()),
                ) != std::cmp::Ordering::Less
            {
                left.depth = MAX_BISECTIONS;
                right.depth = MAX_BISECTIONS;
            }
            next.extend([left, right]);
        }
        previous = Some(total);
        panels = next;
    }
}

#[derive(Clone)]
#[doc(hidden)]
pub struct GaussLegendre3 {
    #[doc(hidden)]
    pub node_offset: Interval,
    w_edge: Interval,
    w_mid: Interval,
}

impl GaussLegendre3 {
    #[doc(hidden)]
    pub fn new() -> Option<Self> {
        static STANDARD: OnceLock<GaussLegendre3> = OnceLock::new();
        if interval_bits() == INTERVAL_BITS {
            return Some(
                STANDARD
                    .get_or_init(|| Self {
                        node_offset: Interval::point(q_rat(3, 5)).sqrt().expect("sqrt(3/5)"),
                        w_edge: Interval::point(q_rat(5, 9)),
                        w_mid: Interval::point(q_rat(8, 9)),
                    })
                    .clone(),
            );
        }
        Some(Self {
            node_offset: Interval::point(q_rat(3, 5)).sqrt()?,
            w_edge: Interval::point(q_rat(5, 9)),
            w_mid: Interval::point(q_rat(8, 9)),
        })
    }

    pub(super) fn estimate(
        &self,
        x0: &Q,
        x1: &Q,
        scalar: &impl Fn(Interval) -> Option<Interval>,
    ) -> Option<Interval> {
        let panel_h = x1 - x0;
        let hw_iv = Interval::point(&panel_h / q_int(2));
        let mid_iv = Interval::point((x0 + x1) / q_int(2));
        let delta = hw_iv.mul(&self.node_offset);
        let left_node = mid_iv.sub(&delta);
        let right_node = mid_iv.add(&delta);

        let f_l = scalar(left_node)?;
        let f_m = scalar(mid_iv)?;
        let f_r = scalar(right_node)?;
        Some(
            hw_iv.mul(
                &self
                    .w_edge
                    .mul(&f_l)
                    .add(&self.w_mid.mul(&f_m))
                    .add(&self.w_edge.mul(&f_r)),
            ),
        )
    }

    fn panel(
        &self,
        x0: &Q,
        x1: &Q,
        scalar: &impl Fn(Interval) -> Option<Interval>,
        jet: impl Fn(Interval) -> Option<Jet6>,
    ) -> Option<PanelEnclosure> {
        let panel_h = x1 - x0;
        let panel = || Interval::new(x0.clone(), x1.clone());
        jet(panel())
            .and_then(|coefficients| {
                let quad = self.estimate(x0, x1, scalar)?;
                let rem_coeff = Interval::point(panel_h.pow(7) / q_int(2800));
                Some(PanelEnclosure {
                    enclosure: quad.add(&rem_coeff.mul(&coefficients.c[6])),
                    floor: quad.width(),
                })
            })
            // A bounded integrand can lack a sixth derivative at an endpoint.
            .or_else(|| scalar(panel()).map(|iv| iv.mul(&Interval::point(panel_h)).into()))
    }
}

// ---------------------------------------------------------------------------
// Exact rational LDL^T & validated interval quadratic form
// ---------------------------------------------------------------------------

fn bigint_lcm(a: &BigInt, b: &BigInt) -> BigInt {
    if a == b || b.is_one() {
        return a.clone();
    }
    if a.is_one() {
        return b.clone();
    }
    // `Q::new(a, b).denom()` is `b / gcd(a, b)` via `num_bigint`'s binary GCD.
    a * Q::new(a.clone(), b.clone()).denom()
}

fn ldlt_factor_component_rational(
    cov: &[Vec<Q>],
    comp: &[usize],
    l: &mut [Vec<Q>],
    d: &mut [Q],
) -> bool {
    let k = comp.len();
    let mut row_nz: Vec<Vec<usize>> = vec![Vec::new(); k];
    for j in 0..k {
        let cj = comp[j];
        let mut diag = cov[cj][cj].clone();
        let mut ld_row: Vec<(usize, Q)> = Vec::with_capacity(row_nz[j].len());
        for &m in &row_nz[j] {
            let cm = comp[m];
            let ljm = &l[cj][cm];
            let u = ljm * &d[cm];
            diag -= ljm * &u;
            ld_row.push((cm, u));
        }
        if !diag.is_positive() {
            return false;
        }
        d[cj] = diag;
        l[cj][cj] = q_one();
        for i in (j + 1)..k {
            let ci = comp[i];
            let mut sum = cov[ci][cj].clone();
            if !ld_row.is_empty() && !row_nz[i].is_empty() {
                for (cm, u) in &ld_row {
                    if !l[ci][*cm].is_zero() {
                        sum -= &l[ci][*cm] * u;
                    }
                }
            }
            if !sum.is_zero() {
                l[ci][cj] = sum / &d[cj];
                row_nz[i].push(j);
            }
        }
    }
    true
}

/// Fraction-free (Bareiss) exact LDL^T for a connected component scaled by `common_den`:
/// avoids per-element rational GCD inside the O(k^3) elimination loop.
fn ldlt_factor_component_bareiss(
    cov: &[Vec<Q>],
    comp: &[usize],
    common_den: &BigInt,
    l: &mut [Vec<Q>],
    d: &mut [Q],
    forward: Option<&mut Vec<BareissForward>>,
) -> bool {
    let k = comp.len();
    let mut m: Vec<Vec<BigInt>> = Vec::with_capacity(k);
    for (i, &ci) in comp.iter().enumerate() {
        let mut row = Vec::with_capacity(i + 1);
        for &cj in &comp[..=i] {
            let entry = &cov[ci][cj];
            if entry.is_zero() {
                row.push(BigInt::zero());
            } else if entry.denom() == common_den {
                row.push(entry.numer().clone());
            } else {
                row.push(entry.numer() * (common_den / entry.denom()));
            }
        }
        m.push(row);
    }
    let mut prev_pivot = BigInt::one();
    for j in 0..k {
        let pivot = m[j][j].clone();
        if !pivot.is_positive() {
            return false;
        }
        let cj = comp[j];
        d[cj] = Q::new(pivot.clone(), &prev_pivot * common_den);
        l[cj][cj] = q_one();
        for i in (j + 1)..k {
            if !m[i][j].is_zero() {
                l[comp[i]][cj] = Q::new(m[i][j].clone(), pivot.clone());
            }
        }
        if j + 1 < k {
            let col_j: Vec<BigInt> = (j + 1..k).map(|i| m[i][j].clone()).collect();
            let prev_is_one = prev_pivot.is_one();
            for (di, i) in (j + 1..k).enumerate() {
                let mij = &col_j[di];
                let mij_zero = mij.is_zero();
                let row_i = &mut m[i];
                for (dr, r) in (j + 1..=i).enumerate() {
                    let mrj = &col_j[dr];
                    let mir = &row_i[r];
                    if mir.is_zero() && (mij_zero || mrj.is_zero()) {
                        continue;
                    }
                    let num = if mij_zero || mrj.is_zero() {
                        &pivot * mir
                    } else if mir.is_zero() {
                        -(mij * mrj)
                    } else {
                        &pivot * mir - mij * mrj
                    };
                    if prev_is_one {
                        row_i[r] = num;
                    } else {
                        let q = &num / &prev_pivot;
                        debug_assert_eq!(&q * &prev_pivot, num);
                        row_i[r] = q;
                    }
                }
            }
        }
        prev_pivot = pivot;
    }
    if let Some(forward) = forward {
        forward.push(BareissForward {
            rows: comp.to_vec(),
            matrix: m,
        });
    }
    true
}

pub fn ldlt_factor(cov: &[Vec<Q>]) -> Option<(Vec<Vec<Q>>, Vec<Q>)> {
    factor_covariance(cov, None)
}

#[derive(Clone)]
pub(crate) struct BareissForward {
    pub(crate) rows: Vec<usize>,
    matrix: Vec<Vec<BigInt>>,
}

impl BareissForward {
    pub(crate) fn restrict(&self, rows: &[usize]) -> Option<Self> {
        let rows = self
            .rows
            .iter()
            .map(|r| rows.binary_search(r).ok())
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            rows,
            matrix: self.matrix.clone(),
        })
    }

    pub(crate) fn solve(&self, rhs: &[&Q]) -> Option<Vec<Q>> {
        let mut common_den = BigInt::one();
        for r in rhs {
            common_den = bigint_lcm(&common_den, r.denom());
            if common_den.bits() > 512 {
                return None;
            }
        }
        let mut work: Vec<_> = rhs
            .iter()
            .map(|r| r.numer() * (&common_den / r.denom()))
            .collect();
        let one = BigInt::one();
        let mut prev = &one;
        let mut solved = Vec::with_capacity(work.len());
        for j in 0..work.len() {
            // Apply the stored Bareiss eliminations to the augmented column. Before each
            // update, work[j] is the forward solution scaled by the preceding pivot and RHS denominator.
            let pivot = &self.matrix[j][j];
            let (done, pending) = work.split_at_mut(j + 1);
            let z = &done[j];
            solved.push(Q::new(z.clone(), prev * &common_den));
            for (r, row) in pending.iter_mut().zip(&self.matrix[j + 1..]) {
                if r.is_zero() && (z.is_zero() || row[j].is_zero()) {
                    continue;
                }
                let numerator = pivot * &*r - &row[j] * z;
                *r = if prev.is_one() {
                    numerator
                } else {
                    numerator / prev
                };
            }
            prev = pivot;
        }
        Some(solved)
    }
}

type CovarianceFactors = (Vec<Vec<Q>>, Vec<Q>);

pub(crate) fn ldlt_factor_with_forward(
    cov: &[Vec<Q>],
) -> Option<(CovarianceFactors, Vec<BareissForward>)> {
    let mut forward = Vec::new();
    let factors = factor_covariance(cov, Some(&mut forward))?;
    Some((factors, forward))
}

fn factor_covariance(
    cov: &[Vec<Q>],
    mut forward: Option<&mut Vec<BareissForward>>,
) -> Option<CovarianceFactors> {
    let n = cov.len();
    if n == 0 || cov.iter().any(|row| row.len() != n) {
        return None;
    }
    for (i, row_i) in cov.iter().enumerate() {
        for (j, row_j) in cov.iter().enumerate().skip(i + 1) {
            if !q_eq(&row_i[j], &row_j[i]) {
                return None;
            }
        }
    }
    let mut l = vec![vec![q_zero(); n]; n];
    let mut d = vec![q_zero(); n];
    let mut visited = vec![false; n];
    let mut stack = Vec::new();
    for start in 0..n {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        let mut comp = vec![start];
        stack.push(start);
        while let Some(u) = stack.pop() {
            for (v, val) in cov[u].iter().enumerate() {
                if !visited[v] && !val.is_zero() {
                    visited[v] = true;
                    comp.push(v);
                    stack.push(v);
                }
            }
        }
        if comp.len() == 1 {
            let i = comp[0];
            if !cov[i][i].is_positive() {
                return None;
            }
            d[i] = cov[i][i].clone();
            l[i][i] = q_one();
            continue;
        }
        comp.sort_unstable();
        let mut common_den = BigInt::one();
        let mut use_bareiss = true;
        'lcm: for (i, &ci) in comp.iter().enumerate() {
            for &cj in &comp[..=i] {
                let entry = &cov[ci][cj];
                if !entry.is_zero() {
                    common_den = bigint_lcm(&common_den, entry.denom());
                    if common_den.bits() > 512 {
                        use_bareiss = false;
                        break 'lcm;
                    }
                }
            }
        }
        let ok = if use_bareiss {
            ldlt_factor_component_bareiss(
                cov,
                &comp,
                &common_den,
                &mut l,
                &mut d,
                forward.as_deref_mut(),
            )
        } else {
            ldlt_factor_component_rational(cov, &comp, &mut l, &mut d)
        };
        if !ok {
            return None;
        }
    }
    Some((l, d))
}

pub fn ldlt_chi2(cov: &[Vec<Q>], r: &[Q]) -> Option<Q> {
    if cov.len() != r.len() {
        return None;
    }
    let (l, d) = ldlt_factor(cov)?;
    let n = r.len();
    let mut y = vec![q_zero(); n];
    for i in 0..n {
        let mut sum = r[i].clone();
        for j in 0..i {
            sum -= &l[i][j] * &y[j];
        }
        y[i] = sum;
    }
    let mut chi2 = q_zero();
    for i in 0..n {
        chi2 += &y[i] * &y[i] / &d[i];
    }
    Some(chi2)
}

pub fn ldlt_chi2_interval(cov: &[Vec<Q>], r: &[Interval]) -> Option<Interval> {
    if cov.len() != r.len() {
        return None;
    }
    let (l, d) = ldlt_factor(cov)?;
    let n = r.len();
    let mut y: Vec<Interval> = Vec::with_capacity(n);
    for i in 0..n {
        let mut sum = r[i].clone();
        for (j, y_j) in y.iter().enumerate() {
            if !l[i][j].is_zero() {
                sum = sum.sub(&Interval::point(l[i][j].clone()).mul(y_j));
            }
        }
        y.push(sum);
    }
    let mut chi2 = Interval::point(q_zero());
    for i in 0..n {
        let term = y[i].sq().div(&Interval::point(d[i].clone()))?;
        chi2 = chi2.add(&term);
    }
    Some(chi2.round_outward(interval_bits()))
}
