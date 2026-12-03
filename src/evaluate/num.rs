use crate::domain::data::rational::MAX_EXP10;
pub use crate::domain::data::rational::q_from_str;
use crate::syntax::ast::{Decimal, TypeArg, UnitExpr};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cell::Cell;
use std::sync::OnceLock;

pub type Q = BigRational;

pub const INTERVAL_BITS: u32 = 80;
const MAX_INTERVAL_BITS: u32 = 384;
pub(super) const INTERVAL_RETRY_BITS: [u32; 3] = [160, 256, MAX_INTERVAL_BITS];

type QuadratureStop = Box<dyn Fn(&Interval) -> bool>;

thread_local! {
    static WORKING_BITS: Cell<u32> = const { Cell::new(INTERVAL_BITS) };
    static QUADRATURE_CAPPED: Cell<bool> = const { Cell::new(false) };
    static QUADRATURE_STOP: Cell<Option<QuadratureStop>> = const { Cell::new(None) };
}

fn interval_bits() -> u32 {
    WORKING_BITS.get()
}

fn with_interval_bits<T>(bits: u32, f: impl FnOnce() -> T) -> T {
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

pub(super) fn with_interval_attempt<T>(bits: u32, f: impl FnOnce() -> T) -> (T, bool) {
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

pub(super) fn with_quadrature_stop<T>(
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

/// A unit's exact size in SI, `exact * pc^pc_pow`: the IAU 2015 B2 parsec is `648000 / pi` au, so parsec
/// powers are tracked symbolically and only meet the metre through `pc_si_interval`. Angles are sized in
/// arcseconds, where the radian is the same irrational `648000 / pi` and so is exactly `pc / au`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitScale {
    pub exact: Q,
    pub pc_pow: i32,
}

impl UnitScale {
    pub fn si(exact: Q) -> Self {
        Self { exact, pc_pow: 0 }
    }

    pub fn one() -> Self {
        Self::si(q_one())
    }

    pub fn mul(&self, o: &Self) -> Option<Self> {
        Some(Self {
            exact: &self.exact * &o.exact,
            pc_pow: self.pc_pow.checked_add(o.pc_pow)?,
        })
    }

    pub fn pow(&self, n: i32) -> Option<Self> {
        Some(Self {
            exact: q_pow_i32(&self.exact, n)?,
            pc_pow: self.pc_pow.checked_mul(n)?,
        })
    }

    /// `self / o` as an exact rational, when both carry the same parsec power.
    pub fn ratio(&self, o: &Self) -> Option<Q> {
        (self.pc_pow == o.pc_pow && !o.exact.is_zero()).then(|| &self.exact / &o.exact)
    }

    pub fn si_interval(&self) -> Option<Interval> {
        if self.pc_pow.unsigned_abs() > MAX_POW_INT {
            return None;
        }
        if self.pc_pow == 0 {
            return Some(Interval::point(self.exact.clone()));
        }
        let pc = pc_si_interval();
        let mut acc = Interval::point(self.exact.clone());
        for _ in 0..self.pc_pow.unsigned_abs() {
            acc = if self.pc_pow > 0 {
                acc.mul(&pc)
            } else {
                acc.div(&pc)?
            };
        }
        Some(acc)
    }
}

const AU_METRES: i128 = 149_597_870_700;

/// The parsec in metres, `648000 / pi * 149597870700 m` (IAU 2015 Resolution B2), as `pc_pi_metres() / pi`.
pub fn pc_pi_metres() -> Q {
    q_int(648_000) * q_int(AU_METRES)
}

pub fn pc_si_interval() -> Interval {
    static PC: OnceLock<Interval> = OnceLock::new();
    let compute = || {
        Interval::point(pc_pi_metres())
            .div(&Interval::pi())
            .expect("pi is bounded away from zero")
    };
    if interval_bits() == INTERVAL_BITS {
        PC.get_or_init(compute).clone()
    } else {
        compute()
    }
}

pub fn unit_symbol_scale(sym: &str) -> Option<UnitScale> {
    let ev_j = Q::new(BigInt::from(1_602_176_634u64), BigInt::from(10u8).pow(28));
    let pc = |n: i128| UnitScale {
        exact: q_int(n),
        pc_pow: 1,
    };
    Some(match sym {
        "rad" => UnitScale {
            exact: q_rat(1, AU_METRES),
            pc_pow: 1,
        },
        "pc" => pc(1),
        "kpc" => pc(1_000),
        "Mpc" => pc(1_000_000),
        _ => UnitScale::si(match sym {
            "1" => q_one(),
            "m" => q_one(),
            "km" => q_int(1_000),
            "um" => q_rat(1, 1_000_000),
            "nm" => q_rat(1, 1_000_000_000),
            "cm" => q_rat(1, 100),
            "mm" => q_rat(1, 1_000),
            "fm" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(15)),
            "AU" => q_int(AU_METRES),
            "s" => q_one(),
            "ms" => q_rat(1, 1_000),
            "us" => q_rat(1, 1_000_000),
            "ns" => q_rat(1, 1_000_000_000),
            "d" => q_int(86_400),
            "yr" => q_int(31_557_600),
            "Gyr" => q_int(31_557_600_000_000_000),
            "Hz" => q_one(),
            "kHz" => q_int(1_000),
            "MHz" => q_int(1_000_000),
            "GHz" => q_int(1_000_000_000),
            "kg" => q_one(),
            "g" => q_rat(1, 1_000),
            // (GM)_sun = 1.3271244e20 m^3/s^2 (IAU 2015 B3) over G = 6.67430e-11 m^3/kg/s^2 (CODATA 2022).
            "Msun" => Q::new(
                BigInt::from(13_271_244u64) * BigInt::from(10u8).pow(29),
                BigInt::from(667_430u64),
            ),
            "J" | "N" | "W" | "Pa" | "A" | "C" | "V" | "Ohm" | "T" | "mol" => q_one(),
            "erg" => q_rat(1, 10_000_000),
            "gauss" => q_rat(1, 10_000),
            "barn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(28)),
            "mbarn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(31)),
            "ubarn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(34)),
            "nbarn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(37)),
            "pbarn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(40)),
            "fbarn" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(43)),
            "Jy" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(26)),
            "mJy" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(29)),
            "kJy" => Q::new(BigInt::from(1u8), BigInt::from(10u8).pow(23)),
            "eV" => ev_j,
            "meV" => ev_j / q_int(1_000),
            "keV" => ev_j * q_int(1_000),
            "MeV" => ev_j * q_int(1_000_000),
            "GeV" => ev_j * q_int(1_000_000_000),
            "TeV" => ev_j * q_int(1_000_000_000_000),
            "mag" => q_one(),
            "K" => q_one(),
            "mK" => q_rat(1, 1_000),
            "arcsec" => q_one(),
            "deg" => q_int(3600),
            "mas" => q_rat(1, 1_000),
            "uas" => q_rat(1, 1_000_000),
            _ => return None,
        }),
    })
}

pub(crate) fn type_arg_scale(arg: &TypeArg) -> Option<UnitScale> {
    match arg {
        TypeArg::Unit(unit) => unit_scale(unit),
        TypeArg::Name(path) if path.dotted() == "Dimensionless" => Some(UnitScale::one()),
        _ => None,
    }
}

pub fn unit_scale(unit: &UnitExpr) -> Option<UnitScale> {
    let mut acc = UnitScale::one();
    for (ident, exp) in &unit.factors {
        acc = acc.mul(&unit_symbol_scale(&ident.text)?.pow(i32::from(*exp))?)?;
    }
    Some(acc)
}

// ---------------------------------------------------------------------------
// Validated outward-rounded rational interval arithmetic
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interval {
    pub lo: Q,
    pub hi: Q,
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

    pub(crate) fn compare(&self, op: crate::syntax::ast::CmpOp, b: &Self) -> Option<bool> {
        use crate::syntax::ast::CmpOp::*;
        let disjoint = self.hi < b.lo || self.lo > b.hi;
        let equal = self.is_point() && self == b;
        let (yes, no) = match op {
            Eq => (equal, disjoint),
            Ne => (disjoint, equal),
            Lt => (self.hi < b.lo, self.lo >= b.hi),
            Le => (self.hi <= b.lo, self.lo > b.hi),
            Gt => (self.lo > b.hi, self.hi <= b.lo),
            Ge => (self.lo >= b.hi, self.hi < b.lo),
        };
        if yes {
            Some(true)
        } else if no {
            Some(false)
        } else {
            None
        }
    }
    pub(crate) fn restrict(&self, op: crate::syntax::ast::CmpOp, b: &Q, yes: bool) -> Self {
        use crate::syntax::ast::CmpOp::*;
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
        debug_assert!(lo <= hi, "empty interval");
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

    pub fn is_zero(&self) -> bool {
        self.lo.is_zero() && self.hi.is_zero()
    }

    pub fn is_point(&self) -> bool {
        self.lo == self.hi
    }

    pub fn width(&self) -> Q {
        &self.hi - &self.lo
    }

    pub fn contains_zero(&self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    pub fn round_outward(&self, bits: u32) -> Self {
        let scale = BigInt::one() << bits;
        let down = |n: BigInt, d: &BigInt| {
            if n.is_negative() {
                -ceil_positive(-n, d)
            } else {
                n / d
            }
        };
        let lo_scaled = down(self.lo.numer() << bits, self.lo.denom());
        let hi_scaled = -down((-self.hi.numer()) << bits, self.hi.denom());
        Self {
            lo: Q::new(lo_scaled, scale.clone()),
            hi: Q::new(hi_scaled, scale),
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
            let scale = BigInt::one() << bits;
            let scaled = q * &scale;
            let n = if upper { scaled.ceil() } else { scaled.floor() };
            Q::new(n.to_integer(), scale)
        }
        Self::new(endpoint(&self.lo, false), endpoint(&self.hi, true))
    }

    pub fn hull(&self, other: &Self) -> Self {
        Self {
            lo: if self.lo <= other.lo {
                self.lo.clone()
            } else {
                other.lo.clone()
            },
            hi: if self.hi >= other.hi {
                self.hi.clone()
            } else {
                other.hi.clone()
            },
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
        }
        .round_if_large()
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
        }
        .round_if_large()
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if rhs.is_point() {
            let (lo, hi) = if rhs.lo.is_negative() {
                (&self.hi, &self.lo)
            } else {
                (&self.lo, &self.hi)
            };
            return Self::new(lo * &rhs.lo, hi * &rhs.lo).round_if_large();
        }
        if self.is_point() {
            return rhs.mul(self);
        }
        let products = [
            &self.lo * &rhs.lo,
            &self.lo * &rhs.hi,
            &self.hi * &rhs.lo,
            &self.hi * &rhs.hi,
        ];
        let mut lo = products[0].clone();
        let mut hi = products[0].clone();
        for p in &products[1..] {
            if p < &lo {
                lo = p.clone();
            }
            if p > &hi {
                hi = p.clone();
            }
        }
        Self { lo, hi }.round_if_large()
    }

    pub fn sq(&self) -> Self {
        let a = &self.lo * &self.lo;
        let b = &self.hi * &self.hi;
        let hi = if a >= b { a.clone() } else { b.clone() };
        let lo = if self.contains_zero() {
            q_zero()
        } else if a <= b {
            a
        } else {
            b
        };
        Self { lo, hi }.round_if_large()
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
            hi: if a >= b { a } else { b },
        }
    }

    pub fn min(&self, rhs: &Self) -> Self {
        Self {
            lo: if self.lo <= rhs.lo {
                self.lo.clone()
            } else {
                rhs.lo.clone()
            },
            hi: if self.hi <= rhs.hi {
                self.hi.clone()
            } else {
                rhs.hi.clone()
            },
        }
    }

    pub fn max(&self, rhs: &Self) -> Self {
        Self {
            lo: if self.lo >= rhs.lo {
                self.lo.clone()
            } else {
                rhs.lo.clone()
            },
            hi: if self.hi >= rhs.hi {
                self.hi.clone()
            } else {
                rhs.hi.clone()
            },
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
        let limit = q_int(1024);
        if self.lo.abs() > limit || self.hi.abs() > limit {
            return None;
        }
        Some(self.exp())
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

fn sqrt_point_lo(x: &Q, bits: u32) -> Q {
    if x.is_zero() {
        return q_zero();
    }
    let scale2 = BigInt::one() << (2 * bits);
    let scaled = (x * &scale2).floor().to_integer();
    let r = scaled.sqrt();
    Q::new(r, BigInt::one() << bits)
}

fn sqrt_point_hi(x: &Q, bits: u32) -> Q {
    if x.is_zero() {
        return q_zero();
    }
    let scale2 = BigInt::one() << (2 * bits);
    let scaled = (x * &scale2).ceil().to_integer();
    let r = scaled.sqrt();
    let r = if &r * &r < scaled { r + 1 } else { r };
    Q::new(r, BigInt::one() << bits)
}

fn exp_point(x: &Q, bits: u32) -> Interval {
    if x.is_zero() {
        return Interval::point(q_one());
    }
    if x.is_negative() {
        let pos = exp_point(&(-x), bits);
        return pos.recip().expect("exp is strictly positive");
    }
    // Halve x until r <= 1/2.
    let mut shifts: u32 = 0;
    let mut r = x.clone();
    let half = q_rat(1, 2);
    while r > half {
        r /= q_int(2);
        shifts += 1;
    }
    let precision = bits + shifts + 16;
    let scale = BigInt::one() << precision;
    let mut lower = scale.clone();
    let mut upper = scale.clone();
    let mut sum_lo = lower.clone();
    let mut sum_hi = upper.clone();
    let terms = 44 + bits.saturating_sub(INTERVAL_BITS).div_ceil(6);
    for k in 1..=terms {
        let denominator = r.denom() * k;
        lower = lower * r.numer() / &denominator;
        upper = ceil_positive(upper * r.numer(), &denominator);
        sum_lo += &lower;
        sum_hi += &upper;
    }
    // The nonnegative Taylor tail is at most twice the next term.
    sum_hi += ceil_positive(upper * r.numer() * 2, &(r.denom() * (terms + 1)));
    let mut acc = Interval::new(Q::new(sum_lo, scale.clone()), Q::new(sum_hi, scale));
    for _ in 0..shifts {
        acc = Interval::new(acc.lo.pow(2), acc.hi.pow(2)).round_outward(precision);
    }
    acc.round_outward(bits)
}

// Factor out r for sine so rounding the series preserves the scale near zero.
fn circular_series(r: &Interval, start: i128, bits: u32) -> Interval {
    let scale = BigInt::one() << (bits + 16);
    let factor = r.sq();
    let factor_lo = factor.lo.numer() * &scale / factor.lo.denom();
    let factor_hi = ceil_positive(factor.hi.numer() * &scale, factor.hi.denom());
    let mut lower = scale.clone();
    let mut upper = scale.clone();
    let mut sum_lo = scale.clone();
    let mut sum_hi = scale.clone();
    let terms = 16 + i128::from(bits.saturating_sub(INTERVAL_BITS).div_ceil(10));
    for j in 1..=terms {
        let n = start + 2 * j;
        let divisor = &scale * (n * (n - 1));
        lower = lower * &factor_lo / &divisor;
        upper = ceil_positive(upper * &factor_hi, &divisor);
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
    let error = ceil_positive(upper * factor_hi, &(&scale * (n * (n - 1))));
    let enclosure = Interval::new(
        Q::new(sum_lo - &error, scale.clone()),
        Q::new(sum_hi + error, scale),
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
    let shift_scale = if k >= 0 {
        Q::new(BigInt::one(), BigInt::one() << (k as usize))
    } else {
        Q::from_integer(BigInt::one() << ((-k) as usize))
    };
    let mut m = x * shift_scale;
    let lo_cut = q_rat(2, 3);
    let hi_cut = q_rat(4, 3);
    let two = q_int(2);
    while m > hi_cut {
        m /= &two;
        k += 1;
    }
    while m < lo_cut {
        m *= &two;
        k -= 1;
    }
    let work_bits = bits + 24;
    // Keep simple ratios exact. Bound the series cost for large denominators by rounding outward.
    let ln_m = if m.denom().bits() <= u64::from(work_bits + 16) {
        ln_reduced(&m, work_bits)
    } else {
        let m_iv = Interval::point(m).round_outward(work_bits + 16);
        Interval::new(
            ln_reduced(&m_iv.lo, work_bits).lo,
            ln_reduced(&m_iv.hi, work_bits).hi,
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
    let one = q_one();
    let u = (m - &one) / (m + &one);
    let scale = BigInt::one() << (bits + 16);
    let u_abs = u.abs();
    let ratio = &u_abs * &u_abs;
    let numerator = u_abs.numer() * &scale;
    let mut lower = &numerator / u_abs.denom();
    let mut upper = ceil_positive(numerator, u_abs.denom());
    let mut lo = BigInt::zero();
    let mut hi = BigInt::zero();
    let terms = 32 + bits.saturating_sub(INTERVAL_BITS + 24).div_ceil(4);
    for j in 0..terms {
        let divisor = BigInt::from(2 * j + 1);
        lo += &lower / &divisor;
        hi += ceil_positive(upper.clone(), &divisor);
        lower = lower * ratio.numer() / ratio.denom();
        upper = ceil_positive(upper * ratio.numer(), ratio.denom());
    }
    // Bound the first omitted power and its geometric tail before restoring the sign.
    hi += ceil_positive(
        upper * ratio.denom(),
        &((ratio.denom() - ratio.numer()) * (2 * terms + 1)),
    );
    let positive = Interval::new(Q::new(lo * 2, scale.clone()), Q::new(hi * 2, scale));
    if u.is_negative() {
        positive.neg()
    } else {
        positive
    }
    .round_outward(bits)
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
        let inv_b0 = rhs.c[0].recip()?;
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        for k in 0..7 {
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
        let s0 = self.c[0].sqrt()?;
        if s0.contains_zero() {
            return None;
        }
        let two_s0 = s0.mul(&Interval::from_int(2));
        let inv = two_s0.recip()?;
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = s0;
        for k in 1..7 {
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

    pub fn exp(&self) -> Self {
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = self.c[0].exp();
        for k in 1..7 {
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

    pub fn ln(&self) -> Option<Self> {
        let inv_a0 = self.c[0].recip()?;
        let mut out: [Interval; 7] = std::array::from_fn(|_| Interval::point(q_zero()));
        out[0] = self.c[0].ln()?;
        for k in 1..7 {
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
        if self.c[0].lo.is_positive() {
            let log = self.ln()?.mul(&Self::constant(p.clone()));
            log.c[0].try_exp()?;
            return Some(log.exp());
        }
        let value = self.c[0].pow_interval(p)?;
        if self.c[1..].iter().all(Interval::is_zero) {
            return Some(Self::constant(value));
        }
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

pub(super) fn certified_root(
    lo: &Interval,
    hi: &Interval,
    residual: impl Fn(Interval) -> Option<Interval>,
    slope: impl Fn(Interval) -> Option<Interval>,
) -> Result<Interval, &'static str> {
    fn monotone_slope(
        bracket: &Interval,
        slope: &impl Fn(Interval) -> Option<Interval>,
        depth: u8,
    ) -> Option<Interval> {
        if let Some(d) = slope(bracket.clone())
            && !d.contains_zero()
        {
            return Some(d);
        }
        if depth == 0 {
            return None;
        }
        let mid = (&bracket.lo + &bracket.hi) / q_int(2);
        let left = monotone_slope(
            &Interval::new(bracket.lo.clone(), mid.clone()),
            slope,
            depth - 1,
        )?;
        let right = monotone_slope(&Interval::new(mid, bracket.hi.clone()), slope, depth - 1)?;
        let d = left.hull(&right);
        (!d.contains_zero()).then_some(d)
    }

    if lo.hi >= hi.lo {
        return Err("bracket endpoints are not strictly ordered");
    }
    let mut bracket = Interval::new(lo.lo.clone(), hi.hi.clone());
    let derivative = monotone_slope(&bracket, &slope, 5)
        .ok_or("could not certify a derivative with one strict sign throughout the bracket")?;
    let increasing = derivative.lo.is_positive();
    let signed = |x| {
        let fx = residual(x).ok_or("residual is not defined throughout the bracket")?;
        Ok(if increasing { fx } else { fx.neg() })
    };
    let left = signed(lo.clone())?;
    let right = signed(hi.clone())?;
    if left.hi.is_positive() || right.lo.is_negative() {
        return Err("could not certify opposite endpoint signs");
    }
    if left.is_zero() {
        return Ok(lo.clone());
    }
    if right.is_zero() {
        return Ok(hi.clone());
    }

    let target = bracket.width() / q_int(1 << 44);
    let derivative = if increasing {
        derivative
    } else {
        derivative.neg()
    };
    for _ in 0..48 {
        let width = bracket.width();
        if width <= target {
            break;
        }
        let mid = (&bracket.lo + &bracket.hi) / q_int(2);
        let center = Interval::point(mid.clone());
        let fx = signed(center.clone())?;
        // The same derivative enclosure serves every point and parameter assignment in the bracket.
        let step = fx
            .div(&derivative)
            .ok_or("derivative enclosure contains zero")?;
        let newton = center.sub(&step);
        bracket.lo = bracket.lo.max(newton.lo);
        bracket.hi = bracket.hi.min(newton.hi);
        if !fx.hi.is_positive() {
            bracket.lo = bracket.lo.max(mid);
        } else if !fx.lo.is_negative() {
            bracket.hi = bracket.hi.min(mid);
        }
        if bracket.lo > bracket.hi {
            return Err("inconsistent root enclosures");
        }
        if bracket.width() == width {
            break;
        }
    }
    Ok(bracket)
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

    fn at_working_precision(&self) -> Self {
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
}

/// Validated composite 3-point Gauss-Legendre quadrature over `[a, b]` with proved Peano remainder
/// `R_panel in (h^7 / 2800) * c6([x_i, x_{i+1}])`, refined to `QuadTolerance::standard()`.
#[cfg(test)]
pub(crate) fn gauss_legendre_3_integrate<F>(a: &Q, b: &Q, panels: usize, f: F) -> Option<Interval>
where
    F: Fn(Jet6) -> Option<Jet6>,
{
    gauss_legendre_3_adaptive(a, b, panels, &QuadTolerance::standard(), &f)
}

/// Bisects, round by round, every panel wider than its share of the tolerance for the current enclosure,
/// until the enclosure meets `tolerance` or refinement reaches its work limits.
#[cfg(test)]
pub(crate) fn gauss_legendre_3_adaptive<F>(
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
}

// The scalar and jet evaluators must interpret the same integrand.
pub(super) fn quadrature<S, F>(
    a: &Q,
    b: &Q,
    initial_panels: usize,
    tolerance: &QuadTolerance,
    scalar: &S,
    f: &F,
) -> Option<Interval>
where
    S: Fn(Interval) -> Option<Interval>,
    F: Fn(Jet6) -> Option<Jet6>,
{
    // Consume the predicate before evaluating any nested integrals.
    let stop = QUADRATURE_STOP.take();
    if a == b {
        return Some(Interval::point(q_zero()));
    }
    let reversed = a > b;
    let (a, b) = if reversed { (b, a) } else { (a, b) };
    let orient = |total: Interval| if reversed { total.neg() } else { total };
    let max_evals = if interval_bits() == INTERVAL_BITS {
        MAX_QUAD_EVALS
    } else {
        MAX_QUAD_RETRY_EVALS
    };
    let n = initial_panels.clamp(1, max_evals);
    let span = b - a;
    let h = &span / q_int(n as i128);
    let rule = GaussLegendre3::new()?;

    let initial = (0..n)
        .map(|i| (a + &h * q_int(i as i128), a + &h * q_int((i + 1) as i128)))
        .collect();
    let (total, capped) = adaptive_enclosure(
        initial,
        &tolerance.at_working_precision(),
        &QuadLimits {
            max_evals,
            stall_after: 12,
            retain_on_failure: false,
        },
        |lo, hi| rule.panel(lo, hi, scalar, |panel| f(Jet6::var(panel))),
        |total| {
            stop.as_ref()
                .is_some_and(|decided| decided(&orient(total.round_outward(interval_bits()))))
        },
        |_| true,
        Interval::add,
    )?;
    if capped {
        QUADRATURE_CAPPED.set(true);
    }
    Some(orient(total.round_outward(interval_bits())))
}

struct QuadLimits {
    max_evals: usize,
    stall_after: u32,
    retain_on_failure: bool,
}

pub(super) fn quadrature_unit(
    tolerance: &QuadTolerance,
    scalar: impl Fn(Interval) -> Option<Interval>,
    jet: impl Fn(Interval) -> Option<Jet6>,
    budget: impl FnMut(usize) -> bool,
    add: impl Fn(&Interval, &Interval) -> Interval,
) -> Option<Interval> {
    let rule = GaussLegendre3::new()?;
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
fn adaptive_enclosure(
    initial: Vec<(Q, Q)>,
    tolerance: &QuadTolerance,
    limits: &QuadLimits,
    mut panel: impl FnMut(&Q, &Q) -> Option<Interval>,
    stop: impl Fn(&Interval) -> bool,
    mut budget: impl FnMut(usize) -> bool,
    add: impl Fn(&Interval, &Interval) -> Interval,
) -> Option<(Interval, bool)> {
    debug_assert!(
        initial.iter().all(|(a, b)| a < b),
        "adaptive_enclosure requires ascending panels"
    );
    let span = &initial.last()?.1 - &initial.first()?.0;
    let mut remaining_evals = limits.max_evals - initial.len();
    let mut make = |x0: Q, x1: Q, depth| {
        Some(Panel {
            enclosure: panel(&x0, &x1)?,
            x0,
            x1,
            depth,
        })
    };
    let mut panels = initial
        .into_iter()
        .map(|(a, b)| make(a, b, 0))
        .collect::<Option<Vec<_>>>()?;
    let stall_ratio = q_rat(3, 4);
    let mut previous: Option<Interval> = None;
    loop {
        let mut total = panels
            .iter()
            .fold(Interval::from_int(0), |acc, p| add(&acc, &p.enclosure));
        if let Some(prev) = previous {
            total = Interval::new(total.lo.max(prev.lo), total.hi.min(prev.hi));
        }
        let allowed = tolerance.width_for(&total);
        if total.width() <= allowed || stop(&total) {
            return Some((total, false));
        }
        let capacity = (MAX_PANELS - panels.len()).min(remaining_evals / 2);
        if capacity == 0 {
            return Some((total, true));
        }
        let mut splits: Vec<_> = panels
            .iter()
            .enumerate()
            .filter_map(|(index, p)| {
                let width = p.enclosure.width();
                (p.depth < MAX_BISECTIONS && &width * &span > &allowed * (&p.x1 - &p.x0))
                    .then_some((index, width))
            })
            .collect();
        if splits.len() > capacity {
            splits.sort_unstable_by(|(i, a), (j, b)| b.cmp(a).then(i.cmp(j)));
            splits.truncate(capacity);
            splits.sort_unstable_by_key(|(index, _)| *index);
        }
        let count = splits.len();
        if count == 0 || !budget(count) {
            return Some((total, true));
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
                return limits.retain_on_failure.then_some((total, true));
            };
            if p.depth >= limits.stall_after
                && left.enclosure.width() + right.enclosure.width()
                    >= &stall_ratio * p.enclosure.width()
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

pub(super) struct GaussLegendre3 {
    node_offset: Interval,
    w_edge: Interval,
    w_mid: Interval,
}

impl GaussLegendre3 {
    pub(super) fn new() -> Option<Self> {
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
    ) -> Option<Interval> {
        let panel_h = x1 - x0;
        let panel = || Interval::new(x0.clone(), x1.clone());
        jet(panel())
            .and_then(|coefficients| {
                let quad = self.estimate(x0, x1, scalar)?;
                let rem_coeff = Interval::point(panel_h.pow(7) / q_int(2800));
                Some(quad.add(&rem_coeff.mul(&coefficients.c[6])))
            })
            // A bounded integrand can lack a sixth derivative at an endpoint.
            .or_else(|| scalar(panel()).map(|iv| iv.mul(&Interval::point(panel_h))))
    }
}

// ---------------------------------------------------------------------------
// Exact rational LDL^T & validated interval quadratic form
// ---------------------------------------------------------------------------

pub fn ldlt_factor(cov: &[Vec<Q>]) -> Option<(Vec<Vec<Q>>, Vec<Q>)> {
    let n = cov.len();
    if n == 0 || cov.iter().any(|row| row.len() != n) {
        return None;
    }
    for (i, row_i) in cov.iter().enumerate() {
        for (j, row_j) in cov.iter().enumerate().skip(i + 1) {
            if row_i[j] != row_j[i] {
                return None;
            }
        }
    }
    let mut l = vec![vec![q_zero(); n]; n];
    let mut d = vec![q_zero(); n];
    for j in 0..n {
        let mut diag = cov[j][j].clone();
        for k in 0..j {
            diag -= &l[j][k] * &l[j][k] * &d[k];
        }
        if !diag.is_positive() {
            return None;
        }
        d[j] = diag;
        l[j][j] = q_one();
        for i in (j + 1)..n {
            let mut sum = cov[i][j].clone();
            for k in 0..j {
                sum -= &l[i][k] * &l[j][k] * &d[k];
            }
            l[i][j] = sum / &d[j];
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interval_exponents_use_the_correct_upper_corner_at_zero() {
        let base = |hi| Interval::new(q_zero(), hi);
        let below_one = base(q_rat(1, 2))
            .pow_interval(&Interval::new(q_one(), q_int(10_000)))
            .unwrap();
        assert_eq!(below_one.lo, q_zero());
        assert!(q_rat(1, 2) <= below_one.hi && below_one.hi < q_rat(5001, 10_000));
        let above_one = base(q_int(2))
            .pow_interval(&Interval::new(q_one(), q_int(3)))
            .unwrap();
        assert_eq!(above_one.lo, q_zero());
        assert!(q_int(8) <= above_one.hi && above_one.hi < q_rat(80_001, 10_000));
        assert_eq!(
            base(q_one()).pow_interval(&Interval::point(q_rat(8193, 2))),
            Some(base(q_one()))
        );
        assert!(base(q_one()).pow_interval(&Interval::from_int(0)).is_none());
        assert!(
            base(q_one())
                .pow_interval(&Interval::new(q_int(-1), q_one()))
                .is_none()
        );
    }

    #[test]
    fn certified_quadrature_encloses_flrw_benchmarks() {
        let integrate_flrw = |z_s: &Q, omega_m: &Q| {
            let om_j = Jet6::constant(Interval::point(omega_m.clone()));
            let one = Jet6::constant(Interval::point(q_one()));
            gauss_legendre_3_integrate(&q_zero(), z_s, 8, move |z| {
                let zp1_3 = one.add(&z).pow_int(3)?;
                let e2 = one.add(&om_j.mul(&zp1_3.sub(&one)));
                one.div(&e2.sqrt()?)
            })
        };
        // Einstein-de Sitter: integral_0^3 (1+z)^(-3/2) dz = 1 exactly.
        let eds = integrate_flrw(&q_int(3), &q_one()).unwrap();
        assert!(eds.lo <= q_one() && q_one() <= eds.hi);
        assert!(eds.width() < q_from_str("1e-10").unwrap());

        // LCDM Omega_m = 0.3, z = 1: reference 0.77142706642781...
        let lcdm = integrate_flrw(&q_one(), &q_rat(3, 10)).unwrap();
        let ref_lo = q_from_str("0.7714270664").unwrap();
        let ref_hi = q_from_str("0.7714270665").unwrap();
        assert!(lcdm.lo <= ref_hi && ref_lo <= lcdm.hi);
        assert!(lcdm.width() < q_from_str("1e-11").unwrap());
    }

    fn flrw_distance(scale: &Q, tolerance: &QuadTolerance) -> (Interval, usize) {
        let evaluations = std::cell::Cell::new(0usize);
        let scale_j = Jet6::constant(Interval::point(scale.clone()));
        let om_j = Jet6::constant(Interval::point(q_rat(3, 10)));
        let one = Jet6::constant(Interval::point(q_one()));
        let value = gauss_legendre_3_adaptive(&q_zero(), &q_one(), 8, tolerance, &|z| {
            evaluations.set(evaluations.get() + 1);
            let zp1_3 = one.add(&z).pow_int(3)?;
            let e2 = one.add(&om_j.mul(&zp1_3.sub(&one)));
            scale_j.div(&e2.sqrt()?)
        })
        .unwrap();
        (value, evaluations.get())
    }

    #[test]
    fn quadrature_refinement_is_relative_to_the_size_of_the_integral() {
        let standard = QuadTolerance::standard();
        let ref_lo = q_from_str("0.7714270664").unwrap();
        let ref_hi = q_from_str("0.7714270665").unwrap();
        let (unit, unit_evaluations) = flrw_distance(&q_one(), &standard);
        // 8 panels bisected to the depth cap, as an absolute width forces at 1e26, cost 4 * 8 * 4096.
        assert!(unit_evaluations < 1_000);
        // A Hubble distance in metres, and the same integral in a unit 1e56 times larger.
        for scale in ["1.3e26", "1.3e-30"] {
            let scale = q_from_str(scale).unwrap();
            let (value, evaluations) = flrw_distance(&scale, &standard);
            assert!(value.lo <= &ref_hi * &scale && &ref_lo * &scale <= value.hi);
            assert!(value.width() <= standard.width_for(&value) * q_int(2));
            assert!(
                evaluations <= unit_evaluations,
                "{evaluations} integrand evaluations against {unit_evaluations} at unit scale"
            );
        }
        assert!(unit.width() <= standard.width_for(&unit) * q_int(2));

        // A looser relative tolerance does less work and still encloses.
        let loose = QuadTolerance {
            abs: q_zero(),
            rel: q_rat(1, 1_000),
        };
        let metres = q_from_str("1.3e26").unwrap();
        let (value, evaluations) = flrw_distance(&metres, &loose);
        assert!(evaluations < unit_evaluations);
        assert!(value.lo <= &ref_hi * &metres && &ref_lo * &metres <= value.hi);
    }

    #[test]
    fn quadrature_tolerance_never_admits_a_wide_enclosure() {
        // 1 / x on [1/8, 1] from one panel: the first rounds are far too wide and must keep refining.
        let standard = QuadTolerance::standard();
        let one = Jet6::constant(Interval::point(q_one()));
        let value =
            gauss_legendre_3_adaptive(&q_rat(1, 8), &q_one(), 1, &standard, &|x| one.div(&x))
                .unwrap();
        let ln_8 = Interval::from_int(8).ln().unwrap();
        assert!(value.lo <= ln_8.lo && ln_8.hi <= value.hi);
        assert!(value.width() <= standard.width_for(&value) * q_int(2));

        // An integrand undefined on the range is declined, not enclosed.
        let singular =
            gauss_legendre_3_adaptive(&q_int(-1), &q_one(), 8, &standard, &|x| one.div(&x));
        assert_eq!(singular, None);
    }

    #[test]
    fn every_known_unit_has_a_dimension_and_an_exact_scale() {
        use crate::domain::units::KNOWN_UNITS;
        use crate::syntax::ir::DimRatVec;

        for unit in KNOWN_UNITS {
            assert!(DimRatVec::from_unit_symbol(unit.symbol).is_some());
            let scale = unit_symbol_scale(unit.symbol).unwrap_or_else(|| panic!("{}", unit.symbol));
            assert!(scale.exact.is_positive(), "{}", unit.symbol);
        }
        assert_eq!(unit_symbol_scale("furlong"), None);
        // The radian shares the parsec's irrational factor: 1 rad = (pc / AU) arcsec.
        let radian = unit_symbol_scale("rad").unwrap();
        let parsec_per_au = unit_symbol_scale("pc")
            .unwrap()
            .mul(&unit_symbol_scale("AU").unwrap().pow(-1).unwrap())
            .unwrap();
        assert_eq!(radian, parsec_per_au);
        let arcsec = radian.si_interval().unwrap();
        assert!(arcsec.lo < q_from_str("206264.806247097").unwrap());
        assert!(arcsec.hi > q_from_str("206264.806247096").unwrap());
        assert!(arcsec.width() < q_from_str("1e-15").unwrap());
    }

    #[test]
    fn principal_values_extrema_poles_and_jets() {
        let turn = Interval::pi().mul(&Interval::point(q_rat(1, 2)));
        assert_eq!(turn.sin().hi, q_one());
        assert!(turn.tan().is_none());
        assert!(Interval::new(q_zero(), q_int(2)).tan().is_none());
        assert_eq!(
            Interval::point(q_int(10).pow(100)).sin(),
            Interval::new(-q_one(), q_one())
        );
        let x = Jet6::var(Interval::from_int(0));
        for (op, coefficient) in [
            (Elementary::Sin, q_rat(-1, 6)),
            (Elementary::Tan, q_rat(1, 3)),
            (Elementary::Atan, q_rat(-1, 3)),
            (Elementary::Asin, q_rat(1, 6)),
            (Elementary::Sinh, q_rat(1, 6)),
            (Elementary::Tanh, q_rat(-1, 3)),
        ] {
            let a = op.jet(&x).unwrap();
            assert!(
                a.c[3].lo <= coefficient && coefficient <= a.c[3].hi,
                "{op:?}"
            );
        }
        assert!(
            Elementary::Acos
                .jet(&Jet6::var(Interval::from_int(-1)))
                .is_none()
        );
    }

    #[test]
    fn interval_elementary_functions_enclose_known_values() {
        let s2 = Interval::from_int(2).sqrt().unwrap();
        assert!(&s2.lo * &s2.lo <= q_int(2) && &s2.hi * &s2.hi >= q_int(2));
        let e1 = Interval::from_int(1).exp();
        assert!(e1.lo > q_from_str("2.7182818284").unwrap());
        assert!(e1.hi < q_from_str("2.7182818285").unwrap());
        let l1 = e1.ln().unwrap();
        assert!(l1.lo <= q_one() && q_one() <= l1.hi);
    }

    #[test]
    fn high_precision_refines_transcendental_enclosures() {
        let baseline_pi = Interval::pi();
        let baseline_pc = pc_si_interval();
        let check = |enclosure: Interval, expected: &Q| {
            assert!(enclosure.lo <= *expected && *expected <= enclosure.hi);
            assert!(enclosure.width() < q_from_str("1e-108").unwrap());
        };
        with_interval_bits(384, || {
            let one = Interval::from_int(1);
            let two = Interval::from_int(2);
            let ten = Interval::from_int(10);
            check(two.sqrt().unwrap().sq(), &q_int(2));
            check(one.exp().ln().unwrap(), &q_one());
            check(ten.log10().unwrap(), &q_one());
            check(two.pow_rat(1, 3).unwrap().pow_int(3).unwrap(), &q_int(2));
            check(one.sin().sq().add(&one.cos().sq()), &q_one());
            check(two.atan().unwrap().tan().unwrap(), &q_int(2));
            let pi = Interval::pi();
            assert!(baseline_pi.lo < pi.lo && pi.hi < baseline_pi.hi);
            check(
                pc_si_interval()
                    .mul(&pi)
                    .div(&Interval::point(pc_pi_metres()))
                    .unwrap(),
                &q_one(),
            );
            check(
                GaussLegendre3::new().unwrap().node_offset.sq(),
                &q_rat(3, 5),
            );
        });
        assert_eq!(Interval::pi(), baseline_pi);
        assert_eq!(pc_si_interval(), baseline_pc);
    }

    #[test]
    fn precision_scope_restores_after_nested_panic() {
        assert_eq!(interval_bits(), INTERVAL_BITS);
        let (_, capped) = with_interval_attempt(160, || {
            QUADRATURE_CAPPED.set(true);
            let result = std::panic::catch_unwind(|| {
                with_interval_attempt(256, || {
                    assert_eq!(interval_bits(), 256);
                    assert!(!QUADRATURE_CAPPED.get());
                    panic!("exercise precision scope unwinding");
                });
            });
            assert!(result.is_err());
            assert_eq!(interval_bits(), 160);
        });
        assert!(capped);
        assert_eq!(interval_bits(), INTERVAL_BITS);
        assert!(!QUADRATURE_CAPPED.get());
    }
}

#[cfg(test)]
mod adaptive_tests {
    use super::*;

    #[test]
    fn quadrature_can_stop_when_the_signed_enclosure_decides_the_comparison() {
        let evaluations = Cell::new(0);
        let (value, capped) = with_interval_attempt(INTERVAL_BITS, || {
            with_quadrature_stop(
                |total| total.hi < q_zero(),
                || {
                    quadrature(
                        &q_one(),
                        &q_zero(),
                        8,
                        &QuadTolerance::standard(),
                        &|_| {
                            evaluations.set(evaluations.get() + 1);
                            Some(Interval::new(q_one(), q_int(2)))
                        },
                        &|_| None,
                    )
                    .unwrap()
                },
            )
        });
        assert_eq!(value, Interval::new(q_int(-2), q_int(-1)));
        assert_eq!(evaluations.get(), 8);
        assert!(!capped);
    }

    #[test]
    fn quadrature_uses_remaining_evaluations_on_widest_offending_panel() {
        let mut evaluated = Vec::new();
        let tolerance = QuadTolerance {
            abs: q_zero(),
            rel: q_zero(),
        };
        let (_, capped) = adaptive_enclosure(
            (0..3).map(|i| (q_int(i), q_int(i + 1))).collect(),
            &tolerance,
            &QuadLimits {
                max_evals: 5,
                stall_after: 12,
                retain_on_failure: false,
            },
            |a, b| {
                evaluated.push((a.clone(), b.clone()));
                let scale = if a < &q_one() { q_one() } else { q_int(2) };
                Some(Interval::new(q_zero(), scale * (b - a)))
            },
            |_| false,
            |_| true,
            Interval::add,
        )
        .unwrap();
        assert!(capped);
        assert_eq!(evaluated.len(), 5);
        assert_eq!(
            evaluated[3..],
            [(q_one(), q_rat(3, 2)), (q_rat(3, 2), q_int(2))]
        );
    }

    #[test]
    fn higher_precision_never_relaxes_a_tighter_tolerance() {
        let standard = QuadTolerance::standard();
        let tighter = QuadTolerance {
            abs: q_from_str("1e-50").unwrap(),
            rel: q_from_str("1e-14").unwrap(),
        };
        assert_eq!(standard.at_working_precision(), standard);
        with_interval_bits(160, || {
            let effective = standard.at_working_precision();
            assert!(effective.abs < standard.abs && effective.rel < standard.rel);
            assert_eq!(tighter.at_working_precision(), tighter);
        });
    }

    #[test]
    fn quadrature_resolves_steep_endpoint_past_twelve_bisections() {
        let constant = |n| Jet6::constant(Interval::point(n));
        let scale = q_rat(1, 100_000);
        let deepest = Cell::new(0);
        let tolerance = QuadTolerance::standard();
        let integral = gauss_legendre_3_adaptive(&q_zero(), &q_one(), 1, &tolerance, &|x| {
            let width = x.c[0].width();
            if !width.is_zero() {
                deepest.set(deepest.get().max(width.denom().bits()));
            }
            constant(q_one()).div(&x.add(&constant(scale.clone())))
        })
        .unwrap();
        let reference = Interval::from_int(100_001).ln().unwrap();
        assert!(integral.lo <= reference.lo && reference.hi <= integral.hi);
        assert!(integral.width() <= tolerance.width_for(&integral));
        // A dyadic panel beyond depth twelve has denominator > 2^12.
        assert!(deepest.get() > 13);
    }

    #[test]
    fn parameter_width_dominated_quadrature_freezes_after_one_bisection() {
        let parameter = Interval::new(q_one(), q_int(2));
        let mut splits = 0;
        let result = quadrature_unit(
            &QuadTolerance {
                abs: q_zero(),
                rel: q_rat(1, 1 << 40),
            },
            |_| Some(parameter.clone()),
            |_| Some(Jet6::constant(parameter.clone())),
            |count| {
                splits += count;
                true
            },
            Interval::add,
        )
        .unwrap();
        assert_eq!(splits, 8);
        assert_eq!(result, parameter);
    }
}
