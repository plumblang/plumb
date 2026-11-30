use crate::syntax::ast::{Decimal, UnitExpr};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub type Q = BigRational;

pub const INTERVAL_BITS: u32 = 80;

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

const MAX_EXP10: u32 = 10_000;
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

fn q_from_decimal_str(text: &str) -> Option<Q> {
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
        Some(Q::from_integer(digits * ten.pow(shift as u32)))
    } else {
        Some(Q::new(digits, ten.pow(shift.unsigned_abs())))
    }
}

pub fn q_from_str(text: &str) -> Option<Q> {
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
/// powers are tracked symbolically and only meet the metre through `pc_si_interval`.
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

/// The parsec in metres, `648000 / pi * 149597870700 m` (IAU 2015 Resolution B2), as `pc_pi_metres() / pi`.
pub fn pc_pi_metres() -> Q {
    q_int(648_000) * q_int(149_597_870_700)
}

pub fn pc_si_interval() -> Interval {
    Interval::point(pc_pi_metres())
        .div(&Interval::pi())
        .expect("pi is bounded away from zero")
}

pub fn unit_symbol_scale(sym: &str) -> Option<UnitScale> {
    let ev_j = Q::new(BigInt::from(1_602_176_634u64), BigInt::from(10u8).pow(28));
    let pc = |n: i128| UnitScale {
        exact: q_int(n),
        pc_pow: 1,
    };
    Some(match sym {
        "pc" => pc(1),
        "kpc" => pc(1_000),
        "Mpc" => pc(1_000_000),
        _ => UnitScale::si(match sym {
            "1" => q_one(),
            "m" => q_one(),
            "km" => q_int(1_000),
            "um" => q_rat(1, 1_000_000),
            "AU" => q_int(149_597_870_700),
            "l_Pl" => Q::new(BigInt::from(1_616_255u64), BigInt::from(10u8).pow(41)),
            "s" => q_one(),
            "d" => q_int(86_400),
            "yr" => q_int(31_557_600),
            "Hz" => q_one(),
            "MHz" => q_int(1_000_000),
            "GHz" => q_int(1_000_000_000),
            "kg" => q_one(),
            "J" => q_one(),
            "eV" => ev_j,
            "MeV" => ev_j * q_int(1_000_000),
            "GeV" => ev_j * q_int(1_000_000_000),
            "TeV" => ev_j * q_int(1_000_000_000_000),
            "mag" => q_one(),
            "K" => q_one(),
            "arcsec" => q_one(),
            "mas" => q_rat(1, 1_000),
            "uas" => q_rat(1, 1_000_000),
            _ => return None,
        }),
    })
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

impl Interval {
    pub fn pi() -> Self {
        Self::new(
            q_from_str("3.14159265358979323846264338327950288").expect("pi lo"),
            q_from_str("3.14159265358979323846264338327950289").expect("pi hi"),
        )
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
        let lo_scaled = (&self.lo * &scale).floor().to_integer();
        let hi_scaled = (&self.hi * &scale).ceil().to_integer();
        Self {
            lo: Q::new(lo_scaled, scale.clone()),
            hi: Q::new(hi_scaled, scale),
        }
    }

    /// Outward-round a computed enclosure to a compact binary denominator (2^34 ~ 1.7e10,
    /// widening by at most ~1.2e-10) so emitted rational endpoints stay small and exact.
    pub fn round_for_measure(&self) -> Self {
        if self.lo.denom().bits() <= 34 && self.hi.denom().bits() <= 34 {
            self.clone()
        } else {
            self.round_outward(34)
        }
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

    pub fn sqrt(&self) -> Option<Self> {
        if self.lo.is_negative() {
            return None;
        }
        let lo = sqrt_point_lo(&self.lo, INTERVAL_BITS);
        let hi = sqrt_point_hi(&self.hi, INTERVAL_BITS);
        Some(Self::new(lo, hi))
    }

    pub fn exp(&self) -> Self {
        let lo = exp_point(&self.lo, INTERVAL_BITS).lo;
        let hi = exp_point(&self.hi, INTERVAL_BITS).hi;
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
        let lo = ln_point(&self.lo, INTERVAL_BITS)?.lo;
        let hi = ln_point(&self.hi, INTERVAL_BITS)?.hi;
        Some(Self::new(lo, hi))
    }

    pub fn log10(&self) -> Option<Self> {
        let num = self.ln()?;
        let den = ln_point(&q_int(10), INTERVAL_BITS)?;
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
        let l = self.ln()?;
        let exponent = Self::point(Q::new(BigInt::from(num), BigInt::from(den)));
        Some(l.mul(&exponent).exp())
    }

    pub fn pow_interval(&self, exp: &Self) -> Option<Self> {
        if exp.is_point()
            && let (Some(n), Some(d)) = (exp.lo.numer().to_i64(), exp.lo.denom().to_i64())
            && d <= 4
        {
            return self.pow_rat(n, d);
        }
        let l = self.ln()?;
        Some(l.mul(exp).exp())
    }

    fn round_if_large(self) -> Self {
        let mag_exp = |q: &Q| -> Option<i64> {
            if q.is_zero() {
                None
            } else {
                Some(q.numer().bits() as i64 - q.denom().bits() as i64)
            }
        };
        let req_bits = match (mag_exp(&self.lo), mag_exp(&self.hi)) {
            (Some(a), Some(b)) => {
                (i64::from(INTERVAL_BITS) - a.max(b)).clamp(i64::from(INTERVAL_BITS), 1024) as u32
            }
            (Some(a), None) | (None, Some(a)) => {
                (i64::from(INTERVAL_BITS) - a).clamp(i64::from(INTERVAL_BITS), 1024) as u32
            }
            (None, None) => INTERVAL_BITS,
        };
        if self.lo.denom().bits() > u64::from(req_bits + 32)
            || self.hi.denom().bits() > u64::from(req_bits + 32)
        {
            self.round_outward(req_bits)
        } else {
            self
        }
    }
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
    // Halve x until r <= 1/2 so Taylor series converges in <= 44 terms beyond 128 bits.
    let mut shifts: u32 = 0;
    let mut r = x.clone();
    let half = q_rat(1, 2);
    while r > half {
        r /= q_int(2);
        shifts += 1;
    }
    let mut sum = q_one();
    let mut term = q_one();
    let order = 44u32;
    for k in 1..=order {
        term = &term * &r / q_int(i128::from(k));
        sum += &term;
    }
    // For 0 <= r <= 1/2, e^r <= 2, so Lagrange remainder 0 <= R <= 2 * r^(order+1) / (order+1)!
    let rem_hi = &term * &r * q_int(2) / q_int(i128::from(order + 1));
    let mut acc = Interval::new(sum.clone(), sum + rem_hi).round_outward(bits + shifts + 16);
    for _ in 0..shifts {
        acc = acc.sq().round_outward(bits + shifts + 16);
    }
    acc.round_outward(bits)
}

fn ln_point(x: &Q, bits: u32) -> Option<Interval> {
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
    // Outward-round m into a compact interval [m_lo, m_hi] before the Taylor series so huge
    // rational inputs like 1e-3000 never slow down the series.
    let m_iv = Interval::point(m).round_outward(work_bits + 16);
    let ln_lo = ln_reduced(&m_iv.lo, work_bits).lo;
    let ln_hi = ln_reduced(&m_iv.hi, work_bits).hi;
    let ln_m = Interval::new(ln_lo, ln_hi);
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
    let u2 = &u * &u;
    let mut sum = q_zero();
    let mut power = u.clone();
    let terms = 32u32;
    for j in 0..terms {
        let denom = i128::from(2 * j + 1);
        sum += &power / q_int(denom);
        power *= &u2;
    }
    let abs_pow = power.abs();
    let rem_denom = q_int(i128::from(2 * terms + 1)) * (&one - &u2);
    let rem = (&abs_pow / rem_denom) * q_int(2);
    let center = sum * q_int(2);
    Interval::new(&center - &rem, center + rem).round_outward(bits)
}

fn ln_two(bits: u32) -> Interval {
    // ln(2) = 2 * ln(4/3) + ln(9/8), both arguments inside [2/3, 4/3].
    let a = ln_reduced(&q_rat(4, 3), bits + 8);
    let b = ln_reduced(&q_rat(9, 8), bits + 8);
    a.mul(&Interval::from_int(2)).add(&b).round_outward(bits)
}

// ---------------------------------------------------------------------------
// 7-term Interval Taylor Jet (Jet6) + 3-point Gauss-Legendre certified quadrature
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Jet6 {
    pub c: [Interval; 7],
}

impl Jet6 {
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
        let l = self.ln()?;
        let scale = Self::constant(Interval::point(Q::new(
            BigInt::from(num),
            BigInt::from(den),
        )));
        Some(l.mul(&scale).exp())
    }
}

/// Validated composite 3-point Gauss-Legendre quadrature over `[a, b]` with proved Peano remainder
/// `R_panel in (h^7 / 2800) * c6([x_i, x_{i+1}])`. Automatically bisects panels until the
/// remainder enclosure meets `target_width` (capped at `max_depth` bisections).
pub fn gauss_legendre_3_integrate<F>(a: &Q, b: &Q, panels: usize, f: F) -> Option<Interval>
where
    F: Fn(Jet6) -> Option<Jet6>,
{
    let target = Q::new(BigInt::one(), BigInt::from(10u64).pow(12));
    gauss_legendre_3_adaptive(a, b, panels, &target, &f)
}

pub fn gauss_legendre_3_adaptive<F>(
    a: &Q,
    b: &Q,
    initial_panels: usize,
    target_width: &Q,
    f: &F,
) -> Option<Interval>
where
    F: Fn(Jet6) -> Option<Jet6>,
{
    if a == b {
        return Some(Interval::point(q_zero()));
    }
    if a > b {
        return Some(gauss_legendre_3_adaptive(b, a, initial_panels, target_width, f)?.neg());
    }
    let n = initial_panels.max(1);
    let h = (b - a) / q_int(n as i128);
    let node_offset = Interval::point(q_rat(3, 5)).sqrt()?;
    let w_edge = Interval::point(q_rat(5, 9));
    let w_mid = Interval::point(q_rat(8, 9));
    let span_total = b - a;

    let mut stack: Vec<(Q, Q, u32)> = Vec::with_capacity(n);
    for i in (0..n).rev() {
        let x0 = a + &h * q_int(i as i128);
        let x1 = a + &h * q_int((i + 1) as i128);
        stack.push((x0, x1, 0));
    }

    let mut total = Interval::point(q_zero());
    while let Some((x0, x1, depth)) = stack.pop() {
        let panel_h = &x1 - &x0;
        let hw = &panel_h / q_int(2);
        let mid = (&x0 + &x1) / q_int(2);
        let hw_iv = Interval::point(hw);
        let mid_iv = Interval::point(mid.clone());
        let delta = hw_iv.mul(&node_offset);
        let left_node = mid_iv.sub(&delta);
        let right_node = mid_iv.add(&delta);

        let f_l = f(Jet6::constant(left_node))?.c[0].clone();
        let f_m = f(Jet6::constant(mid_iv))?.c[0].clone();
        let f_r = f(Jet6::constant(right_node))?.c[0].clone();
        let quad = hw_iv.mul(
            &w_edge
                .mul(&f_l)
                .add(&w_mid.mul(&f_m))
                .add(&w_edge.mul(&f_r)),
        );

        let panel_jet = f(Jet6::var(Interval::new(x0.clone(), x1.clone())))?;
        let rem_coeff = Interval::point(q_pow_i32(&panel_h, 7)? / q_int(2800));
        let rem = rem_coeff.mul(&panel_jet.c[6]);
        let panel_iv = quad.add(&rem);

        let panel_budget = target_width * (&panel_h / &span_total);
        if panel_iv.width() > panel_budget && depth < 12 {
            stack.push((mid.clone(), x1, depth + 1));
            stack.push((x0, mid, depth + 1));
        } else {
            total = total.add(&panel_iv);
        }
    }
    Some(total.round_outward(INTERVAL_BITS))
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
    Some(chi2.round_outward(INTERVAL_BITS))
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
