//! Independent scientific oracle. It must never import `plumb`: every expected number in the
//! spec suite is derived here from first principles with exact rational arithmetic.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[track_caller]
fn overflow() -> ! {
    panic!("HARNESS: oracle i128 overflow")
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).unwrap_or_else(|| overflow())
}

fn add(a: i128, b: i128) -> i128 {
    a.checked_add(b).unwrap_or_else(|| overflow())
}

/// Exact reduced rational with `den > 0` and `gcd(num, den) == 1`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    num: i128,
    den: i128,
}

pub fn rat(num: i128, den: i128) -> Rat {
    Rat::new(num, den)
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    #[track_caller]
    pub fn new(num: i128, den: i128) -> Rat {
        assert!(den != 0, "HARNESS: zero denominator");
        let g = gcd(num, den).max(1);
        let sign = if den < 0 { -1 } else { 1 };
        Rat {
            num: sign * num / g,
            den: sign * den / g,
        }
    }

    pub fn int(n: i128) -> Rat {
        Rat { num: n, den: 1 }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> i128 {
        self.den
    }

    /// Canonical rational (`-3/4`, `200`) or exact decimal (`-1.25`, `2.1e-5`, `1.22e19`).
    pub fn parse(text: &str) -> Option<Rat> {
        let s = text.trim();
        if let Some((n, d)) = s.split_once('/') {
            let n = Rat::parse(n)?;
            let d = Rat::parse(d)?;
            return if d.is_zero() { None } else { Some(n / d) };
        }
        let (mantissa, exp) = match s.find(['e', 'E']) {
            Some(i) => (&s[..i], s[i + 1..].parse::<i32>().ok()?),
            None => (s, 0),
        };
        let (neg, digits) = match mantissa.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, mantissa.strip_prefix('+').unwrap_or(mantissa)),
        };
        let (int_part, frac_part) = digits.split_once('.').unwrap_or((digits, ""));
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
        let mut num: i128 = 0;
        for b in int_part.bytes().chain(frac_part.bytes()) {
            num = num.checked_mul(10)?.checked_add(i128::from(b - b'0'))?;
        }
        let shift = exp.checked_sub(i32::try_from(frac_part.len()).ok()?)?;
        let ten = Rat::int(10);
        let value = Rat::int(if neg { -num } else { num }) * ten.pow(shift);
        Some(value)
    }

    /// Strictly canonical spelling only: exactly what `Display` prints (`0`, `-7`, `-3/4`). Decimals,
    /// signs on positives, leading zeros, unreduced fractions and unit denominators are rejected.
    pub fn parse_canonical(text: &str) -> Option<Rat> {
        let int = |s: &str| -> Option<i128> {
            let digits = s.strip_prefix('-').unwrap_or(s);
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            s.parse().ok()
        };
        let value = match text.split_once('/') {
            Some((n, d)) => {
                let d = int(d)?;
                if d <= 0 {
                    return None;
                }
                Rat::new(int(n)?, d)
            }
            None => Rat::int(int(text)?),
        };
        (value.to_string() == text).then_some(value)
    }

    #[track_caller]
    pub fn dec(text: &str) -> Rat {
        Rat::parse(text).unwrap_or_else(|| panic!("HARNESS: `{text}` is not an exact number"))
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn signum(self) -> i128 {
        self.num.signum()
    }

    pub fn abs(self) -> Rat {
        Rat {
            num: self.num.abs(),
            den: self.den,
        }
    }

    #[track_caller]
    pub fn recip(self) -> Rat {
        Rat::new(self.den, self.num)
    }

    pub fn pow(self, e: i32) -> Rat {
        let base = if e < 0 { self.recip() } else { self };
        let mut out = Rat::ONE;
        for _ in 0..e.unsigned_abs() {
            out = out * base;
        }
        out
    }

    pub fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }

    pub fn is_integer(self) -> bool {
        self.den == 1
    }

    pub fn min(self, other: Rat) -> Rat {
        if self <= other { self } else { other }
    }

    pub fn max(self, other: Rat) -> Rat {
        if self >= other { self } else { other }
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Add for Rat {
    type Output = Rat;
    fn add(self, rhs: Rat) -> Rat {
        let g = gcd(self.den, rhs.den);
        let num = add(mul(self.num, rhs.den / g), mul(rhs.num, self.den / g));
        Rat::new(num, mul(self.den, rhs.den / g))
    }
}

impl Sub for Rat {
    type Output = Rat;
    fn sub(self, rhs: Rat) -> Rat {
        self + (-rhs)
    }
}

impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -self.num,
            den: self.den,
        }
    }
}

impl Mul for Rat {
    type Output = Rat;
    fn mul(self, rhs: Rat) -> Rat {
        let g1 = gcd(self.num, rhs.den).max(1);
        let g2 = gcd(rhs.num, self.den).max(1);
        Rat::new(
            mul(self.num / g1, rhs.num / g2),
            mul(self.den / g2, rhs.den / g1),
        )
    }
}

impl Div for Rat {
    type Output = Rat;
    #[allow(clippy::suspicious_arithmetic_impl)]
    #[track_caller]
    fn div(self, rhs: Rat) -> Rat {
        self * rhs.recip()
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Rat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Rat) -> Ordering {
        (*self - *other).signum().cmp(&0)
    }
}

/// Closed rational interval `[lo, hi]` used for certified enclosures of irrational values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: Rat,
    pub hi: Rat,
}

impl Interval {
    #[track_caller]
    pub fn new(lo: Rat, hi: Rat) -> Interval {
        assert!(lo <= hi, "HARNESS: empty interval [{lo}, {hi}]");
        Interval { lo, hi }
    }

    pub fn point(x: Rat) -> Interval {
        Interval { lo: x, hi: x }
    }

    pub fn width(self) -> Rat {
        self.hi - self.lo
    }

    pub fn contains(self, x: Rat) -> bool {
        self.lo <= x && x <= self.hi
    }

    pub fn contains_interval(self, inner: Interval) -> bool {
        self.lo <= inner.lo && inner.hi <= self.hi
    }

    /// Outward rounding to multiples of `10^-digits`, keeping numerators small.
    pub fn round(self, digits: u32) -> Interval {
        let scale = Rat::int(10).pow(digits as i32);
        let lo = Rat::new((self.lo * scale).floor(), 10i128.pow(digits));
        let hi_scaled = self.hi * scale;
        let hi_floor = hi_scaled.floor();
        let hi_num = if Rat::int(hi_floor) == hi_scaled {
            hi_floor
        } else {
            hi_floor + 1
        };
        Interval::new(lo, Rat::new(hi_num, 10i128.pow(digits)))
    }

    pub fn add(self, o: Interval) -> Interval {
        Interval::new(self.lo + o.lo, self.hi + o.hi)
    }

    pub fn sub(self, o: Interval) -> Interval {
        Interval::new(self.lo - o.hi, self.hi - o.lo)
    }

    pub fn mul(self, o: Interval) -> Interval {
        let c = [
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        ];
        let lo = c.iter().copied().fold(c[0], Rat::min);
        let hi = c.iter().copied().fold(c[0], Rat::max);
        Interval::new(lo, hi)
    }

    #[track_caller]
    pub fn recip(self) -> Interval {
        assert!(
            self.lo.signum() == self.hi.signum() && !self.lo.is_zero(),
            "HARNESS: reciprocal of an interval containing zero"
        );
        Interval::new(self.hi.recip(), self.lo.recip())
    }

    pub fn div(self, o: Interval) -> Interval {
        self.mul(o.recip())
    }

    /// Monotone enclosure of the square root of a non-negative interval.
    pub fn sqrt(self, digits: u32) -> Interval {
        Interval::new(
            sqrt_bracket(self.lo, digits).lo,
            sqrt_bracket(self.hi, digits).hi,
        )
    }
}

fn isqrt(n: i128) -> i128 {
    assert!(n >= 0, "HARNESS: isqrt of a negative number");
    if n < 2 {
        return n;
    }
    let mut x = (n as f64).sqrt() as i128;
    while x.checked_mul(x).is_none_or(|sq| sq > n) {
        x -= 1;
    }
    while (x + 1).checked_mul(x + 1).is_some_and(|sq| sq <= n) {
        x += 1;
    }
    x
}

/// `[s, s + 10^-digits]` containing `sqrt(x)` for rational `x >= 0`.
#[track_caller]
pub fn sqrt_bracket(x: Rat, digits: u32) -> Interval {
    assert!(x.signum() >= 0, "HARNESS: sqrt of a negative rational");
    // floor(x * 10^(2 digits)) = m gives isqrt(m) <= 10^digits * sqrt(x) < isqrt(m) + 1.
    let s = isqrt((x * Rat::int(10).pow(2 * digits as i32)).floor());
    let scale = 10i128.pow(digits);
    Interval::new(Rat::new(s, scale), Rat::new(s + 1, scale))
}

/// Enclosure of `exp(q)` for `|q| <= 1` from the Taylor series with the remainder `3 * |q|^N / N!`.
#[track_caller]
pub fn exp_bracket(q: Rat, terms: u32) -> Interval {
    assert!(q.abs() <= Rat::ONE, "HARNESS: exp_bracket needs |q| <= 1");
    let mut sum = Rat::ZERO;
    let mut term = Rat::ONE;
    for k in 0..terms {
        sum = sum + term;
        term = term * q / Rat::int(i128::from(k) + 1);
    }
    let tail = term.abs() * Rat::int(3);
    Interval::new(sum - tail, sum + tail)
}

/// Exact `chi2 = r^T C^{-1} r` by rational LDL^T; `None` unless `C` is symmetric positive definite.
pub fn ldlt_chi2(cov: &[Vec<Rat>], r: &[Rat]) -> Option<Rat> {
    let n = cov.len();
    assert!(
        r.len() == n && cov.iter().all(|row| row.len() == n),
        "HARNESS: ldlt_chi2 shape mismatch"
    );
    if !(0..n).all(|i| (0..i).all(|j| cov[i][j] == cov[j][i])) {
        return None;
    }
    let mut l = vec![vec![Rat::ZERO; n]; n];
    let mut d = vec![Rat::ZERO; n];
    for j in 0..n {
        let mut s = Rat::ZERO;
        for k in 0..j {
            s = s + l[j][k] * l[j][k] * d[k];
        }
        d[j] = cov[j][j] - s;
        if d[j] <= Rat::ZERO {
            return None;
        }
        l[j][j] = Rat::ONE;
        for i in j + 1..n {
            let mut s = Rat::ZERO;
            for k in 0..j {
                s = s + l[i][k] * l[j][k] * d[k];
            }
            l[i][j] = (cov[i][j] - s) / d[j];
        }
    }
    let mut y = vec![Rat::ZERO; n];
    for i in 0..n {
        let mut s = Rat::ZERO;
        for k in 0..i {
            s = s + l[i][k] * y[k];
        }
        y[i] = r[i] - s;
    }
    Some((0..n).fold(Rat::ZERO, |acc, i| acc + y[i] * y[i] / d[i]))
}

pub fn is_spd(cov: &[Vec<Rat>]) -> bool {
    ldlt_chi2(cov, &vec![Rat::ZERO; cov.len()]).is_some()
}

/// Scalar Gaussian comparison: `(obs - pred)^2 / (sigma_obs^2 + sigma_pred^2)`.
pub fn gaussian_chi2(obs: Rat, sigma_obs: Rat, pred: Rat, sigma_pred: Rat) -> Rat {
    (obs - pred).pow(2) / (sigma_obs.pow(2) + sigma_pred.pow(2))
}

/// Gaussian residual `r` with a deterministic bias `|delta| <= b`. The maximum sits at the vertex
/// `delta = -sign(r) * b`; the minimum is interior (`delta = r`, chi2 = 0) when `|r| <= b` and at the
/// near vertex otherwise. It is never `r^2 / (sigma^2 + b^2)`.
pub fn bounded_chi2_range(r: Rat, sigma: Rat, b: Rat) -> (Rat, Rat) {
    let s2 = sigma.pow(2);
    let near = (r.abs() - b).max(Rat::ZERO);
    (near.pow(2) / s2, (r.abs() + b).pow(2) / s2)
}

pub fn quadrature_chi2(r: Rat, sigma: Rat, b: Rat) -> Rat {
    r.pow(2) / (sigma.pow(2) + b.pow(2))
}

/// Independent Gaussian anchors of one shared mean evaluated at `theta`.
pub fn shared_mean_chi2(ys: &[Rat], sigma: Rat, theta: Rat) -> Rat {
    ys.iter()
        .fold(Rat::ZERO, |acc, &y| acc + (y - theta).pow(2) / sigma.pow(2))
}

/// Dynkin index of the `d`-dimensional irrep of SU(2) with `T(fund) = 1/2`: `(d - 1) d (d + 1) / 12`.
pub fn su2_dynkin_index(d: i128) -> Rat {
    rat((d - 1) * d * (d + 1), 12)
}

/// One left-handed Weyl multiplet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weyl {
    pub label: &'static str,
    pub d3: i128,
    pub d2: i128,
    pub t3: Rat,
    pub t2: Rat,
    pub a3: i128,
    pub y: Rat,
}

pub fn sm_generation() -> Vec<Weyl> {
    let h = rat(1, 2);
    vec![
        Weyl {
            label: "Q_L",
            d3: 3,
            d2: 2,
            t3: h,
            t2: h,
            a3: 1,
            y: rat(1, 6),
        },
        Weyl {
            label: "u_R_c",
            d3: 3,
            d2: 1,
            t3: h,
            t2: Rat::ZERO,
            a3: -1,
            y: rat(-2, 3),
        },
        Weyl {
            label: "d_R_c",
            d3: 3,
            d2: 1,
            t3: h,
            t2: Rat::ZERO,
            a3: -1,
            y: rat(1, 3),
        },
        Weyl {
            label: "L_L",
            d3: 1,
            d2: 2,
            t3: Rat::ZERO,
            t2: h,
            a3: 0,
            y: rat(-1, 2),
        },
        Weyl {
            label: "e_R_c",
            d3: 1,
            d2: 1,
            t3: Rat::ZERO,
            t2: Rat::ZERO,
            a3: 0,
            y: Rat::ONE,
        },
    ]
}

/// Anomaly coefficients in the order of the example's claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Anomalies {
    pub grav_u1: Rat,
    pub u1_cubed: Rat,
    pub su2_su2_u1: Rat,
    pub su3_su3_u1: Rat,
    pub su3_cubed: Rat,
    /// Witten's SU(2) index `sum d3 * 2 * T2`: each doublet adds 1, a quartet 10, a sextet 35.
    pub su2_witten_index: i128,
}

impl Anomalies {
    pub fn by_claim(&self) -> [(&'static str, Rat); 5] {
        [
            ("grav_u1", self.grav_u1),
            ("u1_cubed", self.u1_cubed),
            ("su2_su2_u1", self.su2_su2_u1),
            ("su3_su3_u1", self.su3_su3_u1),
            ("su3_cubed", self.su3_cubed),
        ]
    }

    /// `sum d3 * 2 * T2 mod 2`: the global anomaly is the parity of the index, not a doublet count.
    pub fn witten_residual(&self) -> i128 {
        self.su2_witten_index.rem_euclid(2)
    }

    pub fn witten_ok(&self) -> bool {
        self.witten_residual() == 0
    }
}

pub fn anomalies(fields: &[Weyl]) -> Anomalies {
    let sum = |f: &dyn Fn(&Weyl) -> Rat| fields.iter().fold(Rat::ZERO, |acc, w| acc + f(w));
    Anomalies {
        grav_u1: sum(&|w| Rat::int(w.d3 * w.d2) * w.y),
        u1_cubed: sum(&|w| Rat::int(w.d3 * w.d2) * w.y.pow(3)),
        su2_su2_u1: sum(&|w| Rat::int(w.d3) * w.t2 * w.y),
        su3_su3_u1: sum(&|w| Rat::int(w.d2) * w.t3 * w.y),
        su3_cubed: sum(&|w| Rat::int(w.d2 * w.a3)),
        su2_witten_index: fields
            .iter()
            .map(|w| {
                let twice = Rat::int(2 * w.d3) * w.t2;
                assert!(
                    twice.is_integer(),
                    "HARNESS: {} has a non-integral 2 * T2",
                    w.label
                );
                twice.num()
            })
            .sum(),
    }
}

/// 2HDM bilinears on the curved path `Phi1 = (t, 0)`, `Phi2 = (t - sign * i, 0)`.
pub fn thdm_path(t: Rat, sign: i128) -> [Rat; 4] {
    let two_t2 = Rat::int(2) * t * t;
    [
        two_t2 + Rat::ONE,
        two_t2,
        Rat::int(-2 * sign) * t,
        Rat::int(-1),
    ]
}

pub fn thdm_v(k: [Rat; 4]) -> Rat {
    (k[0] - k[1]).pow(2) + k[2]
}

/// Bounded control `V = K0^2 (1 - k1)^2 + K0 (k1 - 1)`.
pub fn thdm_control_v(k0: Rat, k1: Rat) -> Rat {
    k0 * k0 * (Rat::ONE - k1).pow(2) + k0 * (k1 - Rat::ONE)
}

/// `-J2^2 / (4 J4)` for the bounded control at any `k1 < 1`.
pub fn thdm_control_minimum(k1: Rat) -> Rat {
    let j4 = (Rat::ONE - k1).pow(2);
    let j2 = k1 - Rat::ONE;
    -(j2 * j2) / (Rat::int(4) * j4)
}

/// Larsson's local CHSH bound on coincidence-conditioned correlations.
pub fn larsson_bound(eta: Rat) -> Rat {
    Rat::int(4).min(Rat::int(4) / eta - Rat::int(2))
}

/// Sigma excess `(s - B(eta)) / sigma` of a central CHSH value over Larsson's bound.
pub fn larsson_excess(s: Rat, sigma: Rat, eta: Rat) -> Rat {
    (s - larsson_bound(eta)) / sigma
}

/// Smallest efficiency at which a central `s` can exceed Larsson's bound: `4 / (s + 2)`.
pub fn larsson_threshold(s: Rat) -> Rat {
    Rat::int(4) / (s + Rat::int(2))
}

/// Maximum `|S|` over the 16 deterministic local assignments, for an arbitrary sign pattern.
pub fn chsh_vertex_max(signs: [i128; 4]) -> Rat {
    let mut best = 0;
    for bits in 0..16u32 {
        let v = |i: u32| if bits >> i & 1 == 1 { 1 } else { -1 };
        let (a0, a1, b0, b1) = (v(0), v(1), v(2), v(3));
        let s = signs[0] * a0 * b0 + signs[1] * a0 * b1 + signs[2] * a1 * b0 + signs[3] * a1 * b1;
        best = best.max(s.abs());
    }
    Rat::int(best)
}

/// Schwarzschild static support: enclosure of the maximal excess `(1 - delta)^(-1/2) - 1`.
pub fn schwarzschild_envelope(delta: Rat, digits: u32) -> Interval {
    let root = sqrt_bracket(Rat::ONE / (Rat::ONE - delta), digits);
    Interval::new(root.lo - Rat::ONE, root.hi - Rat::ONE)
}

/// Yukawa point-mass excess `alpha (1 + r / lambda) exp(-r / lambda)` with `r / lambda = rho <= 1`.
pub fn yukawa_excess(alpha: Rat, rho: Rat, terms: u32) -> Interval {
    Interval::point(alpha * (Rat::ONE + rho)).mul(exp_bracket(-rho, terms))
}

/// `B_D / B_B - 1` for the Coulomb-Dirac level `(n, k)` in units of `m_e c^2`, as an enclosure.
pub fn dirac_binding_excess(n: i128, k: i128, alpha: Rat, digits: u32) -> Interval {
    let q = Interval::point(alpha * alpha);
    let root_k = Interval::point(Rat::int(k * k)).sub(q).sqrt(digits);
    let d = Interval::point(Rat::int(n - k)).add(root_k).round(digits);
    let d2 = d.mul(d).round(digits);
    let inner = Interval::point(Rat::ONE).add(q.mul(d2.recip().round(digits)).round(digits));
    let energy = inner.sqrt(digits).recip().round(digits);
    let binding = Interval::point(Rat::ONE).sub(energy);
    let bohr = Interval::point(alpha * alpha / Rat::int(2 * n * n));
    binding.div(bohr).sub(Interval::point(Rat::ONE))
}

pub fn dirac_bohr_bound(alpha: Rat) -> Rat {
    let q = alpha * alpha;
    q / (Rat::ONE - q)
}

/// First-order LIV kernel with constant `H = H0`: integral of `(1 + z)^n / H0` over `[0, z_s]`.
pub fn liv_kernel_const_h(n: i32, z_s: Rat, h0: Rat) -> Rat {
    ((Rat::ONE + z_s).pow(n + 1) - Rat::ONE) / (Rat::int(i128::from(n) + 1) * h0)
}

/// Leading-order propagation delay `t_h - t_l` for constant `H = H0`.
pub fn liv_delay_const_h(
    n: i32,
    s_n: i128,
    e_h: Rat,
    e_l: Rat,
    e_qg: Rat,
    z_s: Rat,
    h0: Rat,
) -> Rat {
    let order = Rat::new(i128::from(n) + 1, 2);
    -(order
        * Rat::int(s_n)
        * ((e_h.pow(n) - e_l.pow(n)) / e_qg.pow(n))
        * liv_kernel_const_h(n, z_s, h0))
}

/// Count of values passing `x < cut`, applying `offset` either before or after the cut.
pub fn truncation_count(
    values: &[Rat],
    offset: Rat,
    cut: Rat,
    select_after_transform: bool,
) -> usize {
    values
        .iter()
        .filter(|&&m| {
            let x = if select_after_transform {
                m - offset
            } else {
                m
            };
            x < cut
        })
        .count()
}
