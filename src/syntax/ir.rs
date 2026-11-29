use crate::domain::units::lookup_unit;
use crate::domain::{
    AssumptionKind, ConflictKind, Disposition, ExclusionReason, Finding, Outcome, RefusalReason,
    UnassessedReason, UnresolvedReason,
};
use crate::syntax::ast::{
    Arm, Def, Expr, Goal, Ident, Layer, Method, Param, Path, Pin, Prop, Row, ScopeEntry, Stage,
    StrLit, Type, UnitExpr,
};
use crate::syntax::span::{Span, Spanned};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Frac {
    pub num: i32,
    pub den: i32,
}

impl Frac {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn new(num: i32, den: i32) -> Self {
        assert!(den != 0, "zero denominator in dimension exponent");
        if num == 0 {
            return Self::ZERO;
        }
        let sign = if den < 0 { -1 } else { 1 };
        let g = gcd_i32(num, den).max(1);
        Self {
            num: sign * (num / g),
            den: sign * (den / g),
        }
    }

    pub fn from_int(n: i32) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }
}

impl std::ops::Add for Frac {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        let n =
            i64::from(self.num) * i64::from(other.den) + i64::from(other.num) * i64::from(self.den);
        let d = i64::from(self.den) * i64::from(other.den);
        let g = gcd_i64(n, d).max(1);
        Self::new((n / g) as i32, (d / g) as i32)
    }
}

impl std::ops::Sub for Frac {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        self + Self {
            num: -other.num,
            den: other.den,
        }
    }
}

impl std::ops::Mul for Frac {
    type Output = Self;
    fn mul(self, other: Self) -> Self {
        let n = i64::from(self.num) * i64::from(other.num);
        let d = i64::from(self.den) * i64::from(other.den);
        let g = gcd_i64(n, d).max(1);
        Self::new((n / g) as i32, (d / g) as i32)
    }
}

fn gcd_i32(mut a: i32, mut b: i32) -> i32 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DimRatVec {
    pub l: Frac,
    pub t: Frac,
    pub m: Frac,
    pub mag: Frac,
    pub ent: Frac,
}

impl DimRatVec {
    pub const ZERO: Self = Self {
        l: Frac::ZERO,
        t: Frac::ZERO,
        m: Frac::ZERO,
        mag: Frac::ZERO,
        ent: Frac::ZERO,
    };

    pub const LENGTH: Self = Self {
        l: Frac::ONE,
        ..Self::ZERO
    };
    pub const TIME: Self = Self {
        t: Frac::ONE,
        ..Self::ZERO
    };
    pub const FREQUENCY: Self = Self {
        t: Frac { num: -1, den: 1 },
        ..Self::ZERO
    };
    pub const MASS: Self = Self {
        m: Frac::ONE,
        ..Self::ZERO
    };
    pub const ENERGY: Self = Self {
        l: Frac { num: 2, den: 1 },
        t: Frac { num: -2, den: 1 },
        m: Frac::ONE,
        mag: Frac::ZERO,
        ent: Frac::ZERO,
    };
    pub const MAGNITUDE: Self = Self {
        mag: Frac::ONE,
        ..Self::ZERO
    };
    pub const ENTROPY: Self = Self {
        ent: Frac::ONE,
        ..Self::ZERO
    };

    pub fn is_zero(self) -> bool {
        self == Self::ZERO
    }

    pub fn scale(self, factor: Frac) -> Self {
        Self {
            l: self.l * factor,
            t: self.t * factor,
            m: self.m * factor,
            mag: self.mag * factor,
            ent: self.ent * factor,
        }
    }

    pub fn from_unit_symbol(sym: &str) -> Option<Self> {
        use crate::domain::units::Dimension;
        let def = lookup_unit(sym)?;
        Some(match def.dimension {
            Dimension::Dimensionless => Self::ZERO,
            Dimension::Length => Self::LENGTH,
            Dimension::Time => Self::TIME,
            Dimension::Mass => Self::MASS,
            Dimension::Energy => Self::ENERGY,
            Dimension::Frequency => Self::FREQUENCY,
            Dimension::Magnitude => Self::MAGNITUDE,
            Dimension::Entropy => Self::ENTROPY,
        })
    }

    pub fn from_unit_expr(unit: &UnitExpr) -> Option<Self> {
        let mut acc = Self::ZERO;
        for (ident, exp) in &unit.factors {
            let d = Self::from_unit_symbol(&ident.text)?;
            acc = acc + d.scale(Frac::from_int(i32::from(*exp)));
        }
        Some(acc)
    }
}

impl std::ops::Add for DimRatVec {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            l: self.l + rhs.l,
            t: self.t + rhs.t,
            m: self.m + rhs.m,
            mag: self.mag + rhs.mag,
            ent: self.ent + rhs.ent,
        }
    }
}

impl std::ops::Sub for DimRatVec {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            l: self.l - rhs.l,
            t: self.t - rhs.t,
            m: self.m - rhs.m,
            mag: self.mag - rhs.mag,
            ent: self.ent - rhs.ent,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Dim {
    Known {
        base: DimRatVec,
        sym: BTreeMap<String, DimRatVec>,
        log_scale: bool,
    },
    Any,
}

impl Dim {
    pub fn dimensionless() -> Self {
        Self::Known {
            base: DimRatVec::ZERO,
            sym: BTreeMap::new(),
            log_scale: false,
        }
    }

    pub fn from_vec(base: DimRatVec) -> Self {
        Self::Known {
            base,
            sym: BTreeMap::new(),
            log_scale: false,
        }
    }

    pub fn log_scale() -> Self {
        Self::Known {
            base: DimRatVec::ZERO,
            sym: BTreeMap::new(),
            log_scale: true,
        }
    }

    pub fn is_dimensionless(&self) -> bool {
        match self {
            Self::Any => true,
            Self::Known { base, sym, .. } => base.is_zero() && sym.is_empty(),
        }
    }

    pub fn mul_dim(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Any, _) | (_, Self::Any) => Self::Any,
            (
                Self::Known {
                    base: b1,
                    sym: s1,
                    log_scale: l1,
                },
                Self::Known {
                    base: b2,
                    sym: s2,
                    log_scale: l2,
                },
            ) => {
                let mut sym = s1.clone();
                for (k, v) in s2 {
                    let next = sym.get(k).copied().unwrap_or(DimRatVec::ZERO) + *v;
                    if next.is_zero() {
                        sym.remove(k);
                    } else {
                        sym.insert(k.clone(), next);
                    }
                }
                let base = *b1 + *b2;
                let log_scale = (*l1 || *l2) && base.is_zero() && sym.is_empty();
                Self::Known {
                    base,
                    sym,
                    log_scale,
                }
            }
        }
    }

    pub fn div_dim(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Any, _) | (_, Self::Any) => Self::Any,
            (
                Self::Known {
                    base: b1,
                    sym: s1,
                    log_scale: l1,
                },
                Self::Known {
                    base: b2, sym: s2, ..
                },
            ) => {
                let mut sym = s1.clone();
                for (k, v) in s2 {
                    let next = sym.get(k).copied().unwrap_or(DimRatVec::ZERO) - *v;
                    if next.is_zero() {
                        sym.remove(k);
                    } else {
                        sym.insert(k.clone(), next);
                    }
                }
                let base = *b1 - *b2;
                let log_scale = *l1 && base.is_zero() && sym.is_empty();
                Self::Known {
                    base,
                    sym,
                    log_scale,
                }
            }
        }
    }

    pub fn pow_const(&self, exp: Frac) -> Self {
        match self {
            Self::Any => Self::Any,
            Self::Known { base, sym, .. } => {
                let mut next_sym = BTreeMap::new();
                for (k, v) in sym {
                    let scaled = v.scale(exp);
                    if !scaled.is_zero() {
                        next_sym.insert(k.clone(), scaled);
                    }
                }
                Self::Known {
                    base: base.scale(exp),
                    sym: next_sym,
                    log_scale: false,
                }
            }
        }
    }

    pub fn pow_sym(&self, sym_name: &str) -> Self {
        match self {
            Self::Any => Self::Any,
            Self::Known { base, sym, .. } => {
                if base.is_zero() && sym.is_empty() {
                    return Self::dimensionless();
                }
                if sym.is_empty() {
                    let mut next = BTreeMap::new();
                    next.insert(sym_name.to_string(), *base);
                    Self::Known {
                        base: DimRatVec::ZERO,
                        sym: next,
                        log_scale: false,
                    }
                } else {
                    Self::Any
                }
            }
        }
    }

    pub fn compatible(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Any, _) | (_, Self::Any) => true,
            (
                Self::Known {
                    base: b1,
                    sym: s1,
                    log_scale: l1,
                },
                Self::Known {
                    base: b2,
                    sym: s2,
                    log_scale: l2,
                },
            ) => {
                if b1 == b2 && s1 == s2 {
                    return true;
                }
                if s1.is_empty() && s2.is_empty() {
                    if *l1 && b1.is_zero() && *b2 == DimRatVec::MAGNITUDE {
                        return true;
                    }
                    if *l2 && b2.is_zero() && *b1 == DimRatVec::MAGNITUDE {
                        return true;
                    }
                }
                false
            }
        }
    }

    pub fn unify_additive(&self, other: &Self) -> Option<Self> {
        if !self.compatible(other) {
            return None;
        }
        match (self, other) {
            (Self::Any, x) | (x, Self::Any) => Some(x.clone()),
            (
                Self::Known {
                    base: b1,
                    sym: s1,
                    log_scale: l1,
                },
                Self::Known {
                    base: b2,
                    log_scale: l2,
                    ..
                },
            ) => {
                if *b1 == DimRatVec::MAGNITUDE || *b2 == DimRatVec::MAGNITUDE {
                    Some(Self::from_vec(DimRatVec::MAGNITUDE))
                } else {
                    Some(Self::Known {
                        base: *b1,
                        sym: s1.clone(),
                        log_scale: *l1 || *l2,
                    })
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ArtifactKind {
    Axes,
    Table,
    Matrix,
    LeanCertificate,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxesArtifact {
    pub schema_version: String,
    pub id: String,
    pub items: Vec<AxesItem>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxesItem {
    pub id: String,
    pub role: String,
    pub unit: String,
    pub coordinate: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableArtifact {
    pub schema_version: String,
    pub id: String,
    pub axis_manifest_sha256: String,
    pub columns: Vec<String>,
    pub rows: Vec<TableRow>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableRow {
    pub label: String,
    pub values: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MatrixArtifact {
    pub schema_version: String,
    pub id: String,
    pub axis_manifest_sha256: String,
    pub labels: Vec<String>,
    pub includes: Vec<String>,
    pub entries: Vec<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanCertArtifact {
    pub schema_version: String,
    pub theorem: String,
    pub goal_sha256: String,
    pub toolchain: String,
    pub olean_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoadedArtifact {
    HashHole,
    MissingBytes { expected_sha256: String },
    HashMismatch { expected: String, actual: String },
    InvalidJson { error: String },
    Axes(AxesArtifact, String),
    Table(TableArtifact, String),
    Matrix(MatrixArtifact, String),
    LeanCertificate(LeanCertArtifact, String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservableShape {
    Scalar { role: String, dim: Dim },
    Vector { axes: String, dim: Dim },
}

impl ObservableShape {
    pub fn dim(&self) -> &Dim {
        match self {
            Self::Scalar { dim, .. } | Self::Vector { dim, .. } => dim,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedAssumption {
    pub name: String,
    pub kind: AssumptionKind,
    pub statement: String,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedArtifact {
    pub name: String,
    pub kind: ArtifactKind,
    pub ty: Type,
    pub pins: Vec<Spanned<Pin>>,
    pub sha256: Option<(Option<StrLit>, Span)>,
    pub axes: Option<Path>,
    pub rows: Option<(u64, Span)>,
    pub includes: Vec<Path>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedTable {
    pub name: String,
    pub columns: Vec<Ident>,
    pub rows: Vec<Row>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedNuisance {
    pub name: String,
    pub ty: Type,
    pub prior: Expr,
    pub assuming: Vec<Path>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedObservable {
    pub layer: Layer,
    pub name: String,
    pub ty: Type,
    pub stages: Vec<Spanned<Stage>>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedTheory {
    pub name: String,
    pub params: Vec<Param>,
    pub grants: Vec<Path>,
    pub defs: BTreeMap<String, Def>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedBridge {
    pub name: String,
    pub theory: String,
    pub theory_span: Span,
    pub target: String,
    pub target_span: Span,
    pub arms: Vec<Arm>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedCondition {
    pub name: String,
    pub params: Vec<Param>,
    pub body: Prop,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedDef {
    pub def: Def,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedClaim {
    pub name: String,
    pub goal: Goal,
    pub judges: Vec<Spanned<crate::syntax::ast::Judge>>,
    pub method: Method,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedCompare {
    pub name: String,
    pub observed: Vec<Path>,
    pub model: Expr,
    pub judges: Vec<Spanned<crate::syntax::ast::Judge>>,
    pub method: Method,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedScope {
    pub name: String,
    pub entries: Vec<Spanned<ScopeEntry>>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedOpen {
    pub name: String,
    pub scope: String,
    pub phenomenon: String,
    pub span: Span,
}

#[derive(Debug, Clone, Default)]
pub struct ResolvedProgram {
    pub imports: BTreeSet<String>,
    pub assumptions: BTreeMap<String, ResolvedAssumption>,
    pub artifacts: BTreeMap<String, ResolvedArtifact>,
    pub tables: BTreeMap<String, ResolvedTable>,
    pub nuisances: BTreeMap<String, ResolvedNuisance>,
    pub observables: BTreeMap<String, ResolvedObservable>,
    pub theories: BTreeMap<String, ResolvedTheory>,
    pub defs: BTreeMap<String, ResolvedDef>,
    pub bridges: BTreeMap<String, ResolvedBridge>,
    pub conditions: BTreeMap<String, ResolvedCondition>,
    pub claims: BTreeMap<String, ResolvedClaim>,
    pub compares: BTreeMap<String, ResolvedCompare>,
    pub scopes: BTreeMap<String, ResolvedScope>,
    pub open_obligations: BTreeMap<String, ResolvedOpen>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectationSpec {
    pub class: String,
    pub detail: Option<String>,
    pub by: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ElaboratedProgram {
    pub resolved: ResolvedProgram,
    pub artifacts: BTreeMap<String, LoadedArtifact>,
    pub observable_shapes: BTreeMap<String, ObservableShape>,
    pub expectations: BTreeMap<String, ExpectationSpec>,
    pub ir_sha256: String,
    pub canonical_items: BTreeMap<String, String>,
}

pub fn expectation_matches(finding: &Finding, spec: &ExpectationSpec) -> bool {
    if finding.disposition.class_key() != spec.class {
        return false;
    }
    if let Some(detail) = spec.detail.as_deref() {
        let actual_detail = match &finding.disposition {
            Disposition::Evaluated {
                outcome: Outcome::Conflict { kind, .. },
            } => Some(match kind {
                ConflictKind::ExactWitness => "exact_witness",
                ConflictKind::CertifiedEnclosure => "certified_enclosure",
                ConflictKind::DeclaredBudgetExceeded => "declared_budget_exceeded",
            }),
            Disposition::Blocked { reason, .. } => Some(match reason {
                RefusalReason::MissingBridge => "missing_bridge",
                RefusalReason::MissingAsset => "missing_asset",
                RefusalReason::MissingAssumption => "missing_assumption",
                RefusalReason::DomainViolation => "domain_violation",
                RefusalReason::IncompatibleConditioning => "incompatible_conditioning",
                RefusalReason::UnknownDatasetDependence => "unknown_dataset_dependence",
                RefusalReason::AxisMismatch => "axis_mismatch",
                RefusalReason::NonPositiveDefiniteCovariance => "non_positive_definite_covariance",
                RefusalReason::UnconsumedBias => "unconsumed_bias",
                RefusalReason::BlockedByUpstream => "blocked_by_upstream",
            }),
            Disposition::Unassessed { reason } => Some(match reason {
                UnassessedReason::NoCatalogueEntry => "no_catalogue_entry",
                UnassessedReason::NoApplicableChecker => "no_applicable_checker",
            }),
            Disposition::OutOfScope { reason } => Some(match reason {
                ExclusionReason::OutOfClaimedScope => "out_of_claimed_scope",
                ExclusionReason::RegimeNotApplicable => "regime_not_applicable",
            }),
            Disposition::Evaluated {
                outcome: Outcome::Unresolved { reason, .. },
            } => Some(match reason {
                UnresolvedReason::BoundTooLoose => "bound_too_loose",
                UnresolvedReason::Timeout => "timeout",
                UnresolvedReason::OptimizerInconclusive => "optimizer_inconclusive",
                UnresolvedReason::InsufficientPower => "insufficient_power",
            }),
            _ => None,
        };
        if actual_detail != Some(detail) {
            return false;
        }
    }
    if !spec.by.is_empty() {
        match &finding.disposition {
            Disposition::Blocked { blocked_by, .. } => {
                if spec.by.len() != 1 || blocked_by.as_deref() != Some(spec.by[0].as_str()) {
                    return false;
                }
            }
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. },
            } => {
                if !spec
                    .by
                    .iter()
                    .all(|req| limited_by.iter().any(|l| l == req))
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}
