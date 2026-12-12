use crate::ast::{
    Arm, Coordinate, Def, Domain, Expr, ExprKind, Goal, HduPin, Ident, Layer, Method, Ode, Param,
    Path, Pin, Prop, Row, ScopeEntry, Stage, StrLit, Type, TypeArg, UnitExpr,
};
use crate::span::{Span, Spanned};
use plumb_domain::data::{csv, fits};
use plumb_domain::units::fold_unit_text;
use plumb_domain::{
    AssumptionKind, ConflictKind, Disposition, ExclusionReason, Finding, Outcome, RefusalReason,
    UnassessedReason, UnresolvedReason,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// An exact dimension exponent. `i32` parts keep a `DimRatVec` small on the type checker's recursive stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Frac {
    pub num: i32,
    pub den: i32,
}

impl Frac {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn try_new(num: i64, den: i64) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u64(num.unsigned_abs(), den.unsigned_abs()).max(1);
        let n = i128::from(num) / i128::from(g);
        let d = i128::from(den) / i128::from(g);
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        Some(Self {
            num: i32::try_from(n).ok()?,
            den: i32::try_from(d).ok()?,
        })
    }

    pub fn new(num: i64, den: i64) -> Self {
        Self::try_new(num, den).expect("invalid dimension exponent fraction")
    }

    pub fn from_int(n: i32) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn checked_add(self, other: Self) -> Option<Self> {
        let n = i128::from(self.num)
            .checked_mul(i128::from(other.den))?
            .checked_add(i128::from(other.num).checked_mul(i128::from(self.den))?)?;
        let d = i128::from(self.den).checked_mul(i128::from(other.den))?;
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()).max(1);
        let n = n / (g as i128);
        let d = d / (g as i128);
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        Some(Self {
            num: i32::try_from(n).ok()?,
            den: i32::try_from(d).ok()?,
        })
    }

    pub fn checked_sub(self, other: Self) -> Option<Self> {
        let neg = other.num.checked_neg()?;
        self.checked_add(Self {
            num: neg,
            den: other.den,
        })
    }

    pub fn checked_mul(self, other: Self) -> Option<Self> {
        let n = i128::from(self.num).checked_mul(i128::from(other.num))?;
        let d = i128::from(self.den).checked_mul(i128::from(other.den))?;
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()).max(1);
        let n = n / (g as i128);
        let d = d / (g as i128);
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        Some(Self {
            num: i32::try_from(n).ok()?,
            den: i32::try_from(d).ok()?,
        })
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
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
    pub temp: Frac,
    pub angle: Frac,
    pub current: Frac,
    pub amount: Frac,
}

impl DimRatVec {
    pub const ZERO: Self = Self {
        l: Frac::ZERO,
        t: Frac::ZERO,
        m: Frac::ZERO,
        mag: Frac::ZERO,
        temp: Frac::ZERO,
        angle: Frac::ZERO,
        current: Frac::ZERO,
        amount: Frac::ZERO,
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
    pub const ENERGY: Self = Self::mechanical(2, -2, 1);
    pub const MAGNITUDE: Self = Self {
        mag: Frac::ONE,
        ..Self::ZERO
    };
    pub const TEMPERATURE: Self = Self {
        temp: Frac::ONE,
        ..Self::ZERO
    };
    pub const ANGLE: Self = Self {
        angle: Frac::ONE,
        ..Self::ZERO
    };
    pub const CURRENT: Self = Self {
        current: Frac::ONE,
        ..Self::ZERO
    };
    pub const AMOUNT: Self = Self {
        amount: Frac::ONE,
        ..Self::ZERO
    };
    pub const CHARGE: Self = Self::electromagnetic(0, 1, 0, 1);
    pub const FORCE: Self = Self::mechanical(1, -2, 1);
    pub const POWER: Self = Self::mechanical(2, -3, 1);
    pub const PRESSURE: Self = Self::mechanical(-1, -2, 1);
    pub const AREA: Self = Self::mechanical(2, 0, 0);
    pub const SPECTRAL_FLUX_DENSITY: Self = Self::mechanical(0, -2, 1);
    pub const ELECTRIC_POTENTIAL: Self = Self::electromagnetic(2, -3, 1, -1);
    pub const RESISTANCE: Self = Self::electromagnetic(2, -3, 1, -2);
    pub const MAGNETIC_FLUX_DENSITY: Self = Self::electromagnetic(0, -2, 1, -1);

    const fn mechanical(l: i32, t: i32, m: i32) -> Self {
        Self::electromagnetic(l, t, m, 0)
    }

    const fn electromagnetic(l: i32, t: i32, m: i32, current: i32) -> Self {
        Self {
            l: Frac { num: l, den: 1 },
            t: Frac { num: t, den: 1 },
            m: Frac { num: m, den: 1 },
            current: Frac {
                num: current,
                den: 1,
            },
            ..Self::ZERO
        }
    }

    pub fn is_zero(self) -> bool {
        self == Self::ZERO
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(Self {
            l: self.l.checked_add(rhs.l)?,
            t: self.t.checked_add(rhs.t)?,
            m: self.m.checked_add(rhs.m)?,
            mag: self.mag.checked_add(rhs.mag)?,
            temp: self.temp.checked_add(rhs.temp)?,
            angle: self.angle.checked_add(rhs.angle)?,
            current: self.current.checked_add(rhs.current)?,
            amount: self.amount.checked_add(rhs.amount)?,
        })
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        Some(Self {
            l: self.l.checked_sub(rhs.l)?,
            t: self.t.checked_sub(rhs.t)?,
            m: self.m.checked_sub(rhs.m)?,
            mag: self.mag.checked_sub(rhs.mag)?,
            temp: self.temp.checked_sub(rhs.temp)?,
            angle: self.angle.checked_sub(rhs.angle)?,
            current: self.current.checked_sub(rhs.current)?,
            amount: self.amount.checked_sub(rhs.amount)?,
        })
    }

    pub fn checked_scale(self, factor: Frac) -> Option<Self> {
        Some(Self {
            l: self.l.checked_mul(factor)?,
            t: self.t.checked_mul(factor)?,
            m: self.m.checked_mul(factor)?,
            mag: self.mag.checked_mul(factor)?,
            temp: self.temp.checked_mul(factor)?,
            angle: self.angle.checked_mul(factor)?,
            current: self.current.checked_mul(factor)?,
            amount: self.amount.checked_mul(factor)?,
        })
    }

    pub fn from_unit_symbol(units: &Units, sym: &str) -> Option<Self> {
        if sym == "1" {
            return Some(Self::ZERO);
        }
        Some(units.get(sym)?.dimension)
    }

    pub fn from_unit_expr(units: &Units, unit: &UnitExpr) -> Option<Self> {
        Self::from_factors(unit, |name| Self::from_unit_symbol(units, name))
    }

    pub fn from_unit_text(units: &Units, text: &str) -> Option<Self> {
        fold_unit_text(text, Self::ZERO, |sum, sym, power| {
            sum.checked_add(
                Self::from_unit_symbol(units, sym)?.checked_scale(Frac::from_int(power))?,
            )
        })
    }

    pub(crate) fn from_factors(
        unit: &UnitExpr,
        mut dimension: impl FnMut(&str) -> Option<Self>,
    ) -> Option<Self> {
        let mut acc = Self::ZERO;
        for (ident, exp) in &unit.factors {
            let d = dimension(&ident.text)?;
            acc = acc.checked_add(d.checked_scale(Frac::from_int(i32::from(*exp)))?)?;
        }
        Some(acc)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Dim {
    Known {
        base: DimRatVec,
        sym: BTreeMap<String, DimRatVec>,
        log_scale: bool,
    },
    Array {
        len: usize,
        element: Box<Dim>,
    },
    Any,
}

impl Dim {
    pub(crate) fn array(len: usize, element: Self) -> Self {
        Self::Array {
            len,
            element: Box::new(element),
        }
    }

    pub(crate) fn is_array(&self) -> bool {
        matches!(self, Self::Array { .. })
    }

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
            Self::Array { .. } => false,
            Self::Known { base, sym, .. } => base.is_zero() && sym.is_empty(),
        }
    }

    pub fn mul_dim(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Array { .. }, Self::Array { .. }) => Self::Any,
            (Self::Array { len, element }, r) | (r, Self::Array { len, element }) => {
                Self::array(*len, element.mul_dim(r))
            }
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
                let Some(base) = b1.checked_add(*b2) else {
                    return Self::Any;
                };
                let mut sym = s1.clone();
                for (k, v) in s2 {
                    let Some(next) = sym
                        .get(k)
                        .copied()
                        .unwrap_or(DimRatVec::ZERO)
                        .checked_add(*v)
                    else {
                        return Self::Any;
                    };
                    if next.is_zero() {
                        sym.remove(k);
                    } else {
                        sym.insert(k.clone(), next);
                    }
                }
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
            (Self::Array { .. }, Self::Array { .. }) => Self::Any,
            (Self::Array { len, element }, r) => Self::array(*len, element.div_dim(r)),
            (_, Self::Array { .. }) => Self::Any,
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
                let Some(base) = b1.checked_sub(*b2) else {
                    return Self::Any;
                };
                let mut sym = s1.clone();
                for (k, v) in s2 {
                    let Some(next) = sym
                        .get(k)
                        .copied()
                        .unwrap_or(DimRatVec::ZERO)
                        .checked_sub(*v)
                    else {
                        return Self::Any;
                    };
                    if next.is_zero() {
                        sym.remove(k);
                    } else {
                        sym.insert(k.clone(), next);
                    }
                }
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
            Self::Any | Self::Array { .. } => Self::Any,
            Self::Known { base, sym, .. } => {
                let Some(base) = base.checked_scale(exp) else {
                    return Self::Any;
                };
                let mut next_sym = BTreeMap::new();
                for (k, v) in sym {
                    let Some(scaled) = v.checked_scale(exp) else {
                        return Self::Any;
                    };
                    if !scaled.is_zero() {
                        next_sym.insert(k.clone(), scaled);
                    }
                }
                Self::Known {
                    base,
                    sym: next_sym,
                    log_scale: false,
                }
            }
        }
    }

    pub fn pow_sym(&self, sym_name: &str) -> Self {
        match self {
            Self::Any | Self::Array { .. } => Self::Any,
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
            (Self::Array { len: n, element: a }, Self::Array { len: m, element: b }) => {
                n == m && a.compatible(b)
            }
            (Self::Array { .. }, _) | (_, Self::Array { .. }) => false,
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
            (Self::Array { len, element: a }, Self::Array { element: b, .. }) => {
                Some(Self::array(*len, a.unify_additive(b)?))
            }
            (Self::Array { .. }, _) | (_, Self::Array { .. }) => None,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum ArtifactKind {
    Csv,
    Fits,
    Axes,
    Table,
    Matrix,
}

fn optional_string<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<String>, D::Error> {
    String::deserialize(deserializer).map(Some)
}

plumb_domain::json_object! {
    pub struct AxesArtifact {
        pub schema_version: String,
        pub id: String,
        pub items: Vec<AxesItem>,
        #[serde(
            rename = "$schema",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "optional_string"
        )]
        pub json_schema: Option<String>,
    }
}

impl AxesArtifact {
    /// Two imports of the same manifest bytes can have different physical declarations.
    pub fn same_coordinate_bindings(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
            || self
                .items
                .iter()
                .map(AxesItem::typed_coordinates)
                .eq(other.items.iter().map(AxesItem::typed_coordinates))
    }
}

/// Local IDs on unscoped axes can only be reused through the same declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ObjectScope {
    Catalogue(SymbolId),
    Axis(SymbolId),
}

plumb_domain::json_object! {
    pub struct AxesItem {
        pub id: String,
        #[serde(
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "optional_string"
        )]
        pub role: Option<String>,
        /// Populated only for axes generated from resolved fit emissions.
        #[serde(skip)]
        pub(crate) role_key: Option<String>,
        #[serde(skip)]
        pub(crate) role_module: Option<String>,
        pub unit: String,
        #[serde(deserialize_with = "plumb_domain::json::exact_text")]
        pub coordinate: String,
        #[serde(skip)]
        pub(crate) typed_coordinates: Option<Vec<crate::coordinates::Value>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub object: Option<String>,
        #[serde(skip)]
        pub(crate) object_scope: Option<std::sync::Arc<ObjectScope>>,
    }
}

impl AxesItem {
    pub fn typed_coordinates(&self) -> Option<&[crate::coordinates::Value]> {
        self.typed_coordinates.as_deref()
    }

    pub fn same_object(&self, other: &Self) -> bool {
        self.object == other.object
            && (self.object.is_none()
                || (self.object_scope.is_some() && self.object_scope == other.object_scope))
    }
}

plumb_domain::json_object! {
    pub struct TableArtifact {
        pub schema_version: String,
        pub id: String,
        #[serde(
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "axis_digest"
        )]
        pub axis_manifest_sha256: Option<String>,
        pub columns: Vec<String>,
        pub rows: Vec<TableRow>,
        #[serde(
            rename = "$schema",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "optional_string"
        )]
        pub json_schema: Option<String>,
    }
}

plumb_domain::json_object! {
    pub struct TableRow {
        pub label: String,
        #[serde(deserialize_with = "table_values")]
        pub values: BTreeMap<String, String>,
    }
}

/// Exact numeric columns in the pinned axis order, with units from the declaration.
#[derive(Debug, Clone)]
#[doc(hidden)]
pub struct TypedTable {
    pub columns: BTreeMap<String, (TypeArg, Vec<num_rational::BigRational>)>,
    pub nrows: usize,
}

plumb_domain::json_object! {
    pub struct MatrixArtifact {
        pub schema_version: String,
        pub id: String,
        #[serde(
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "axis_digest"
        )]
        pub axis_manifest_sha256: Option<String>,
        pub labels: Vec<String>,
        #[serde(default)]
        pub includes: Vec<String>,
        #[serde(deserialize_with = "matrix_entries")]
        pub entries: Vec<Vec<String>>,
        #[serde(
            rename = "$schema",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "optional_string"
        )]
        pub json_schema: Option<String>,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArtifactSource {
    pub file_sha256: String,
    pub(crate) fits_hdu: Option<usize>,
}

impl ArtifactSource {
    #[doc(hidden)]
    pub fn dataset_sha256(&self) -> Cow<'_, str> {
        match self.fits_hdu {
            Some(index) if index > 1 => {
                let qualified = format!("{}#hdu{index}", self.file_sha256);
                Cow::Owned(format!("{:x}", Sha256::digest(qualified.as_bytes())))
            }
            _ => Cow::Borrowed(&self.file_sha256),
        }
    }
}

pub fn axis_label_mismatch<'a, 'b>(
    expected: impl Iterator<Item = Option<&'a str>>,
    actual: impl Iterator<Item = Option<&'b str>>,
) -> Option<String> {
    expected
        .zip(actual)
        .enumerate()
        .find_map(|(index, (want, got))| {
            (want != got).then(|| {
                let label =
                    |s: Option<&str>| s.map_or_else(|| "no label".into(), |s| format!("`{s}`"));
                format!(
                    "data row {} has {}, but the manifest has {}",
                    index + 1,
                    label(got),
                    label(want)
                )
            })
        })
}

fn axis_digest<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Option<String>, D::Error> {
    String::deserialize(de).map(Some)
}

fn table_values<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> Result<BTreeMap<String, String>, D::Error> {
    use plumb_domain::json::ExactText;
    BTreeMap::<String, ExactText>::deserialize(de).map(|values| {
        values
            .into_iter()
            .map(|(name, value)| (name, value.0))
            .collect()
    })
}

fn matrix_entries<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Vec<Vec<String>>, D::Error> {
    use plumb_domain::json::ExactText;
    Vec::<Vec<ExactText>>::deserialize(de).map(|rows| {
        rows.into_iter()
            .map(|row| row.into_iter().map(|value| value.0).collect())
            .collect()
    })
}

impl MatrixArtifact {
    pub fn matches_manifest(&self, manifest: Option<&LoadedArtifact>) -> bool {
        let Some(LoadedArtifact::Axes(axis, digest)) = manifest else {
            return false;
        };
        let n = axis.items.len();
        self.axis_manifest_sha256.as_deref() == Some(digest.as_str())
            && self.labels.iter().eq(axis.items.iter().map(|row| &row.id))
            && self.entries.len() == n
            && self.entries.iter().all(|row| row.len() == n)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum LoadedArtifact {
    Dense(
        std::sync::Arc<plumb_domain::data::DenseArtifact>,
        ArtifactSource,
        Vec<String>,
    ),
    HashHole,
    MissingBytes {
        expected_sha256: String,
    },
    HashMismatch {
        expected: String,
        actual: String,
    },
    Invalid {
        error: String,
    },
    Axes(AxesArtifact, String),
    Table(TableArtifact, ArtifactSource),
    Matrix(MatrixArtifact, String),
}

impl LoadedArtifact {
    /// The digest of the complete file, even for one selected FITS extension.
    pub fn file_sha256(&self) -> Option<&str> {
        match self {
            Self::Axes(_, sha) | Self::Matrix(_, sha) => Some(sha),
            Self::Dense(_, source, _) | Self::Table(_, source) => Some(&source.file_sha256),
            _ => None,
        }
    }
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
    pub discharge: Option<Box<Discharge>>,
    pub span: Span,
    pub name_span: Span,
}

/// The proposition a premise `states`, and the claim whose `discharges` names it.
#[derive(Debug, Clone)]
pub struct Discharge {
    pub states: Prop,
    pub claim: Option<Path>,
}

impl ResolvedAssumption {
    /// The claim that discharges this premise.
    pub fn discharging_claim(&self) -> Option<&Path> {
        self.discharge.as_ref()?.claim.as_ref()
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedFit {
    pub decl: crate::ast::FitDecl,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedCorrelation {
    pub pair: [Path; 2],
    pub cov: Expr,
    pub assuming: Vec<Path>,
}

#[derive(Debug, Clone)]
pub struct ResolvedRelease {
    pub name: String,
    pub statement: String,
    pub objects: Option<Path>,
    pub covariance: Option<Path>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ArtifactOptions {
    Csv(csv::Config),
    Fits(fits::Config),
    Json,
}

impl ArtifactOptions {
    pub fn from_pins(kind: ArtifactKind, pins: &[Spanned<Pin>]) -> Result<Self, String> {
        let mut csv = csv::Config::default();
        let mut fits = fits::Config::default();
        for pin in pins {
            match &pin.node {
                Pin::Coordinates(_) if kind != ArtifactKind::Axes => {
                    return Err("coordinates can only be declared on an Axes artifact".into());
                }
                Pin::Delimiter(s) if kind == ArtifactKind::Csv => {
                    csv.delimiter = match s.value.as_str() {
                        "," => ',',
                        " " => ' ',
                        _ => return Err("CSV delimiter must be comma or space".into()),
                    };
                }
                Pin::Layout(l) if kind == ArtifactKind::Csv => {
                    csv.layout = match l.text.as_str() {
                        "table" => csv::Layout::Table,
                        "matrix" => csv::Layout::Matrix,
                        "count_prefixed" => csv::Layout::CountPrefixed,
                        _ => return Err(format!("unknown CSV layout {}", l.text)),
                    };
                }
                Pin::Delimiter(_) | Pin::Layout(_) => {
                    return Err("delimiter and layout pins require a CSV artifact".into());
                }
                Pin::Hdu(hdu) if kind == ArtifactKind::Fits => {
                    fits.hdu = Some(match hdu {
                        HduPin::Index(n) => fits::HduSelection::Index(
                            usize::try_from(*n)
                                .ok()
                                .filter(|&n| n > 0)
                                .ok_or("FITS HDU index must be a positive 1-based index")?,
                        ),
                        HduPin::Name(s) if !s.value.is_empty() => {
                            fits::HduSelection::Name(s.value.clone())
                        }
                        _ => return Err("FITS HDU name must be nonempty".into()),
                    });
                }
                Pin::Hdu(_) => return Err("hdu pin requires a FITS artifact".into()),
                Pin::Objects(s) => match kind {
                    ArtifactKind::Csv => csv.objects = Some(s.value.clone()),
                    ArtifactKind::Fits => fits.objects = Some(s.value.clone()),
                    _ => return Err("objects pin requires a CSV or FITS table".into()),
                },
                Pin::Labels(v) => {
                    let labels = v.iter().map(|s| s.value.clone()).collect();
                    match kind {
                        ArtifactKind::Csv => csv.labels = labels,
                        ArtifactKind::Fits => fits.labels = labels,
                        _ => return Err("labels pin requires a CSV or FITS table".into()),
                    }
                }
                _ => {}
            }
        }
        Ok(match kind {
            ArtifactKind::Csv => Self::Csv(csv),
            ArtifactKind::Fits => Self::Fits(fits),
            _ => Self::Json,
        })
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedArtifact {
    pub provenance: Option<plumb_domain::ArtifactProvenance>,
    pub options: ArtifactOptions,
    pub release: Option<Path>,
    pub name: String,
    pub kind: ArtifactKind,
    pub ty: Type,
    pub pins: Vec<Spanned<Pin>>,
    pub from: Option<(StrLit, Span)>,
    pub axes: Vec<Path>,
    pub rows: Option<(u64, Span)>,
    /// Resolved nuisance paths, including validated Matrix JSON names after elaboration.
    pub includes: Vec<Path>,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedArtifact {
    pub fn coordinates(&self) -> &[Coordinate] {
        self.pins
            .iter()
            .find_map(|pin| match &pin.node {
                Pin::Coordinates(coordinates) => Some(coordinates.as_slice()),
                _ => None,
            })
            .unwrap_or_default()
    }

    pub(crate) fn is_table(&self) -> bool {
        match &self.options {
            ArtifactOptions::Csv(cfg) => cfg.layout == csv::Layout::Table,
            ArtifactOptions::Fits(_) => self.is_typed_table(),
            ArtifactOptions::Json => self.kind == ArtifactKind::Table,
        }
    }

    pub fn is_typed_table(&self) -> bool {
        let Type::Named { args, .. } = &self.ty else {
            return false;
        };
        !args.is_empty()
            && match &self.options {
                ArtifactOptions::Csv(cfg) => cfg.layout == csv::Layout::Table,
                ArtifactOptions::Fits(_) => self.axes.len() == 1,
                ArtifactOptions::Json => self.kind == ArtifactKind::Table,
            }
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedTable {
    pub name: String,
    pub columns: Vec<Ident>,
    pub rows: Vec<Row>,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedTable {
    pub fn column_index(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|column| column.text == name)
    }

    pub fn cells(&self, column: Option<&str>) -> impl Iterator<Item = &Expr> {
        let index = column.map(|name| self.column_index(name));
        self.rows.iter().flat_map(move |row| match index {
            Some(Some(i)) => row.cells.get(i..=i).unwrap_or_default(),
            Some(None) => &[],
            None => row.cells.as_slice(),
        })
    }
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

impl ResolvedNuisance {
    pub fn gaussian_sigma(&self) -> Option<&Expr> {
        let ExprKind::Call { callee, args } = &self.prior.kind else {
            return None;
        };
        if callee.builtin_ref() != Some("gaussian") {
            return None;
        }
        args.iter()
            .find(|arg| arg.name.as_ref().is_some_and(|name| name.text == "sigma"))
            .map(|arg| &arg.value)
    }
}

/// Angles are coherent in arcseconds so quarter turns are exact.
pub const BASE_UNITS: &[(&str, &str, DimRatVec)] = &[
    ("m", "metre", DimRatVec::LENGTH),
    ("s", "second", DimRatVec::TIME),
    ("kg", "kilogram", DimRatVec::MASS),
    ("A", "ampere", DimRatVec::CURRENT),
    ("K", "kelvin", DimRatVec::TEMPERATURE),
    ("mol", "mole", DimRatVec::AMOUNT),
    ("arcsec", "arcsecond", DimRatVec::ANGLE),
    ("mag", "astronomical magnitude", DimRatVec::MAGNITUDE),
];

pub type Units = BTreeMap<String, ResolvedUnit>;

/// A `std.core` unit declaration and its exact scale `exact * pi^pi_pow` in Plumb's coherent units.
#[derive(Debug, Clone)]
pub struct ResolvedUnit {
    pub symbol: String,
    pub name: String,
    pub dimension: DimRatVec,
    pub scale: Option<Expr>,
    pub authority: String,
    pub exact: num_rational::BigRational,
    pub pi_pow: i32,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedConvention {
    pub name: String,
    pub ty: Type,
    pub value: Expr,
    pub authority: Option<String>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedBounded {
    pub name: String,
    pub bound: Expr,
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

/// A declared observable role: the canonical identity a bridge or reduction targets.
#[derive(Debug, Clone)]
pub struct ResolvedRole {
    pub name: String,
    pub coordinates: Vec<Coordinate>,
    pub ty: Type,
    pub doc: String,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedRole {
    pub fn dim(&self, units: &Units) -> Dim {
        role_type_dim(units, &self.ty).unwrap_or(Dim::Any)
    }
}

/// The dimension of a role type: a unit expression or `Dimensionless`.
pub fn role_type_dim(units: &Units, ty: &Type) -> Option<Dim> {
    match ty {
        Type::Unit(unit) => DimRatVec::from_unit_expr(units, unit).map(Dim::from_vec),
        Type::Named { name, args, .. } if name.text == "Dimensionless" && args.is_empty() => {
            Some(Dim::dimensionless())
        }
        Type::Named { .. } => None,
    }
}

pub(super) fn unit_dim(units: &Units, unit: &UnitExpr) -> Dim {
    DimRatVec::from_unit_expr(units, unit).map_or(Dim::Any, Dim::from_vec)
}

pub fn type_arg_dim(units: &Units, arg: &TypeArg) -> Dim {
    match arg {
        TypeArg::Unit(unit) => unit_dim(units, unit),
        TypeArg::Scaled(scaled) => scaled
            .unit
            .as_ref()
            .map_or_else(Dim::dimensionless, |unit| unit_dim(units, unit)),
        TypeArg::Name(path) if path.dotted() == "Dimensionless" => Dim::dimensionless(),
        TypeArg::Name(_) => Dim::Any,
    }
}

/// After resolution `params`, `grants` and `defs` are the effective members: the parent's, then the
/// theory's own, which replace a parent member of the same name.
#[derive(Debug, Clone)]
pub struct ResolvedTheory {
    pub name: String,
    pub extends: Option<(String, Span)>,
    pub variant: bool,
    pub relaxations: Vec<Path>,
    pub relaxed: BTreeSet<String>,
    pub(crate) includes: Vec<Path>,
    pub without: Vec<Path>,
    pub params: Vec<Param>,
    pub grants: Vec<Path>,
    /// Grants declared on this theory, before inclusion and inheritance.
    pub(crate) declared_grants: Vec<Path>,
    pub defs: BTreeMap<String, Def>,
    /// Effective domain predicates, with inherited predicates first.
    pub constraints: Vec<TheoryConstraint>,
    /// The theory that declares each effective parameter and def.
    pub origins: BTreeMap<String, String>,
    pub member_mixins: BTreeMap<String, MixinMemberOrigin>,
    // A direct member supersedes this mixin member. Keep its original parameter box, if any.
    pub overridden_mixin_members: BTreeMap<String, OverriddenMixinMember>,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct MixinMemberOrigin {
    pub mixin: String,
    pub site: Span,
}

#[derive(Debug, Clone)]
pub struct OverriddenMixinMember {
    pub mixin: String,
    pub parameter: Option<OverriddenMixinParam>,
}

#[derive(Debug, Clone)]
pub struct OverriddenMixinParam {
    pub key: String,
    pub param: Param,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryConstraint {
    pub predicate: Expr,
    pub origin: String,
    pub ordinal: usize,
}

/// After resolution every target, and every arm label, is the canonical key of a declared role.
#[derive(Debug, Clone)]
pub struct ResolvedBridge {
    pub name: String,
    pub theory: String,
    pub theory_span: Span,
    pub mixin: Option<String>,
    pub targets: Vec<Path>,
    pub grants: Vec<Path>,
    pub arms: Vec<Arm>,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedBridge {
    pub fn arm(&self, role: &str) -> Option<&Arm> {
        self.arms.iter().find(|arm| arm.label.dotted() == role)
    }
}

/// A reviewed role-to-role map; inputs, targets and arm labels are canonical role keys.
#[derive(Debug, Clone)]
pub struct ResolvedReduction {
    pub name: String,
    pub inputs: Vec<Path>,
    pub targets: Vec<Path>,
    pub requires: Vec<Path>,
    pub grants: Vec<Path>,
    pub valid_when: Vec<Expr>,
    pub arms: Vec<Arm>,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedReduction {
    pub fn arm(&self, role: &str) -> Option<&Arm> {
        self.arms.iter().find(|arm| arm.label.dotted() == role)
    }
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
    pub discharges: Vec<Path>,
    pub judges: Vec<Spanned<crate::ast::Judge>>,
    pub method: Method,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Debug, Clone)]
pub struct ResolvedCompare {
    pub name: String,
    pub scope_alpha: Option<String>,
    pub observed: Vec<Path>,
    pub model: Expr,
    pub judges: Vec<Spanned<crate::ast::Judge>>,
    pub method: Method,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedCompare {
    pub fn accept_statistic_names(&self) -> Vec<String> {
        let mut names = ["chi2", "pull", "p_value", "excess"]
            .map(String::from)
            .to_vec();
        if self.method.name.text == "consistency_graph" || self.method.is_pending() {
            names.extend(self.observed.iter().map(|p| format!("{}.chi2", p.dotted())));
        }
        names
    }

    /// The model's name when it is a plain reference, alone or as the single argument of `joint`.
    pub fn model_name(&self) -> String {
        let mut model = &self.model;
        if let crate::ast::ExprKind::Call { callee, args } = &model.kind
            && callee.builtin_ref() == Some("joint")
            && let [only] = args.as_slice()
        {
            model = &only.value;
        }
        match &model.kind {
            crate::ast::ExprKind::Name(path) => path.dotted(),
            _ => String::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedScope {
    pub name: String,
    pub entries: Vec<Spanned<ScopeEntry>>,
    pub span: Span,
    pub name_span: Span,
}

impl ResolvedScope {
    pub fn block_id(&self, name: &str) -> String {
        format!("{}::{name}", self.name)
    }

    pub fn alpha(&self) -> Option<&str> {
        self.entries.iter().find_map(|entry| match &entry.node {
            ScopeEntry::Policy(crate::ast::ScopePolicy::Alpha(value)) => Some(value.as_str()),
            _ => None,
        })
    }

    pub fn q_dmap_limit(&self) -> Option<&str> {
        self.entries.iter().find_map(|entry| match &entry.node {
            ScopeEntry::Policy(crate::ast::ScopePolicy::QDmap(limit)) => Some(limit.as_str()),
            _ => None,
        })
    }

    pub fn obligation_id(&self, entry: &ScopeEntry) -> Option<String> {
        match entry {
            ScopeEntry::AuditBlock { name, .. } => Some(self.block_id(&name.text)),
            ScopeEntry::Open { name, .. } | ScopeEntry::Obligation { target: name, .. } => {
                Some(name.dotted())
            }
            ScopeEntry::Policy(_) | ScopeEntry::Note { .. } => None,
        }
    }

    pub fn shared_scopes(&self) -> impl Iterator<Item = &Path> {
        self.entries.iter().flat_map(|entry| match &entry.node {
            ScopeEntry::Policy(crate::ast::ScopePolicy::ShareWitness(paths)) => paths.as_slice(),
            _ => &[],
        })
    }

    pub fn dependencies(&self) -> impl Iterator<Item = (String, &[Path])> {
        self.entries.iter().filter_map(|entry| match &entry.node {
            ScopeEntry::Obligation { target, after } => Some((target.dotted(), after.as_slice())),
            ScopeEntry::AuditBlock { name, after, .. } => {
                Some((self.block_id(&name.text), after.as_slice()))
            }
            ScopeEntry::Policy(_) | ScopeEntry::Open { .. } | ScopeEntry::Note { .. } => None,
        })
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedOpen {
    pub name: String,
    pub scope: String,
    pub phenomenon: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
pub enum AuditMode {
    #[default]
    Search,
    Parity,
    BackendPoint,
}

#[derive(Debug, Clone, Default)]
pub struct ResolvedProgram {
    pub audit_mode: AuditMode,
    pub audit_scope: Option<String>,
    /// Also selects the grants for named fits, which have a design matrix as their model.
    pub audit_theory: Option<String>,
    /// Blocks and named checks bound to the audit domain, frozen before baseline replay.
    pub audit_comparisons: BTreeSet<String>,
    pub audit_obligation_scopes: BTreeMap<String, BTreeSet<String>>,
    pub candidate_files: BTreeSet<crate::span::FileId>,
    /// Grant sites in the audit candidate, recorded before theory inheritance and import rewrites.
    pub candidate_grants: BTreeMap<Span, String>,
    /// Bundle named at each use site before expansion into individual premises.
    pub bundle_sites: BTreeMap<Span, String>,
    /// Every symbol the frozen scope's module loads when resolved without the candidate.
    pub referee_symbols: BTreeSet<SymbolId>,
    pub imports: BTreeSet<String>,
    /// Every `import` declared by each loaded module (entry or library), cycles included.
    pub module_imports: BTreeMap<String, Vec<(String, Span)>>,
    /// Selective imports: module path to (local name -> imported name).
    pub import_items: BTreeMap<String, BTreeMap<String, String>>,
    pub(crate) names: super::resolve::Names,
    pub(crate) module_wildcard_imports: BTreeMap<String, BTreeSet<String>>,
    /// Canonical defining origin `(module_path, original_name)` for each resolved top-level symbol.
    pub symbol_origins: BTreeMap<String, (String, String)>,
    /// Obligation names (claims, compares, open obligations) declared in the entry module(s).
    pub entry_obligations: BTreeSet<String>,
    /// The entry modules are standard-library modules, so their claims may discharge std premises.
    /// Set only by resolution, from `SourceFile::verified_as`.
    pub(crate) entry_is_std: bool,
    pub assumptions: BTreeMap<String, ResolvedAssumption>,
    pub(crate) assumption_bundles: BTreeMap<String, Vec<Path>>,
    pub mixins: BTreeMap<String, crate::ast::Item>,
    pub roles: BTreeMap<String, ResolvedRole>,
    pub catalogues: BTreeMap<String, String>,
    pub releases: BTreeMap<String, ResolvedRelease>,
    pub artifacts: BTreeMap<String, ResolvedArtifact>,
    /// Producer pins on other views in selectively imported modules, pending file identity.
    pub(crate) selection_provenance: Vec<(bool, String, plumb_domain::ArtifactProvenance)>,
    pub tables: BTreeMap<String, ResolvedTable>,
    pub nuisances: BTreeMap<String, ResolvedNuisance>,
    pub conventions: BTreeMap<String, ResolvedConvention>,
    pub units: Units,
    pub bounded: BTreeMap<String, ResolvedBounded>,
    pub observables: BTreeMap<String, ResolvedObservable>,
    pub theories: BTreeMap<String, ResolvedTheory>,
    pub defs: BTreeMap<String, ResolvedDef>,
    pub bridges: BTreeMap<String, ResolvedBridge>,
    pub fits: BTreeMap<String, ResolvedFit>,
    pub correlations: BTreeMap<String, ResolvedCorrelation>,
    pub reductions: BTreeMap<String, ResolvedReduction>,
    pub conditions: BTreeMap<String, ResolvedCondition>,
    pub claims: BTreeMap<String, ResolvedClaim>,
    pub compares: BTreeMap<String, ResolvedCompare>,
    pub scopes: BTreeMap<String, ResolvedScope>,
    pub open_obligations: BTreeMap<String, ResolvedOpen>,
}

/// Why a role named by an axis manifest row is not one declared role.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AxesRoleError {
    Missing,
    Undeclared,
    CaseMismatch(BTreeSet<String>),
    Ambiguous(BTreeSet<String>),
    QualificationCollision,
}

/// `<premise>.<state>`: a state of the `ode` a stated premise asserts, under its `forall` boxes.
pub struct CertifiedState<'p> {
    pub premise: &'p ResolvedAssumption,
    pub params: Vec<(&'p Ident, &'p Domain)>,
    pub ode: &'p Ode,
    pub state: &'p str,
}

/// The `forall` boxes and the `ode` a premise states, if it states one.
pub fn stated_ode(states: &Prop) -> Option<(Vec<(&Ident, &Domain)>, &Ode)> {
    let mut params = Vec::new();
    let mut prop = states;
    loop {
        match prop {
            Prop::Forall { var, domain, body } => {
                params.push((var, domain));
                prop = body;
            }
            Prop::Ode(ode) => return Some((params, ode)),
            _ => return None,
        }
    }
}

impl ResolvedProgram {
    /// The certified state a call path such as `numeric.decay.y` reads.
    pub fn certified_state(&self, callee: &Path) -> Option<CertifiedState<'_>> {
        let (state, premise) = callee
            .dotted()
            .rsplit_once('.')
            .map(|(p, s)| (s.to_owned(), p.to_owned()))?;
        let premise = self.assumptions.get(&premise)?;
        let (params, ode) = stated_ode(&premise.discharge.as_ref()?.states)?;
        let state = ode
            .equations
            .iter()
            .find(|eq| eq.state.text == state)?
            .state
            .text
            .as_str();
        Some(CertifiedState {
            premise,
            params,
            ode,
            state,
        })
    }

    pub fn entry_is_std(&self) -> bool {
        self.entry_is_std
    }

    /// Every declared item as `(kind, key, declaration span)`; a bundle or catalogue has no span.
    pub fn declared_items(&self) -> Vec<(&'static str, &str, Option<Span>)> {
        fn add<'a, V>(
            out: &mut Vec<(&'static str, &'a str, Option<Span>)>,
            kind: &'static str,
            map: &'a BTreeMap<String, V>,
            span: impl Fn(&V) -> Option<Span>,
        ) {
            out.extend(map.iter().map(|(key, v)| (kind, key.as_str(), span(v))));
        }
        let Self {
            audit_mode: _,
            audit_scope: _,
            audit_theory: _,
            audit_comparisons: _,
            audit_obligation_scopes: _,
            candidate_files: _,
            candidate_grants: _,
            bundle_sites: _,
            referee_symbols: _,
            imports: _,
            module_imports: _,
            import_items: _,
            names: _,
            module_wildcard_imports: _,
            symbol_origins: _,
            entry_obligations: _,
            entry_is_std: _,
            assumptions,
            assumption_bundles,
            mixins,
            roles,
            catalogues,
            releases,
            artifacts,
            selection_provenance: _,
            tables,
            nuisances,
            conventions,
            units,
            bounded,
            observables,
            theories,
            defs,
            bridges,
            fits,
            correlations,
            reductions,
            conditions,
            claims,
            compares,
            scopes,
            open_obligations,
        } = self;
        let mut out = Vec::new();
        add(&mut out, "assumption", assumptions, |v| Some(v.span));
        add(&mut out, "assumption_bundle", assumption_bundles, |_| None);
        add(&mut out, "mixin", mixins, |v| Some(v.span));
        add(&mut out, "role", roles, |v| Some(v.span));
        add(&mut out, "catalogue", catalogues, |_| None);
        add(&mut out, "release", releases, |v| Some(v.span));
        add(&mut out, "artifact", artifacts, |v| Some(v.span));
        add(&mut out, "table", tables, |v| Some(v.span));
        add(&mut out, "nuisance", nuisances, |v| Some(v.span));
        add(&mut out, "convention", conventions, |v| Some(v.span));
        add(&mut out, "unit", units, |v| Some(v.span));
        add(&mut out, "bounded", bounded, |v| Some(v.span));
        add(&mut out, "observable", observables, |v| Some(v.span));
        add(&mut out, "theory", theories, |v| Some(v.span));
        add(&mut out, "def", defs, |v| Some(v.span));
        add(&mut out, "bridge", bridges, |v| Some(v.span));
        add(&mut out, "fit", fits, |v| Some(v.span));
        add(&mut out, "correlation", correlations, |v| Some(v.cov.span));
        add(&mut out, "reduction", reductions, |v| Some(v.span));
        add(&mut out, "condition", conditions, |v| Some(v.span));
        add(&mut out, "claim", claims, |v| Some(v.span));
        add(&mut out, "compare", compares, |v| Some(v.span));
        add(&mut out, "scope", scopes, |v| Some(v.span));
        add(&mut out, "open", open_obligations, |v| Some(v.span));
        out
    }

    /// Drops every declared item `keep` rejects, by the kind and key `declared_items` reports.
    pub fn retain_items(&mut self, keep: impl Fn(&'static str, &str) -> bool) {
        fn retain<V>(
            map: &mut BTreeMap<String, V>,
            kind: &'static str,
            keep: &impl Fn(&'static str, &str) -> bool,
        ) {
            map.retain(|key, _| keep(kind, key));
        }
        let Self {
            audit_mode: _,
            audit_scope: _,
            audit_theory: _,
            audit_comparisons: _,
            audit_obligation_scopes: _,
            candidate_files: _,
            candidate_grants: _,
            bundle_sites: _,
            referee_symbols: _,
            imports: _,
            module_imports: _,
            import_items: _,
            names: _,
            module_wildcard_imports: _,
            symbol_origins: _,
            entry_obligations: _,
            entry_is_std: _,
            assumptions,
            assumption_bundles,
            mixins,
            roles,
            catalogues,
            releases,
            artifacts,
            selection_provenance: _,
            tables,
            nuisances,
            conventions,
            units,
            bounded,
            observables,
            theories,
            defs,
            bridges,
            fits,
            correlations,
            reductions,
            conditions,
            claims,
            compares,
            scopes,
            open_obligations,
        } = self;
        retain(assumptions, "assumption", &keep);
        retain(assumption_bundles, "assumption_bundle", &keep);
        retain(mixins, "mixin", &keep);
        retain(roles, "role", &keep);
        retain(catalogues, "catalogue", &keep);
        retain(releases, "release", &keep);
        retain(artifacts, "artifact", &keep);
        retain(tables, "table", &keep);
        retain(nuisances, "nuisance", &keep);
        retain(conventions, "convention", &keep);
        retain(units, "unit", &keep);
        retain(bounded, "bounded", &keep);
        retain(observables, "observable", &keep);
        retain(theories, "theory", &keep);
        retain(defs, "def", &keep);
        retain(bridges, "bridge", &keep);
        retain(fits, "fit", &keep);
        retain(correlations, "correlation", &keep);
        retain(reductions, "reduction", &keep);
        retain(conditions, "condition", &keep);
        retain(claims, "claim", &keep);
        retain(compares, "compare", &keep);
        retain(scopes, "scope", &keep);
        retain(open_obligations, "open", &keep);
    }

    pub fn assumption_bundle(&self, name: &str) -> Option<&[Path]> {
        self.assumption_bundles.get(name).map(Vec::as_slice)
    }

    pub fn bridge_grant_withheld(
        &self,
        theory: &ResolvedTheory,
        bridge: &ResolvedBridge,
        grant: &Path,
    ) -> bool {
        let owner = symbol_id(self, &bridge.theory);
        let assumption = symbol_id(self, &grant.dotted());
        self.theory_chain(theory)
            .into_iter()
            .take_while(|level| symbol_id(self, &level.name) != owner)
            .any(|level| {
                level
                    .without
                    .iter()
                    .any(|path| symbol_id(self, &path.dotted()) == assumption)
            })
    }

    pub fn candidate_mixin_member(&self, theory: &ResolvedTheory, name: &str) -> bool {
        theory
            .member_mixins
            .get(name)
            .is_some_and(|origin| self.candidate_files.contains(&origin.site.file))
    }

    pub fn is_table_name(&self, path: &Path, theory: Option<&ResolvedTheory>) -> bool {
        let name = path.dotted();
        if !path.declaration
            && theory.is_some_and(|t| {
                t.defs.contains_key(&name) || self.reads_parameter(t, &name, false)
            })
        {
            return false;
        }
        self.tables.contains_key(&name)
            || self
                .artifacts
                .get(&name)
                .is_some_and(ResolvedArtifact::is_table)
    }

    pub fn has_def_guards(&self) -> bool {
        self.defs.values().any(|d| d.def.guard.is_some())
            || self
                .theories
                .values()
                .flat_map(|t| t.defs.values())
                .any(|d| d.guard.is_some())
    }

    pub fn is_point_comparison(&self, name: &str) -> bool {
        self.audit_mode != AuditMode::Search && self.audit_comparisons.contains(name)
    }

    pub fn is_scope_block(&self, name: &str) -> bool {
        let (Some(primary), Some((scope, name))) =
            (self.audit_scope.as_deref(), name.rsplit_once("::"))
        else {
            return false;
        };
        self.scope_closure(primary).contains(scope)
            && self.scopes[scope].entries.iter().any(|entry| {
                matches!(
                    &entry.node,
                    ScopeEntry::AuditBlock { name: block, .. } if block.text == name
                )
            })
    }

    pub fn fit_target(&self, name: &str) -> Option<(&String, &ResolvedFit, Option<&str>)> {
        if let Some((k, f)) = self.fits.get_key_value(name) {
            return Some((k, f, None));
        }
        let (prefix, member) = name.rsplit_once('.')?;
        let (key, fit) = self.fits.get_key_value(prefix)?;
        let label = fit
            .decl
            .emissions()
            .map(|e| &e.label)
            .chain(fit.decl.clauses.iter().filter_map(|c| match &c.node {
                crate::ast::FitClause::View(v, _) => Some(v),
                _ => None,
            }))
            .find(|id| id.text == member)?;
        Some((key, fit, Some(&label.text)))
    }
    pub fn correlation(&self, a: &str, b: &str) -> Option<(&String, &ResolvedCorrelation)> {
        let a = symbol_id(self, a);
        let b = symbol_id(self, b);
        self.correlations.iter().find(|(_, c)| {
            let [left, right] = c.pair.each_ref().map(|p| symbol_id(self, &p.dotted()));
            (left == a && right == b) || (left == b && right == a)
        })
    }
    pub fn active_scopes(&self) -> impl Iterator<Item = &ResolvedScope> {
        let active = self
            .audit_scope
            .as_deref()
            .map(|name| self.scope_closure(name));
        self.scopes.values().filter(move |scope| {
            active
                .as_ref()
                .is_none_or(|keys| keys.contains(scope.name.as_str()))
        })
    }

    pub fn scope_closure<'a>(&'a self, name: &'a str) -> BTreeSet<&'a str> {
        let mut active = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut todo = vec![name.to_owned()];
        while let Some(name) = todo.pop() {
            if let Some(scope) = self.scopes.get(&name)
                && seen.insert(symbol_id(self, &scope.name))
            {
                active.insert(scope.name.as_str());
                todo.extend(scope.shared_scopes().map(Path::dotted));
            }
        }
        active
    }

    /// A scalar can retain call syntax when `free` replaces a theory definition.
    pub fn variant_parameter(&self, theory: &ResolvedTheory, name: &str) -> bool {
        theory.params.iter().any(|param| param.name.text == name)
            && self.theory_chain(theory).windows(2).any(|levels| {
                let [child, parent] = levels else {
                    unreachable!()
                };
                child.variant
                    && child.origins.get(name) == Some(&child.name)
                    && !child.defs.contains_key(name)
                    && parent
                        .defs
                        .get(name)
                        .is_some_and(|def| def.params.is_empty())
            })
    }

    pub fn reads_parameter(&self, theory: &ResolvedTheory, name: &str, call: bool) -> bool {
        theory.params.iter().any(|param| {
            param.name.text == name
                && (!call
                    || matches!(&param.ty, Type::Named { name, .. } if name.text == "Function")
                    || self.variant_parameter(theory, name))
        })
    }

    pub fn supplies_parameter(
        &self,
        active: &ResolvedTheory,
        owner: &ResolvedTheory,
        member: &str,
    ) -> bool {
        self.theory_chain_contains(active, owner)
            && active.params.iter().any(|p| p.name.text == member)
    }

    /// The explicitly named theory whose parameters a bare claim binding can supply.
    pub fn claim_theory<'p>(&'p self, goal: &Goal) -> Option<&'p ResolvedTheory> {
        let mut theories = Vec::new();
        match goal {
            Goal::Relation { subject, .. } => {
                let path = match &subject.kind {
                    crate::ast::ExprKind::Call { callee, .. } => callee,
                    crate::ast::ExprKind::Name(path) => path,
                    _ => return None,
                };
                return self.theories.get(&path.dotted());
            }
            Goal::Prop(prop) => {
                let mut insert = |theory: Option<&'p ResolvedTheory>| {
                    if let Some(t) = theory
                        && !theories
                            .iter()
                            .any(|other: &&ResolvedTheory| other.name == t.name)
                    {
                        theories.push(t);
                    }
                };
                crate::ast::prop_exprs(prop, &mut Vec::new(), &mut |expr, bound| {
                    crate::ast::free_names(expr, &mut bound.to_vec(), &mut |path, _| {
                        if let [owner, _] = path.segments.as_slice() {
                            insert(self.theories.get(&owner.text));
                        }
                    });
                });
                let mut body = prop;
                while let Prop::Forall { body: nested, .. } | Prop::Exists { body: nested, .. } =
                    body
                {
                    body = nested;
                }
                if let Prop::Invariant { target, .. } = body {
                    let name = target.dotted();
                    insert(
                        self.theories
                            .get(&name)
                            .or_else(|| self.theories.get(&self.bridges.get(&name)?.theory)),
                    );
                }
            }
        }
        theories.iter().copied().find(|t| {
            theories
                .iter()
                .all(|other| self.theory_chain_contains(t, other))
        })
    }

    /// A theory, then the theories it extends, nearest first; an `extends` cycle is cut.
    pub fn theory_chain<'a>(&'a self, theory: &'a ResolvedTheory) -> Vec<&'a ResolvedTheory> {
        let mut chain = vec![theory];
        while let Some((parent, _)) = &chain[chain.len() - 1].extends {
            match self.theories.get(parent) {
                Some(next) if !chain.iter().any(|t| t.name == next.name) => chain.push(next),
                _ => break,
            }
        }
        chain
    }

    pub fn theory_chain_contains(&self, theory: &ResolvedTheory, owner: &ResolvedTheory) -> bool {
        if theory.name == owner.name {
            return true;
        }
        let origin = self.symbol_origins.get(&owner.name);
        self.theory_chain(theory).iter().any(|level| {
            level.name == owner.name
                || origin.is_some_and(|id| self.symbol_origins.get(&level.name) == Some(id))
        })
    }

    pub(crate) fn role_name<'a>(&'a self, key: &'a str) -> &'a str {
        self.symbol_origins
            .get(key)
            .map_or(key, |(_, name)| name.as_str())
    }

    /// The one key a declared role is referred to by: its own name, or the hidden key it was loaded
    /// under, in preference to the first alias of the same declaration.
    pub fn canonical_role(&self, key: &str) -> Option<&str> {
        let (stored, _) = self.roles.get_key_value(key)?;
        let Some(origin) = self.symbol_origins.get(key) else {
            return Some(stored);
        };
        let hidden = format!("{}::{}", origin.0.replace('.', "::"), origin.1);
        for candidate in [origin.1.as_str(), hidden.as_str()] {
            if let Some((own, _)) = self.roles.get_key_value(candidate)
                && self.symbol_origins.get(candidate) == Some(origin)
            {
                return Some(own);
            }
        }
        self.roles
            .keys()
            .find(|alias| self.symbol_origins.get(*alias) == Some(origin))
            .map(String::as_str)
    }

    /// An explicitly called constant arm still accepts its role's coordinates. Evaluate
    /// those arguments, but never let them capture names in the constant expression.
    pub fn arm_arguments<'a>(&'a self, role: &str, arm: &'a Arm) -> Vec<&'a str> {
        if arm.binders.is_empty()
            && let Some(decl) = self.roles.get(role)
        {
            decl.coordinates
                .iter()
                .map(|c| c.name.text.as_str())
                .collect()
        } else {
            arm.binders.iter().map(|b| b.text.as_str()).collect()
        }
    }

    fn qualified_role_name(&self, key: &str) -> String {
        let name = self.role_name(key);
        let module = self.symbol_origins.get(key).map(|origin| origin.0.as_str());
        match module {
            Some(crate::resolve::ENTRY) => self
                .names
                .entry_module()
                .map_or_else(|| name.to_owned(), |module| format!("{module}.{name}")),
            None => name.to_owned(),
            Some(module) => format!("{module}.{name}"),
        }
    }

    /// The canonical keys of the declared roles whose own name satisfies `pick`.
    fn roles_named(
        &self,
        pick: impl Fn(&str, &str) -> bool,
        visible: &impl Fn(&str) -> bool,
    ) -> BTreeSet<&str> {
        self.roles
            .keys()
            .filter(|key| pick(key, self.role_name(key)))
            .filter_map(|key| self.canonical_role(key))
            .filter(|key| visible(key))
            .collect()
    }

    pub fn axis_item_role(&self, item: &AxesItem) -> Result<&str, AxesRoleError> {
        match (&item.role_key, item.role.as_deref()) {
            (Some(key), _) => self.canonical_role(key).ok_or(AxesRoleError::Undeclared),
            (None, Some(role)) => self.axes_role_in(role, |key, qualified| {
                item.role_module
                    .as_deref()
                    .is_none_or(|module| self.names.role_visible(self, module, key, qualified))
            }),
            (None, None) => Err(AxesRoleError::Missing),
        }
    }

    /// The declared role an axis manifest row names: by its full declared name, else, for a bare name,
    /// by the exact-case leaf segment of exactly one declared role.
    pub fn axes_role(&self, written: &str) -> Result<&str, AxesRoleError> {
        self.axes_role_in(written, |_, _| true)
    }

    pub(crate) fn axes_role_candidates(
        &self,
        written: &str,
        visible: impl Fn(&str, bool) -> bool,
    ) -> (BTreeSet<&str>, bool) {
        let bare = !written.contains('.');
        let named = |written: &str, ignore_case: bool| {
            let matches = |name: &str| {
                if ignore_case {
                    name.eq_ignore_ascii_case(written)
                } else {
                    name == written
                }
            };
            let mut hits = self.roles_named(|_, name| matches(name), &|key| visible(key, false));
            if !bare {
                hits.extend(
                    self.roles_named(|key, _| matches(&self.qualified_role_name(key)), &|key| {
                        visible(key, true)
                    }),
                );
            } else if ignore_case || hits.is_empty() {
                hits.extend(
                    self.roles_named(|_, name| matches(crate::ast::role_leaf(name)), &|key| {
                        visible(key, false)
                    }),
                );
            }
            hits
        };
        let hits = named(written, false);
        if hits.is_empty() {
            (named(written, true), true)
        } else {
            (hits, false)
        }
    }

    pub(crate) fn axes_role_in(
        &self,
        written: &str,
        visible: impl Fn(&str, bool) -> bool,
    ) -> Result<&str, AxesRoleError> {
        let bare = !written.contains('.');
        let (mut hits, case_mismatch) = self.axes_role_candidates(written, &visible);
        if case_mismatch {
            let candidates = hits;
            return if candidates.is_empty() {
                Err(AxesRoleError::Undeclared)
            } else {
                Err(AxesRoleError::CaseMismatch(
                    candidates
                        .into_iter()
                        .map(|key| {
                            let name = self.role_name(key);
                            if !visible(key, false)
                                || (!bare
                                    && self.qualified_role_name(key).eq_ignore_ascii_case(written))
                                || self
                                    .roles_named(|_, other| other == name, &|key| {
                                        visible(key, false)
                                    })
                                    .len()
                                    > 1
                            {
                                self.qualified_role_name(key)
                            } else {
                                name.to_owned()
                            }
                        })
                        .collect(),
                ))
            };
        }
        if hits.len() == 1 {
            Ok(hits.pop_first().unwrap())
        } else if !bare
            && hits.iter().any(|key| self.role_name(key) == written)
            && hits.iter().any(|key| {
                self.role_name(key) != written && self.qualified_role_name(key) == written
            })
        {
            Err(AxesRoleError::QualificationCollision)
        } else {
            Err(AxesRoleError::Ambiguous(
                hits.iter()
                    .map(|key| {
                        let name = self.role_name(key);
                        if hits
                            .iter()
                            .any(|other| other != key && self.role_name(other) == name)
                        {
                            self.qualified_role_name(key)
                        } else {
                            name.to_owned()
                        }
                    })
                    .collect(),
            ))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExpectedDisposition {
    OutOfScope(Option<ExclusionReason>),
    Unassessed(Option<UnassessedReason>),
    Blocked(Option<RefusalReason>),
    ConditionalResult,
    Compared,
    Conflict(Option<ConflictKind>),
    NonIdentifiable,
    SystematicsLimited,
    Unresolved(Option<UnresolvedReason>),
}

impl ExpectedDisposition {
    pub(super) fn parse(class: &str, detail: Option<&str>) -> Result<Self, String> {
        fn reason<T: serde::de::DeserializeOwned>(
            detail: Option<&str>,
        ) -> Result<Option<T>, String> {
            detail
                .map(|name| {
                    T::deserialize(
                        serde::de::value::StrDeserializer::<serde::de::value::Error>::new(name),
                    )
                })
                .transpose()
                .map_err(|e| e.to_string())
        }
        Ok(match class {
            "out_of_scope" => Self::OutOfScope(reason(detail)?),
            "unassessed" => Self::Unassessed(reason(detail)?),
            "blocked" => Self::Blocked(reason(detail)?),
            "conflict" => Self::Conflict(reason(detail)?),
            "unresolved" => Self::Unresolved(reason(detail)?),
            "conditional_result" | "compared" | "non_identifiable" | "systematics_limited"
                if detail.is_some() =>
            {
                return Err(format!("`{class}` does not take a reason"));
            }
            "conditional_result" => Self::ConditionalResult,
            "compared" => Self::Compared,
            "non_identifiable" => Self::NonIdentifiable,
            "systematics_limited" => Self::SystematicsLimited,
            _ => return Err(format!("unknown expected verdict `{class}`")),
        })
    }

    fn matches(&self, disposition: &Disposition) -> bool {
        match (self, disposition) {
            (Self::OutOfScope(want), Disposition::OutOfScope { reason }) => {
                want.is_none_or(|v| v == *reason)
            }
            (Self::Unassessed(want), Disposition::Unassessed { reason }) => {
                want.is_none_or(|v| v == *reason)
            }
            (Self::Blocked(want), Disposition::Blocked { reason, .. }) => {
                want.is_none_or(|v| v == *reason)
            }
            (expected, Disposition::Evaluated { outcome }) => match (expected, outcome) {
                (Self::ConditionalResult, Outcome::ConditionalResult { .. })
                | (Self::Compared, Outcome::Compared { .. })
                | (Self::NonIdentifiable, Outcome::NonIdentifiable { .. })
                | (Self::SystematicsLimited, Outcome::SystematicsLimited { .. }) => true,
                (Self::Conflict(want), Outcome::Conflict { kind, .. }) => {
                    want.is_none_or(|v| v == *kind)
                }
                (Self::Unresolved(want), Outcome::Unresolved { reason, .. }) => {
                    want.is_none_or(|v| v == *reason)
                }
                _ => false,
            },
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectationSpec {
    pub disposition: ExpectedDisposition,
    pub by: Vec<String>,
}

pub type SymbolId = (String, String);

/// The defining `(module, original name)` of a top-level name, so an imported alias is the symbol it renames.
pub fn symbol_id(p: &ResolvedProgram, name: &str) -> SymbolId {
    p.symbol_origins
        .get(name)
        .cloned()
        .unwrap_or_else(|| ("<entry>".to_string(), name.to_string()))
}

#[derive(Debug, Clone)]
pub struct ReleaseRows {
    pub rows: Vec<AxesItem>,
    pub catalogue: Option<SymbolId>,
    pub covariance: Option<String>,
}

#[derive(Debug, Clone)]
pub struct AxesIdentity {
    pub release: SymbolId,
    pub rows: Vec<u32>,
}

#[derive(serde::Serialize, Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LiteralOriginKind {
    Value,
    Lineage,
    Definition,
}

#[derive(serde::Serialize, Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DataLeaf {
    Opaque {
        tag: String,
    },
    TableColumn {
        artifact_sha256: String,
        column: String,
    },
    TableWhole {
        artifact_sha256: String,
    },
    LiteralTable {
        table: SymbolId,
        column: Option<String>,
    },
    LiteralOrigin {
        kind: LiteralOriginKind,
        module: String,
        name: String,
    },
}

impl DataLeaf {
    #[doc(hidden)]
    pub fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (
                DataLeaf::TableWhole { artifact_sha256: a },
                DataLeaf::TableColumn {
                    artifact_sha256: b, ..
                },
            )
            | (
                DataLeaf::TableColumn {
                    artifact_sha256: b, ..
                },
                DataLeaf::TableWhole { artifact_sha256: a },
            ) => a == b,
            (
                DataLeaf::LiteralTable {
                    table: a,
                    column: x,
                },
                DataLeaf::LiteralTable {
                    table: b,
                    column: y,
                },
            ) => a == b && (x.is_none() || y.is_none() || x == y),
            _ => self == other,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct EmpiricalSources {
    pub definitions: BTreeMap<SymbolId, BTreeSet<String>>,
    pub columns: BTreeMap<DataLeaf, BTreeSet<String>>,
}

/// The same inherited definition can dispatch to different helpers on two receivers.
pub type FunctionKey = (Option<String>, String);

#[derive(Debug, Clone)]
pub struct ElaboratedProgram {
    /// Empirical statistics indexed by their named inputs and raw data.
    pub empirical_sources: std::sync::OnceLock<EmpiricalSources>,
    pub argument_independence: BTreeMap<FunctionKey, std::sync::OnceLock<bool>>,
    pub inherited_origins: BTreeMap<(String, String), std::sync::OnceLock<SymbolId>>,
    pub subscript_lengths: BTreeMap<(Option<Span>, Span), usize>,
    pub typed_tables: BTreeMap<String, TypedTable>,
    pub decimal_covariances: BTreeMap<String, std::sync::Arc<[String]>>,
    pub asymmetric_decimals: BTreeMap<String, (usize, usize)>,
    pub releases: BTreeMap<SymbolId, ReleaseRows>,
    pub axes_identity: BTreeMap<String, AxesIdentity>,
    pub resolved: ResolvedProgram,
    pub artifacts: BTreeMap<String, LoadedArtifact>,
    /// Declared history keyed by the SHA-256 of each complete, verified output file.
    pub artifact_provenance: BTreeMap<String, plumb_domain::ArtifactProvenance>,
    pub observable_shapes: BTreeMap<String, ObservableShape>,
    /// Per loaded `Axes` artifact, the canonical role key of every row that names a declared role.
    pub axes_roles: BTreeMap<String, Vec<Option<String>>>,
    pub expectations: BTreeMap<String, ExpectationSpec>,
    pub ir_sha256: String,
    pub canonical_items: BTreeMap<String, String>,
}

impl ElaboratedProgram {
    /// A direct alias changes the measured quantity's name, never its location.
    pub fn scalar_axis(&self, target: &str) -> Option<&AxesItem> {
        if (self.resolved.fits.is_empty() && self.axes_roles.is_empty())
            || !matches!(
                self.observable_shapes.get(target),
                Some(ObservableShape::Scalar { .. })
            )
        {
            return None;
        }
        let mut current = self.resolved.observables.get(target)?;
        let mut seen = BTreeSet::new();
        while seen.insert(&current.name) {
            if let Some(row) = self.fit_emission_axis(&current.name) {
                return Some(row);
            }
            let source = current.stages.iter().find_map(|stage| match &stage.node {
                Stage::Value(Expr {
                    kind: ExprKind::Name(path),
                    ..
                }) => Some(path.dotted()),
                _ => None,
            })?;
            match self.observable_shapes.get(&source)? {
                ObservableShape::Scalar { .. } => {
                    current = self.resolved.observables.get(&source)?
                }
                ObservableShape::Vector { axes, .. } => {
                    let LoadedArtifact::Axes(axis, _) = self.artifacts.get(axes)? else {
                        return None;
                    };
                    let [row] = axis.items.as_slice() else {
                        return None;
                    };
                    return Some(row);
                }
            }
        }
        None
    }

    pub fn fit_emission_axis(&self, target: &str) -> Option<&AxesItem> {
        let (fit, _, label) = self.resolved.fit_target(target)?;
        let label = label?;
        let LoadedArtifact::Axes(axis, _) = self.artifacts.get(&format!("#fit-axes:{fit}"))? else {
            return None;
        };
        axis.items.iter().find(|row| row.id == label)
    }
}

pub fn expectation_matches(finding: &Finding, spec: &ExpectationSpec) -> bool {
    if !spec.disposition.matches(&finding.disposition) {
        return false;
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
