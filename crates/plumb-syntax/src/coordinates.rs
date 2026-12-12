//! Parse the manifest number and unit once, retaining the release's original label.
use crate::ast::Coordinate;
use crate::ir::{
    AxesArtifact, AxesItem, AxesRoleError, DimRatVec, ElaboratedProgram, LoadedArtifact,
    ResolvedProgram, Units, symbol_id,
};
use num_rational::BigRational;
use num_traits::{One, Zero};
use plumb_domain::data::rational::q_from_str;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    pub name: String,
    pub source: Option<String>,
    pub role: Option<String>,
    pub unit: String,
    pub value: BigRational,
    pub dim: DimRatVec,
}

fn decimal_prefix(text: &str) -> usize {
    let bytes = text.as_bytes();
    let mut end = 0;
    while end < bytes.len() {
        let c = bytes[end];
        let exp_start = (c == b'e' || c == b'E')
            && bytes
                .get(end + 1)
                .is_some_and(|n| n.is_ascii_digit() || *n == b'-' || *n == b'+');
        if c.is_ascii_digit() || c == b'.' || ((c == b'-' || c == b'+') && end == 0) {
            end += 1;
        } else if exp_start {
            end += 2;
        } else {
            break;
        }
    }
    end
}

pub fn parse(units: &Units, text: &str, declared: &[Coordinate]) -> Result<Vec<Value>, String> {
    if !text.contains('=') {
        return Ok(Vec::new());
    }
    let named = text.contains(',');
    let mut seen = BTreeSet::new();
    text.split(',')
        .map(|segment| {
            let (name, rest) = segment.split_once('=').ok_or_else(|| {
                format!(
                    "expected a key=value coordinate, found `{}`",
                    segment.trim()
                )
            })?;
            let name = name.trim();
            let mapping = declared.iter().find(|c| c.source_key() == name);
            let mut chars = name.chars();
            let identifier = chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
                && chars.all(|c| c.is_alphanumeric() || c == '_');
            if name.is_empty() || (named && !identifier && mapping.is_none()) {
                return Err(format!("invalid coordinate key `{name}`"));
            }
            if !seen.insert(name) {
                return Err(format!("duplicate coordinate key `{name}`"));
            }
            if !declared.is_empty() && mapping.is_none() {
                return Err(format!("undeclared source coordinate `{name}`"));
            }
            let rest = rest.trim();
            let mut end = decimal_prefix(rest);
            if let Some(denominator) = rest[end..].strip_prefix('/') {
                let digits = decimal_prefix(denominator);
                if digits > 0 {
                    end += 1 + digits;
                }
            }
            let value = q_from_str(&rest[..end])
                .ok_or_else(|| format!("coordinate `{name}` needs a number"))?;
            let unit = &rest[end..];
            let dim = DimRatVec::from_unit_text(units, unit)
                .ok_or_else(|| format!("invalid unit on coordinate `{name}`: `{}`", unit.trim()))?;
            let binder = mapping.map_or(name, |c| c.name.text.as_str());
            Ok(Value {
                name: binder.to_owned(),
                source: (binder != name).then(|| name.to_owned()),
                role: None,
                unit: unit.trim().to_owned(),
                value,
                dim,
            })
        })
        .collect()
}

/// A coordinate's exact coherent scale, retaining powers of pi symbolically.
pub fn unit_scale(units: &Units, text: &str) -> Option<(BigRational, i32)> {
    plumb_domain::units::fold_unit_text(text, (BigRational::one(), 0_i32), |(q, pi), sym, exp| {
        let unit = units.get(sym)?;
        Some((
            q * unit.exact.pow(exp),
            pi.checked_add(unit.pi_pow.checked_mul(exp)?)?,
        ))
    })
}

impl ResolvedProgram {
    pub fn role_accepts_coordinates(&self, role: &str, row: &AxesItem) -> bool {
        let Some(decl) = self.roles.get(role) else {
            return false;
        };
        let signature = &decl.coordinates;
        signature.is_empty()
            || row.typed_coordinates().is_some_and(|values| {
                values.len() == signature.len()
                    && signature.iter().all(|coordinate| {
                        let key = coordinate.role.dotted();
                        values.iter().any(|v| {
                            v.name == coordinate.name.text
                                && v.role
                                    .as_ref()
                                    .and_then(|r| self.canonical_role(r))
                                    .is_some_and(|r| Some(r) == self.canonical_role(&key))
                        })
                    })
            })
    }

    /// Compare physical locations independently of the measured quantity or row label.
    pub fn same_physical_coordinates(
        &self,
        left: Option<&AxesItem>,
        right: Option<&AxesItem>,
    ) -> bool {
        let left_values = left.and_then(AxesItem::typed_coordinates);
        let right_values = right.and_then(AxesItem::typed_coordinates);
        match (left_values, right_values) {
            (Some(a), Some(b)) => self.same_coordinate_values(a, b),
            (None, None) => {
                let a = left.map_or("", |row| row.coordinate.as_str());
                let b = right.map_or("", |row| row.coordinate.as_str());
                a == b
                    || matches!((parse(&self.units, a, &[]), parse(&self.units, b, &[])), (Ok(a), Ok(b))
                    if !a.is_empty() && self.same_coordinate_values(&a, &b))
            }
            _ => false,
        }
    }

    fn same_coordinate_values(&self, left: &[Value], right: &[Value]) -> bool {
        let scaled = |v: &Value| {
            let (scale, pi) = unit_scale(&self.units, &v.unit)?;
            let q = &v.value * scale;
            let power = if q.is_zero() { 0 } else { pi };
            Some((q, power))
        };
        left.len() == right.len()
            && left.iter().all(|a| {
                right.iter().find(|b| b.name == a.name).is_some_and(|b| {
                    let same_role = match (&a.role, &b.role) {
                        (None, None) => true,
                        (Some(a), Some(b)) => self
                            .canonical_role(a)
                            .is_some_and(|role| Some(role) == self.canonical_role(b)),
                        _ => false,
                    };
                    same_role
                        && a.dim == b.dim
                        && ((a.unit == b.unit && a.value == b.value)
                            || matches!((scaled(a), scaled(b)), (Some(x), Some(y)) if x == y))
                })
            })
    }

    pub fn same_row_unit(&self, left: &str, right: &str) -> bool {
        let spec = |text| {
            Some((
                DimRatVec::from_unit_text(&self.units, text)?,
                unit_scale(&self.units, text)?,
            ))
        };
        left == right || matches!((spec(left), spec(right)), (Some(a), Some(b)) if a == b)
    }

    /// The module that loaded a manifest determines name resolution, not row identity.
    pub fn same_axis_row(&self, left: &AxesItem, right: &AxesItem) -> bool {
        std::ptr::eq(left, right)
            || (left.id == right.id
                && left.object == right.object
                && self.same_row_unit(&left.unit, &right.unit)
                && match (self.axis_item_role(left), self.axis_item_role(right)) {
                    (Ok(a), Ok(b)) => a == b,
                    // A lookup grid can have coordinates without a measured role.
                    (Err(AxesRoleError::Missing), Err(AxesRoleError::Missing)) => true,
                    _ => false,
                }
                && self.same_physical_coordinates(Some(left), Some(right)))
    }

    pub fn same_axis_rows(&self, left: &AxesArtifact, right: &AxesArtifact) -> bool {
        std::ptr::eq(left, right)
            || (left.items.len() == right.items.len()
                && left
                    .items
                    .iter()
                    .zip(&right.items)
                    .all(|(a, b)| self.same_axis_row(a, b)))
    }
}

impl ElaboratedProgram {
    /// An object string is local to its catalogue. An unscoped axis can
    /// identify its own rows, including through an imported alias.
    pub fn same_object_namespace(&self, left: &str, right: &str) -> bool {
        if symbol_id(&self.resolved, left) == symbol_id(&self.resolved, right) {
            return true;
        }
        let catalogue = |axis: &str| {
            let release = &self.axes_identity.get(axis)?.release;
            self.releases.get(release)?.catalogue.as_ref()
        };
        matches!((catalogue(left), catalogue(right)), (Some(a), Some(b)) if a == b)
    }

    /// Equal manifest bytes alone do not identify the release or the roles attached by a module.
    pub fn aligned_axes(&self, left: &str, right: &str) -> bool {
        let (Some(LoadedArtifact::Axes(a, x)), Some(LoadedArtifact::Axes(b, y))) =
            (self.artifacts.get(left), self.artifacts.get(right))
        else {
            return false;
        };
        let release = |name: &str| self.axes_identity.get(name).map(|id| &id.release);
        release(left) == release(right)
            && (x != y || a.same_coordinate_bindings(b))
            && self.resolved.same_axis_rows(a, b)
    }
}
