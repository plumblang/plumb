use super::num::{Interval, Q, UnitScale, type_arg_scale};
use num_traits::{Signed, ToPrimitive};
use plumb_domain::data::rational::q_from_str;
use plumb_syntax::ast::{Expr, InterpolationCall, Type};
use plumb_syntax::ir::{LoadedArtifact, ResolvedProgram, SymbolId, TypedTable};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[doc(hidden)]
pub enum Failure {
    Domain(&'static str),
    Unresolved(&'static str),
    WorkLimit(&'static str),
    Unsupported(&'static str),
}

impl Failure {
    pub(super) fn detail(self) -> &'static str {
        match self {
            Self::Domain(detail)
            | Self::Unresolved(detail)
            | Self::WorkLimit(detail)
            | Self::Unsupported(detail) => detail,
        }
    }
}

pub(super) fn power_domain(base: &Interval, exponent: &Interval) -> Result<(), Failure> {
    if base.is_zero() && exponent.hi.is_negative() {
        return Err(Failure::Domain("zero cannot be raised to a negative power"));
    }
    if base.hi.is_negative() && exponent.is_point() && !exponent.lo.denom().bit(0) {
        return Err(Failure::Domain("an even root requires a nonnegative base"));
    }
    Ok(())
}

pub(super) fn check_index(value: &Interval) -> Result<(), Failure> {
    if value.lo.ceil() > value.hi.floor() || value.hi.floor().is_negative() {
        return Err(Failure::Domain(
            "array index must admit a nonnegative integer",
        ));
    }
    Ok(())
}

pub(super) fn index(value: &Interval, len: usize) -> Result<usize, Failure> {
    if !value.is_point() {
        let first = value.lo.ceil().to_integer();
        let last = value.hi.floor().to_integer();
        if len == 0 || first > last || last.is_negative() || first >= len.into() {
            return Err(Failure::Domain("array index is out of bounds"));
        }
        return Err(Failure::Unresolved(
            "array index does not resolve to a single integer",
        ));
    }
    if !value.lo.is_integer() {
        return Err(Failure::Domain("array index must be an integer"));
    }
    value
        .lo
        .to_integer()
        .to_usize()
        .filter(|&i| i < len)
        .ok_or(Failure::Domain("array index is out of bounds"))
}

pub(super) fn transpose<T: Clone>(rows: &[&[T]]) -> Option<Vec<Vec<T>>> {
    let width = rows.first()?.len();
    if width == 0 || rows.iter().any(|row| row.len() != width) {
        return None;
    }
    Some(
        (0..width)
            .map(|j| rows.iter().map(|row| row[j].clone()).collect())
            .collect(),
    )
}

pub(super) struct Matrix {
    pub rows: Vec<Vec<Q>>,
    pub scale: UnitScale,
}

pub(super) fn matrix(
    program: &ResolvedProgram,
    artifacts: &BTreeMap<String, LoadedArtifact>,
    name: &str,
    charge_dense_cells: impl FnOnce(usize) -> bool,
) -> Option<Result<Matrix, Failure>> {
    let artifact = artifacts.get(name)?;
    if !matches!(artifact, LoadedArtifact::Matrix(..))
        && !matches!(artifact, LoadedArtifact::Dense(data, ..) if data.shape.len() == 2)
    {
        return None;
    }
    let declaration = program.artifacts.get(name)?;
    let Type::Named { args, .. } = &declaration.ty else {
        return None;
    };
    let invalid = Failure::Domain(
        "matrix artifact requires rectangular, nonempty rational entries and a known element unit",
    );
    let scale = match args.as_slice() {
        [] => Some(UnitScale::one()),
        [unit] => type_arg_scale(&program.units, unit),
        _ => None,
    };
    Some((|| {
        let rows = match artifact {
            LoadedArtifact::Dense(data, ..) if let [rows, cols] = data.shape.as_slice() => {
                if *rows == 0 || *cols == 0 || rows.checked_mul(*cols) != Some(data.data.len()) {
                    return Err(invalid);
                }
                if !charge_dense_cells(data.data.len()) {
                    return Err(Failure::WorkLimit(
                        "matrix entries exceed the evaluation budget",
                    ));
                }
                data.data
                    .chunks_exact(*cols)
                    .map(|row| {
                        row.iter()
                            .map(|&cell| Q::from_float(cell).ok_or(invalid))
                            .collect()
                    })
                    .collect::<Result<_, _>>()?
            }
            LoadedArtifact::Matrix(matrix, _) => {
                let manifest = declaration
                    .axes
                    .first()
                    .and_then(|axis| artifacts.get(&axis.dotted()));
                if declaration.axes.len() != 1 || !matrix.matches_manifest(manifest) {
                    return Err(Failure::Domain(
                        "matrix digest, label order, and dimensions must match the declared axis manifest",
                    ));
                }
                if matrix.entries.is_empty() {
                    return Err(invalid);
                }
                matrix
                    .entries
                    .iter()
                    .map(|row| {
                        row.iter()
                            .map(|cell| q_from_str(cell).ok_or(invalid))
                            .collect()
                    })
                    .collect::<Result<_, _>>()?
            }
            _ => unreachable!("not a two-dimensional matrix"),
        };
        Ok(Matrix {
            rows,
            scale: scale.ok_or(invalid)?,
        })
    })())
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[doc(hidden)]
pub struct Grid<E = Failure> {
    identity: (SymbolId, String, String),
    x: Result<Vec<Q>, E>,
    endpoints: (Option<Q>, Option<Q>),
    y: Result<Vec<Q>, E>,
    monotone: bool,
}

pub(super) fn grid<E: Clone + From<Failure>>(
    program: &ResolvedProgram,
    tables: &BTreeMap<String, TypedTable>,
    call: &InterpolationCall<'_>,
    is_domain: impl Fn(&E) -> bool,
    mut cell: impl FnMut(&Expr) -> Result<Q, E>,
) -> Result<(Grid<E>, UnitScale, UnitScale), E> {
    let name = call.table.dotted();
    let invalid =
        Failure::Domain("interpolation requires two exact numeric columns in a typed table");
    let ((x, x_failure), (y, y_failure), x_scale, y_scale) = if let Some(table) = tables.get(&name)
    {
        let (xu, x) = table.columns.get(call.x_column).ok_or(invalid)?;
        let (yu, y) = table.columns.get(call.y_column).ok_or(invalid)?;
        (
            (x.iter().cloned().map(Some).collect(), None),
            (y.iter().cloned().map(Some).collect(), None),
            type_arg_scale(&program.units, xu).ok_or(invalid)?,
            type_arg_scale(&program.units, yu).ok_or(invalid)?,
        )
    } else {
        let table = program.tables.get(&name).ok_or(invalid)?;
        let col = |key| table.column_index(key).ok_or(invalid);
        let (xi, yi) = (col(call.x_column)?, col(call.y_column)?);
        let mut column = |index| {
            let mut values = Vec::with_capacity(table.rows.len());
            let mut failure = None;
            for row in &table.rows {
                match row
                    .cells
                    .get(index)
                    .ok_or_else(|| invalid.into())
                    .and_then(&mut cell)
                {
                    Ok(value) => values.push(Some(value)),
                    Err(error) if is_domain(&error) => return Err(error),
                    Err(error) => {
                        values.push(None);
                        failure.get_or_insert(error);
                    }
                }
            }
            Ok((values, failure))
        };
        let x = column(xi);
        let y = column(yi)?;
        (x?, y, UnitScale::one(), UnitScale::one())
    };
    if x.len() != y.len() {
        return Err(Failure::Domain("interpolation columns must have equal lengths").into());
    }
    if x.len() < 2 || !ordered(x.iter().flatten(), |a, b| a < b) {
        return Err(Failure::Domain(
            "interpolation grid requires at least two strictly increasing coordinates",
        )
        .into());
    }
    if call.monotone
        && !ordered(y.iter().flatten(), |a, b| a <= b)
        && !ordered(y.iter().flatten(), |a, b| a >= b)
    {
        return Err(Failure::Domain(
            "monotone interpolation requires nondecreasing or nonincreasing values",
        )
        .into());
    }
    let endpoints = (x.first().cloned().flatten(), x.last().cloned().flatten());
    let identity = (
        plumb_syntax::ir::symbol_id(program, &name),
        call.x_column.to_owned(),
        call.y_column.to_owned(),
    );
    let x = x_failure.map_or_else(|| Ok(x.into_iter().flatten().collect()), Err);
    let y = y_failure.map_or_else(|| Ok(y.into_iter().flatten().collect()), Err);
    let grid = Grid {
        identity,
        x,
        y,
        endpoints,
        monotone: call.monotone,
    };
    Ok((grid, x_scale, y_scale))
}

fn ordered<'a>(values: impl Iterator<Item = &'a Q>, precedes: impl Fn(&Q, &Q) -> bool) -> bool {
    let mut previous = None;
    for value in values {
        if previous.is_some_and(|prev| !precedes(prev, value)) {
            return false;
        }
        previous = Some(value);
    }
    true
}

impl<E: Clone + From<Failure>> Grid<E> {
    pub(super) fn has_exact_ordinates(&self) -> bool {
        self.x.is_ok() && self.y.is_ok()
    }

    pub(super) fn is_monotone(&self) -> bool {
        self.monotone
    }

    fn at(&self, knots: &[Q], y: &[Q], x: &Q) -> Interval {
        match knots.binary_search(x) {
            Ok(i) => Interval::point(y[i].clone()),
            Err(j) if self.monotone => {
                let (a, b) = (&y[j - 1], &y[j]);
                Interval::new(a.min(b).clone(), a.max(b).clone())
            }
            Err(j) => {
                let i = j - 1;
                let fraction = (x - &knots[i]) / (&knots[j] - &knots[i]);
                Interval::point(&y[i] + (&y[j] - &y[i]) * fraction)
            }
        }
    }

    pub(super) fn check_query(&self, x: &Interval) -> Result<(), Failure> {
        if self.endpoints.0.as_ref().is_some_and(|lo| &x.hi < lo)
            || self.endpoints.1.as_ref().is_some_and(|hi| &x.lo > hi)
        {
            return Err(Failure::Domain(
                "interpolation input leaves the closed grid domain",
            ));
        }
        Ok(())
    }

    pub(super) fn enclose(&self, x: &Interval, bound: Option<&Interval>) -> Result<Interval, E> {
        self.check_query(x)?;
        check_bound(bound)?;
        let y = self.y.as_ref().map_err(Clone::clone)?;
        let knots = self.x.as_ref().map_err(Clone::clone)?;
        let (first, last) = (&knots[0], &knots[knots.len() - 1]);
        if &x.lo < first || &x.hi > last {
            return Err(Failure::Unresolved(
                "cannot certify that the interpolation input stays inside the grid",
            )
            .into());
        }
        if bound.is_some_and(|e| e.lo.is_negative()) {
            return Err(Failure::Unresolved(
                "cannot certify that the interpolation error bound is nonnegative",
            )
            .into());
        }
        let mut hull = self.at(knots, y, &x.lo);
        if !x.is_point() {
            hull = hull.hull(&self.at(knots, y, &x.hi));
            if !self.monotone {
                let start = knots.partition_point(|k| k <= &x.lo);
                let end = knots.partition_point(|k| k < &x.hi);
                for y in &y[start..end] {
                    hull.lo = hull.lo.min(y.clone());
                    hull.hi = hull.hi.max(y.clone());
                }
            }
        }
        if let Some(e) = bound {
            hull.lo -= &e.hi;
            hull.hi += &e.hi;
        }
        Ok(hull)
    }
}

pub(super) fn check_bound(bound: Option<&Interval>) -> Result<(), Failure> {
    if bound.is_some_and(|e| e.hi.is_negative()) {
        return Err(Failure::Domain(
            "interpolation error bound must be nonnegative",
        ));
    }
    Ok(())
}
