use super::num::Q;
use num_traits::{Signed, ToPrimitive};
use plumb_syntax::ast::{Expr, ExprKind};
use plumb_syntax::ir::{ResolvedProgram, ResolvedTable, TypedTable};
use std::collections::BTreeMap;

pub(super) enum Table<'a> {
    Inline(&'a ResolvedTable),
    Artifact(&'a TypedTable),
}

impl<'a> Table<'a> {
    pub(super) fn get(
        expr: &Expr,
        program: &'a ResolvedProgram,
        artifacts: Option<&'a BTreeMap<String, TypedTable>>,
    ) -> Option<Self> {
        let ExprKind::Name(path) = &expr.kind else {
            return None;
        };
        let name = path.dotted();
        if let Some(table) = artifacts.and_then(|tables| tables.get(&name)) {
            return Some(Self::Artifact(table));
        }
        program.tables.get(&name).map(Self::Inline)
    }

    pub(super) fn name(source: &Expr) -> String {
        match &source.kind {
            ExprKind::Name(path) => path.dotted(),
            _ => unreachable!("elaborated table source must name a table"),
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Inline(table) => table.rows.len(),
            Self::Artifact(table) => table.nrows,
        }
    }
}

const MAX_RANGE_LEN: usize = 65_536;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[doc(hidden)]
pub enum TableError {
    Domain(String),
    Indeterminate(String),
    WorkLimit(String),
}

impl TableError {
    pub(super) fn detail(self) -> String {
        match self {
            Self::Domain(detail) | Self::Indeterminate(detail) | Self::WorkLimit(detail) => detail,
        }
    }
}

pub(super) fn row_index(table: &str, index: Option<&Q>, len: usize) -> Result<usize, TableError> {
    let index = index.ok_or_else(|| {
        TableError::Indeterminate(format!("row index for table `{table}` is not exact"))
    })?;
    if !index.is_integer() {
        return Err(TableError::Domain(format!(
            "row index for table `{table}` must be an integer"
        )));
    }
    index
        .numer()
        .to_usize()
        .filter(|&i| i < len)
        .ok_or_else(|| {
            TableError::Domain(format!(
                "row index out of bounds for table `{table}` with {len} rows"
            ))
        })
}

pub(super) fn integer_range(lo: Option<&Q>, hi: Option<&Q>) -> Result<(Q, usize), TableError> {
    let (Some(lo), Some(hi)) = (lo, hi) else {
        return Err(TableError::Indeterminate(
            "integer range bounds are not exact".into(),
        ));
    };
    if !lo.is_integer() || !hi.is_integer() {
        return Err(TableError::Domain("range bounds must be integers".into()));
    }
    let count = hi.numer() - lo.numer();
    if count.is_negative() {
        return Err(TableError::Domain(
            "range lower bound exceeds its upper bound".into(),
        ));
    }
    let len = count
        .to_usize()
        .filter(|&len| len <= MAX_RANGE_LEN)
        .ok_or_else(|| {
            TableError::Domain(format!("integer range exceeds {MAX_RANGE_LEN} terms"))
        })?;
    Ok((lo.clone(), len))
}

#[derive(Default)]
pub(super) struct LookupMatch {
    index: usize,
    count: usize,
    indeterminate: bool,
}

impl LookupMatch {
    pub(super) fn record(&mut self, index: usize, matched: Option<bool>) {
        match matched {
            Some(true) => {
                self.index = index;
                self.count += 1;
            }
            Some(false) => {}
            None => self.indeterminate = true,
        }
    }

    pub(super) fn finish(self, table: &str) -> Result<usize, TableError> {
        if self.count >= 2 {
            let qualifier = if self.indeterminate { "at least " } else { "" };
            return Err(TableError::Domain(format!(
                "lookup in table `{table}` matched {qualifier}{} rows (expected 1)",
                self.count
            )));
        }
        if self.indeterminate {
            return Err(TableError::Indeterminate(format!(
                "lookup predicate for table `{table}` is indeterminate"
            )));
        }
        if self.count == 0 {
            return Err(TableError::Domain(format!(
                "lookup in table `{table}` matched 0 rows (expected 1)"
            )));
        }
        Ok(self.index)
    }
}
