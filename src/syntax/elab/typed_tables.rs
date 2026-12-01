use super::*;
use crate::domain::data::rational::q_from_str;
use crate::syntax::ir::TypedTable;

const MAX_CELLS: usize = 65_536;
const MAX_CELL_BYTES: usize = 1_024;
const MAX_TABLE_BITS: u64 = 16_777_216;

pub(super) fn materialize(
    p: &ResolvedProgram,
    artifacts: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<String, TypedTable> {
    let mut tables = BTreeMap::new();
    for (name, art) in &p.artifacts {
        let Type::Named { args, .. } = &art.ty else {
            continue;
        };
        if art.kind != ArtifactKind::Table || args.is_empty() {
            continue;
        }
        match materialize_one(art, args, artifacts) {
            Ok(table) => {
                tables.insert(name.clone(), table);
            }
            Err(detail) => diags.push(error(
                Code::InvalidFoldTable,
                art.span,
                format!("typed table `{name}`: {detail}"),
                Code::InvalidFoldTable.explanation(),
            )),
        }
    }
    tables
}

fn materialize_one(
    art: &ResolvedArtifact,
    units: &[TypeArg],
    artifacts: &BTreeMap<String, LoadedArtifact>,
) -> Result<TypedTable, String> {
    let Some(LoadedArtifact::Table(table, _)) = artifacts.get(&art.name) else {
        return Err("requires the pinned table bytes".into());
    };
    let [axis] = art.axes.as_slice() else {
        return Err("requires exactly one axis manifest".into());
    };
    let Some(LoadedArtifact::Axes(axis, digest)) = artifacts.get(&axis.dotted()) else {
        return Err("requires the pinned axis bytes".into());
    };
    let nrows = table.rows.len();
    if table.axis_manifest_sha256 != *digest || nrows != axis.items.len() {
        return Err("axis digest or row count disagrees with the declared manifest".into());
    }
    if nrows == 0 || nrows.saturating_mul(table.columns.len()) > MAX_CELLS {
        return Err(format!(
            "requires nonempty rows and at most {MAX_CELLS} numeric cells"
        ));
    }
    if table.columns.len() != units.len() {
        return Err("declare exactly one unit per column in pinned header order".into());
    }
    let mut columns = BTreeMap::new();
    for (name, unit) in table.columns.iter().zip(units) {
        if name.trim().is_empty() || columns.contains_key(name) {
            return Err("column names must be nonempty and unique".into());
        }
        if matches!(type_arg_dim(unit), Dim::Any) {
            return Err(format!(
                "column `{name}` requires a known unit or Dimensionless"
            ));
        }
        columns.insert(name.clone(), (unit.clone(), Vec::with_capacity(nrows)));
    }
    let mut labels = BTreeSet::new();
    let mut bits = 0;
    for (row, item) in table.rows.iter().zip(&axis.items) {
        if row.label != item.id || row.label.trim().is_empty() || !labels.insert(&row.label) {
            return Err("row labels must be unique and match the manifest in order".into());
        }
        if item.unit != axis.items[0].unit {
            return Err("row-dependent axis units are unsupported for typed table folds".into());
        }
        if row.values.len() != columns.len() {
            return Err(format!(
                "row `{}` has a different set of columns than the header",
                row.label
            ));
        }
        for (name, (_, values)) in &mut columns {
            let raw = row
                .values
                .get(name)
                .ok_or_else(|| format!("row `{}` lacks column `{name}`", row.label))?;
            if raw.len() > MAX_CELL_BYTES {
                return Err(format!(
                    "cell `{}`/`{name}` exceeds {MAX_CELL_BYTES} bytes",
                    row.label
                ));
            }
            let value = q_from_str(raw).ok_or_else(|| {
                format!(
                    "cell `{}`/`{name}` is not a supported rational number",
                    row.label
                )
            })?;
            bits += value.numer().bits() + value.denom().bits();
            if bits > MAX_TABLE_BITS {
                return Err(format!(
                    "exact table values exceed the {MAX_TABLE_BITS}-bit storage budget"
                ));
            }
            values.push(value);
        }
    }
    Ok(TypedTable { columns, nrows })
}
