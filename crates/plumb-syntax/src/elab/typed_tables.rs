use super::*;
use crate::ast::{NameUse, expression_names};
use crate::ir::TypedTable;
use plumb_domain::data::rational::q_from_str;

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
        if !art.is_typed_table() {
            continue;
        }
        match materialize_one(&p.units, art, args, artifacts) {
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
    if !tables.is_empty() {
        for observable in p.observables.values() {
            let Some(ObservableShape::Vector { axes, .. }) = shape_of(&p.units, &observable.ty)
            else {
                continue;
            };
            let axis = match artifacts.get(&axes) {
                Some(LoadedArtifact::Axes(axis, digest)) => Some((axis, digest.as_str())),
                _ => None,
            };
            for stage in &observable.stages {
                let value = match &stage.node {
                    Stage::Value(value)
                    | Stage::Select {
                        mode: SelectMode::MaskCovariate | SelectMode::ModelCoordinate,
                        predicate: value,
                    } => value,
                    _ => continue,
                };
                expression_names(value, &mut Vec::new(), false, &mut |path, usage| {
                    let name = path.dotted();
                    if matches!(usage, NameUse::TableColumn(_))
                        && tables.contains_key(&name)
                        && let Some(LoadedArtifact::Table(table, _)) = artifacts.get(&name)
                    {
                        if axis.map(|(_, digest)| digest) != table.axis_manifest_sha256.as_deref() {
                            diags.push(error(
                                Code::InvalidFoldTable,
                                path.span,
                                format!("typed column in `{name}` requires the same pinned axis manifest as vector `{}`", observable.name),
                                "use the table's pinned manifest as the vector axis",
                            ));
                        } else if let Some((observed, _)) = axis
                            && let [declared] = p.artifacts[&name].axes.as_slice()
                            && let Some(LoadedArtifact::Axes(data, _)) =
                                artifacts.get(&declared.dotted())
                            && !observed.same_coordinate_bindings(data)
                        {
                            diags.push(error(
                                Code::RoleMismatch,
                                path.span,
                                format!("table `{name}` and vector `{}` declare different physical coordinates on the same manifest", observable.name),
                                "use the same coordinate names and roles on both declarations of the axis",
                            ));
                        }
                    }
                });
            }
        }
    }
    tables
}

fn materialize_one(
    declared: &Units,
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
    if table.axis_manifest_sha256.as_deref() != Some(digest.as_str()) {
        return Err(format!("expected axis digest `{digest}`"));
    }
    if nrows != axis.items.len() {
        return Err(format!(
            "table has {nrows} rows, but the declared manifest has {}",
            axis.items.len()
        ));
    }
    if let Some(detail) = axis_label_mismatch(
        axis.items.iter().map(|i| Some(i.id.as_str())),
        table.rows.iter().map(|row| Some(row.label.as_str())),
    ) {
        return Err(format!(
            "{detail}. Align the table rows with the manifest IDs in order"
        ));
    }
    if nrows.saturating_mul(table.columns.len()) > MAX_CELLS {
        return Err(format!("allows at most {MAX_CELLS} numeric cells"));
    }
    if table.columns.len() != units.len() {
        return Err("declare exactly one unit per column in pinned header order".into());
    }
    let mut columns = BTreeMap::new();
    for (name, unit) in table.columns.iter().zip(units) {
        if name.trim().is_empty() || columns.contains_key(name) {
            return Err("column names must be nonempty and unique".into());
        }
        if matches!(type_arg_dim(declared, unit), Dim::Any) {
            return Err(format!(
                "column `{name}` requires a known unit or Dimensionless"
            ));
        }
        columns.insert(name.clone(), (unit.clone(), Vec::with_capacity(nrows)));
    }
    let mut labels = BTreeSet::new();
    let mut bits = 0;
    for (row, item) in table.rows.iter().zip(&axis.items) {
        if row.label.trim().is_empty() || !labels.insert(&row.label) {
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

pub(super) fn interpolation_dimensions(
    program: &ResolvedProgram,
    tables: &BTreeMap<String, TypedTable>,
    name: &str,
    x: &str,
    y: &str,
) -> Option<(Dim, Dim)> {
    if let Some(table) = tables.get(name) {
        let column = |key| {
            table
                .columns
                .get(key)
                .map(|(unit, _)| type_arg_dim(&program.units, unit))
        };
        return Some((column(x)?, column(y)?));
    }
    let table = program.tables.get(name)?;
    let has_column = |name| table.columns.iter().any(|column| column.text == name);
    (has_column(x) && has_column(y)).then(|| (Dim::dimensionless(), Dim::dimensionless()))
}
