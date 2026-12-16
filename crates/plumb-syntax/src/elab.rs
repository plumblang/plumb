mod coordinates;
mod fits;
pub use fits::bind_fit_coordinates;
mod holes;
mod provenance;
pub use holes::hole_diagnostics;
mod releases;
mod typed_tables;
use crate::ast::{
    Arg, Arm, BinOp, BindingValue, Decimal, Def, Domain, Expr, ExprKind, Goal, ItemKind, Judge,
    Layer, MATH_BUILTINS, Member, Method, MethodArg, Param, Path, Prop, ScopeEntry, SelectMode,
    Stage, Type, TypeArg, UnOp, UnitExpr, Verb, is_alpha_cut, proposition_names, visit_names,
};
use crate::diag::{Code, Diagnostic, Label, Severity};
use crate::ir::{
    ArtifactKind, ArtifactOptions, ArtifactSource, AxesArtifact, AxesRoleError, Dim, DimRatVec,
    ElaboratedProgram, ExpectationSpec, ExpectedDisposition, Frac, LoadedArtifact, MatrixArtifact,
    ObjectScope, ObservableShape, ResolvedArtifact, ResolvedBridge, ResolvedCompare,
    ResolvedObservable, ResolvedProgram, ResolvedTheory, SymbolId, TableArtifact, TypedTable,
    Units, axis_label_mismatch, stated_ode, symbol_id, type_arg_dim, unit_dim,
};
use crate::parser::{
    dump_binding, dump_coordinates, dump_expr, dump_item, dump_ode, quoted, sexpr, type_text,
};
use crate::resolve::resolve_included_nuisance;
use crate::span::{SourceFile, Span, Spanned};
use num_traits::{One, Signed};
use plumb_domain::data::rational::q_from_str;
use plumb_domain::data::{DenseArtifact, TableData, csv, fits as fits_data};
use plumb_domain::json::parse_json_strict;
use plumb_domain::units::normalize_unit_factors;
use plumb_domain::{ArtifactStore, AssumptionKind};
use plumb_stdlib::{STD_ARTIFACT_PREFIX, STD_ARTIFACT_SEAL, is_std_module};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

const AXES_SCHEMA: &str = "plumb.axis_manifest/v1";
const TABLE_SCHEMA: &str = "plumb.table/v1";
const MATRIX_SCHEMA: &str = "plumb.matrix/v1";

pub type DefDimensions = BTreeMap<(String, String), Dim>;

type RoleArm<'p> = (Option<&'p ResolvedTheory>, &'p Arm);
type RoleArms<'p> = dyn Fn(&str) -> Option<RoleArm<'p>> + 'p;
type RowCoordinates<'p> = Vec<(&'p str, DimRatVec)>;

pub fn check_bound_arm_dimensions<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
    theory: Option<&'p ResolvedTheory>,
    resolve_arm: &RoleArms<'p>,
    rows: impl IntoIterator<Item = (&'p str, RowCoordinates<'p>)>,
) -> Result<(), String> {
    let p = &program.resolved;
    let mut memo = DefDimensions::new();
    let mut typer = Typer::new(
        p,
        &program.typed_tables,
        &program.artifacts,
        &program.observable_shapes,
        &mut memo,
    );
    let at: BTreeMap<_, _> = compare
        .judges
        .iter()
        .filter_map(|judge| match &judge.node {
            Judge::At(bindings) => Some(bindings),
            _ => None,
        })
        .flatten()
        .map(|binding| (binding.name.text.as_str(), &binding.value))
        .collect();
    let mut checked = BTreeSet::new();
    let mut binding_dims = BTreeMap::new();
    for (role, coordinates) in rows {
        if !checked.insert((role, coordinates.clone())) {
            continue;
        }
        let Some((lexical, arm)) = resolve_arm(role) else {
            continue;
        };
        let dims = arm
            .binders
            .iter()
            .map(|binder| {
                let name = binder.text.as_str();
                if let Some((_, dim)) = coordinates.iter().find(|(key, _)| *key == name) {
                    return Dim::from_vec(*dim);
                }
                binding_dims
                    .entry(name)
                    .or_insert_with(|| {
                        let mut scope = Scope::default();
                        let actual = match at.get(name) {
                            Some(BindingValue::Exact(expr)) => typer.infer(expr, &mut scope),
                            Some(BindingValue::Interval { lo, hi }) => {
                                typer.range_dim(lo, hi, &mut scope, false)
                            }
                            None => Dim::Any,
                        };
                        if actual == Dim::Any {
                            theory
                                .and_then(|t| typer.theory_param(t, name))
                                .map_or(Dim::Any, |bind| bind_value(&bind))
                        } else {
                            actual
                        }
                    })
                    .clone()
            })
            .collect();
        typer.role_arms = Some(resolve_arm);
        typer.check_role_arm(role, lexical, arm, Some(dims));
        if let Some(diagnostic) = typer.diags.first() {
            return Err(diagnostic.message.clone());
        }
        typer.role_arms = None;
    }
    Ok(())
}

pub fn elaborate_with_dims(
    mut resolved: ResolvedProgram,
    sources: &[SourceFile],
    store: &dyn ArtifactStore,
    def_dims: &mut DefDimensions,
) -> (ElaboratedProgram, Vec<Diagnostic>) {
    let mut diags = Vec::new();
    let mut csv_covariances = CsvCovariances {
        asymmetric: BTreeMap::new(),
        lexemes: BTreeMap::new(),
        retain_lexemes: !resolved.correlations.is_empty() || !resolved.fits.is_empty(),
    };
    let mut artifacts = load_artifacts(&resolved, sources, store, &mut csv_covariances, &mut diags);
    let artifact_provenance =
        provenance::bind(&mut resolved, sources, store, &artifacts, &mut diags);
    check_matrix_includes(&mut resolved, &artifacts, &mut diags);
    let typed_tables = typed_tables::materialize(&resolved, &artifacts, &mut diags);
    let CsvCovariances {
        asymmetric: asymmetric_decimals,
        lexemes: decimal_covariances,
        ..
    } = csv_covariances;
    fits::register(&mut resolved, &mut artifacts, &mut diags);
    let (releases, axes_identity) = releases::register(&resolved, &artifacts, &mut diags);
    let observable_shapes: BTreeMap<String, ObservableShape> = resolved
        .observables
        .iter()
        .filter_map(|(name, obs)| {
            shape_of(&resolved.units, &obs.ty).map(|shape| (name.clone(), shape))
        })
        .collect();
    let axes_roles = check_declared_roles(&resolved, &artifacts, &mut diags);
    let mut typer = Typer::new(
        &resolved,
        &typed_tables,
        &artifacts,
        &observable_shapes,
        def_dims,
    );
    typer.run();
    fits::check(&mut typer, &artifacts);
    diags.append(&mut typer.diags);
    let subscript_lengths = typer.subscript_lengths;
    check_roles(&resolved, &axes_roles, &observable_shapes, &mut diags);
    check_methods(&resolved, &mut diags);
    let expectations = extract_expectations(&resolved, &mut diags);
    let canonical_items = canonical_items(&resolved, &artifacts);
    let ir_sha256 = ir_hash(&resolved, &canonical_items);
    crate::specialize::specialize(&mut resolved);
    sort_diagnostics(&mut diags);
    let program = ElaboratedProgram {
        empirical_sources: Default::default(),
        inherited_origins: resolved
            .theories
            .iter()
            .flat_map(|(receiver, theory)| {
                theory
                    .defs
                    .keys()
                    .filter(move |name| theory.origins.get(*name).is_some_and(|o| o != receiver))
                    .map(move |name| ((receiver.clone(), name.clone()), Default::default()))
            })
            .collect(),
        argument_independence: resolved
            .defs
            .iter()
            .filter(|(_, d)| !d.def.params.is_empty())
            .map(|(name, _)| ((None, name.clone()), Default::default()))
            .chain(resolved.theories.iter().flat_map(|(receiver, theory)| {
                theory
                    .defs
                    .iter()
                    .filter(|(_, d)| !d.params.is_empty())
                    .map(move |(name, _)| {
                        ((Some(receiver.clone()), name.clone()), Default::default())
                    })
            }))
            .collect(),
        subscript_lengths,
        typed_tables,
        decimal_covariances,
        asymmetric_decimals,
        releases,
        axes_identity,
        resolved,
        artifacts,
        artifact_provenance,
        observable_shapes,
        axes_roles,
        expectations,
        ir_sha256,
        canonical_items,
    };
    (program, diags)
}

/// A named comparison can supply a typed scalar role input with the same
/// spelling as a theory parameter. Resolve its dimension after fit axes and
/// reached prediction arms are known. Point sessions recheck their changed bindings.
pub fn check_parameter_bindings(
    program: &mut ElaboratedProgram,
    def_dims: &mut DefDimensions,
    selected_only: bool,
    coordinates: impl Fn(&ElaboratedProgram, &ResolvedCompare) -> BTreeMap<String, Dim>,
) -> Vec<Diagnostic> {
    let p = &program.resolved;
    let mut typer = Typer::new(
        p,
        &program.typed_tables,
        &program.artifacts,
        &program.observable_shapes,
        def_dims,
    );
    for compare in p.compares.values() {
        if selected_only && !p.audit_comparisons.contains(&compare.name) {
            continue;
        }
        let theory = typer.comparison_theory(compare);
        let scope = p.audit_scope.as_ref().and_then(|id| p.scopes.get(id));
        let local = std::cell::LazyCell::new(|| coordinates(program, compare));
        for judge in &compare.judges {
            let bindings = match &judge.node {
                Judge::At(bs) => bs,
                Judge::Witness(bs) if compare.method.name.text == "consistency_graph" => bs,
                _ => continue,
            };
            for binding in bindings {
                let name = &binding.name.text;
                // Scope-generated points always bind model parameters.
                let generated = scope.is_some_and(|s| s.span == judge.span);
                let local_dim = if generated {
                    None
                } else {
                    local.get(name).cloned()
                };
                let expected = match local_dim {
                    // The row checker validates the actual input axis, including its
                    // unit and role. A witness has no separate row to validate it.
                    Some(_) if matches!(judge.node, Judge::At(_)) => None,
                    Some(dim) => Some(Bind::Val(dim)),
                    None => theory.and_then(|t| typer.theory_param(t, name)),
                };
                for expr in binding.value.exprs() {
                    let mut scope = Scope::default();
                    match &expected {
                        Some(Bind::Val(want)) => typer.expect_dim(
                            expr,
                            want,
                            &mut scope,
                            &format!("the value bound to `{name}`"),
                        ),
                        _ => {
                            typer.infer(expr, &mut scope);
                        }
                    }
                }
            }
        }
    }
    program.subscript_lengths.extend(typer.subscript_lengths);
    typer.diags
}

/// A scope may contain only referee controls, with no block to type the audit inputs.
pub fn check_audit_dimensions(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    fixed: &BTreeMap<String, Expr>,
    witness: &BTreeMap<String, Expr>,
) -> Vec<Diagnostic> {
    let mut memo = DefDimensions::new();
    let mut typer = Typer::new(
        &program.resolved,
        &program.typed_tables,
        &program.artifacts,
        &program.observable_shapes,
        &mut memo,
    );
    for (name, expr) in fixed.iter().chain(witness) {
        if let Some(Bind::Val(want)) = typer.theory_param(theory, name) {
            typer.expect_dim(
                expr,
                &want,
                &mut Scope::default(),
                &format!("the value bound to `{name}`"),
            );
        }
    }
    typer.diags
}

pub type DeclaredJudges = BTreeMap<String, Vec<Spanned<Judge>>>;

/// A point changes the judges of direct blocks and selected named comparisons.
pub fn recheck_parity_compares(
    program: &mut ElaboratedProgram,
    declared_judges: &DeclaredJudges,
    def_dims: &mut DefDimensions,
    diags: &mut Vec<Diagnostic>,
) {
    let p = &program.resolved;
    let mut typer = Typer::new(
        p,
        &program.typed_tables,
        &program.artifacts,
        &program.observable_shapes,
        def_dims,
    );
    for id in &p.audit_comparisons {
        let mut compare = std::borrow::Cow::Borrowed(&p.compares[id]);
        // Full elaboration types and hashes the declaration before function specialisation.
        if let Some(declared) = declared_judges.get(id)
            && compare.judges[..declared.len()] != **declared
        {
            compare.to_mut().judges[..declared.len()].clone_from_slice(declared);
        }
        typer.check_compare(&compare);
        program
            .canonical_items
            .insert(format!("compare:{id}"), c_compare(&compare));
    }
    diags.append(&mut typer.diags);
    sort_diagnostics(diags);
    program.ir_sha256 = ir_hash(p, &program.canonical_items);
}

pub fn sort_diagnostics(diags: &mut [Diagnostic]) {
    diags.sort_by_key(|d| {
        (
            d.primary.span.file,
            d.primary.span.start,
            d.primary.span.end,
            d.code,
        )
    });
}

fn error(
    code: Code,
    span: Span,
    message: impl Into<String>,
    help: impl Into<String>,
) -> Diagnostic {
    Diagnostic::syntax_error(code, span, message, help)
}

#[doc(hidden)]
pub fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// ---------------------------------------------------------------------------
// Artifacts
// ---------------------------------------------------------------------------

struct CsvCovariances {
    asymmetric: BTreeMap<String, (usize, usize)>,
    lexemes: BTreeMap<String, std::sync::Arc<[String]>>,
    retain_lexemes: bool,
}

fn artifact_pin<'s>(store: &'s dyn ArtifactStore, from_std: bool, path: &str) -> Option<&'s str> {
    let sealed = store.sha256_for_path(STD_ARTIFACT_SEAL).is_some();
    if from_std && let Some(sha) = store.sha256_for_path(&format!("{STD_ARTIFACT_PREFIX}{path}")) {
        return Some(sha);
    }
    if !sealed || (!from_std && !path.starts_with(STD_ARTIFACT_PREFIX)) {
        return store.sha256_for_path(path);
    }
    None
}

fn artifact_from_std(module: &str, art: &ResolvedArtifact, sources: &[SourceFile]) -> bool {
    is_std_module(module)
        || (module == "<entry>"
            && sources
                .iter()
                .any(|source| source.id == art.span.file && source.is_std()))
}

#[derive(Clone, Copy, Default)]
pub struct ArtifactLookup<'a> {
    pub store: Option<&'a dyn ArtifactStore>,
    pub sources: &'a [SourceFile],
}

impl ArtifactLookup<'_> {
    fn verified_bytes(&self, sha: &str) -> Option<&[u8]> {
        let store = self.store?;
        store
            .bytes(sha)
            .filter(|bytes| store.digest_verified(sha) || sha256_hex(bytes) == sha)
    }

    /// Selection precedes loading. A pin identifies a mirror even without its bytes.
    pub(crate) fn dataset(&self, module: &str, artifact: &ResolvedArtifact) -> Option<String> {
        let path = &artifact.from.as_ref()?.0.value;
        let std = artifact_from_std(module, artifact, self.sources);
        let pin = self.store.and_then(|store| artifact_pin(store, std, path));
        let file_sha256 = pin.map_or_else(|| format!("unloaded:{std}:{path:?}"), str::to_owned);
        let ArtifactOptions::Fits(cfg) = &artifact.options else {
            return Some(file_sha256);
        };
        let hdu = match &cfg.hdu {
            Some(fits_data::HduSelection::Index(index)) => *index,
            _ => {
                let Some(index) = pin
                    .and_then(|sha| self.verified_bytes(sha))
                    .and_then(|bytes| fits_data::hdu_index(bytes, cfg).ok())
                else {
                    return Some(format!("{file_sha256}#hdu{:?}", cfg.hdu));
                };
                index
            }
        };
        Some(
            ArtifactSource {
                file_sha256,
                fits_hdu: Some(hdu),
            }
            .dataset_sha256()
            .into_owned(),
        )
    }

    /// Selective imports need the dependencies named in pinned matrix and axis manifests.
    pub(crate) fn names(&self, module: &str, artifact: &ResolvedArtifact) -> Option<Vec<String>> {
        let store = self.store?;
        let path = &artifact.from.as_ref()?.0.value;
        let sha = artifact_pin(
            store,
            artifact_from_std(module, artifact, self.sources),
            path,
        )?;
        let bytes = self.verified_bytes(sha)?;
        match artifact.kind {
            ArtifactKind::Matrix => {
                parse_schema::<MatrixArtifact>(bytes, path, MATRIX_SCHEMA, |a| &a.schema_version)
                    .ok()
                    .map(|matrix| matrix.includes)
            }
            ArtifactKind::Axes => {
                parse_schema::<AxesArtifact>(bytes, path, AXES_SCHEMA, |a| &a.schema_version)
                    .ok()
                    .map(|axes| axes.items.into_iter().filter_map(|row| row.role).collect())
            }
            _ => None,
        }
    }
}

fn load_artifacts(
    resolved: &ResolvedProgram,
    sources: &[SourceFile],
    store: &dyn ArtifactStore,
    csv_covariances: &mut CsvCovariances,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<String, LoadedArtifact> {
    let mut loaded = BTreeMap::new();
    let declarations = &resolved.artifacts;
    for (name, art) in declarations
        .iter()
        .filter(|(_, a)| a.kind == ArtifactKind::Axes)
        .chain(
            declarations
                .iter()
                .filter(|(_, a)| a.kind != ArtifactKind::Axes),
        )
    {
        let Some((lit, _pin_span)) = &art.from else {
            continue;
        };
        let from_std = resolved
            .symbol_origins
            .get(name)
            .is_some_and(|(module, _)| artifact_from_std(module, art, sources));
        let Some(expected_sha) = artifact_pin(store, from_std, &lit.value) else {
            let mut diag = error(
                Code::HashHole,
                lit.span,
                format!(
                    "artifact `{name}` (`{}`) is not pinned in the lockfile",
                    lit.value
                ),
                "run `plumb lock` to pin the artifact's exact-byte SHA-256 in the lockfile",
            );
            diag.severity = Severity::Warning;
            diags.push(diag);
            loaded.insert(name.clone(), LoadedArtifact::HashHole);
            continue;
        };
        let Some(bytes) = store.bytes(expected_sha) else {
            loaded.insert(
                name.clone(),
                LoadedArtifact::MissingBytes {
                    expected_sha256: expected_sha.to_string(),
                },
            );
            continue;
        };
        let actual = if store.digest_verified(expected_sha) {
            expected_sha.to_owned()
        } else {
            sha256_hex(bytes)
        };
        if actual != expected_sha {
            diags.push(error(
                Code::ArtifactHashMismatch,
                lit.span,
                format!("bytes served for artifact `{name}` hash to {actual}, not to the lockfile digest {expected_sha}"),
                "supply the exact bytes pinned in the lockfile, or run `plumb lock` after verifying the revision",
            ));
            loaded.insert(
                name.clone(),
                LoadedArtifact::HashMismatch {
                    expected: expected_sha.to_string(),
                    actual,
                },
            );
            continue;
        }
        let (mut artifact, rows) = parse_artifact(
            resolved,
            art,
            (store, bytes),
            (name, actual),
            &loaded,
            csv_covariances,
            diags,
        );
        if let LoadedArtifact::Invalid { error: detail } = &artifact {
            diags.push(error(
                Code::InvalidDataArtifact,
                lit.span,
                format!("invalid data artifact `{name}` (`{}`): {detail}", lit.value),
                Code::InvalidDataArtifact.explanation(),
            ));
        }
        if let (Some(actual_rows), Some((expected_rows, rows_span))) = (rows, art.rows)
            && actual_rows as u64 != expected_rows
        {
            let unit = if actual_rows == 1 { "row" } else { "rows" };
            diags.push(error(
                Code::RowCountMismatch,
                rows_span,
                format!("artifact `{name}` declares `rows {expected_rows}`, but `{}` contains {actual_rows} {unit}", lit.value),
                format!("if this is the intended dataset, replace `rows {expected_rows}` with `rows {actual_rows}`"),
            ));
        }
        if let LoadedArtifact::Axes(manifest, _) = &mut artifact {
            let origin = symbol_id(resolved, name);
            let scope = art
                .release
                .as_ref()
                .and_then(|r| resolved.releases.get(&r.dotted()))
                .and_then(|r| r.objects.as_ref())
                .map_or_else(
                    || ObjectScope::Axis(origin.clone()),
                    |c| ObjectScope::Catalogue(symbol_id(resolved, &c.dotted())),
                );
            let scope = std::sync::Arc::new(scope);
            for item in &mut manifest.items {
                item.role_module = Some(origin.0.clone());
                item.object_scope = item.object.as_ref().map(|_| scope.clone());
            }
            coordinates::check_manifest(resolved, art, manifest, diags);
        }
        loaded.insert(name.clone(), artifact);
    }
    for (name, art) in &resolved.artifacts {
        let wrong = match loaded.get(name) {
            Some(LoadedArtifact::Dense(data, _, _)) => {
                let square_csv = art.kind == ArtifactKind::Csv
                    && art.axes.len() == 1
                    && data.shape.len() == 2
                    && data.shape[0] == data.shape[1];
                (data.shape.len()!=art.axes.len() && !square_csv)
                    || data.shape.iter().zip(&art.axes).any(|(n,axis)| matches!(loaded.get(&axis.dotted()),Some(LoadedArtifact::Axes(a,_)) if a.items.len()!=*n))
                    || (!art.includes.is_empty() && data.shape.len()!=2)
            }
            Some(LoadedArtifact::Table(..)) => {
                art.axes.len() != 1 || (art.kind == ArtifactKind::Fits && !art.includes.is_empty())
            }
            Some(LoadedArtifact::Matrix(..)) => art.axes.len() != 1,
            _ => match art.kind {
                ArtifactKind::Fits => false,
                ArtifactKind::Csv => matches!(&art.options, ArtifactOptions::Csv(cfg)
                    if cfg.layout == csv::Layout::Table && art.axes.len() != 1),
                _ => art.axes.len() > 1,
            },
        };
        if wrong {
            diags.push(error(
                Code::ArtifactShapeMismatch,
                art.span,
                format!("the declared axes of `{name}` do not match the artifact shape"),
                Code::ArtifactShapeMismatch.explanation(),
            ));
        }
    }
    loaded
}

fn check_matrix_includes(
    p: &mut ResolvedProgram,
    artifacts: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) {
    let mut json_only = Vec::new();
    for (name, loaded) in artifacts {
        let LoadedArtifact::Matrix(matrix, _) = loaded else {
            continue;
        };
        if matrix.includes.is_empty() {
            continue;
        }
        let art = &p.artifacts[name];
        let span = art.from.as_ref().map_or(art.span, |(path, _)| path.span);
        let mut included = BTreeMap::new();
        let before = diags.len();
        for raw in &matrix.includes {
            match resolve_included_nuisance(p, name, raw, span) {
                Err(diagnostic) => diags.push(*diagnostic),
                Ok(Some(key)) if p.nuisances.get(&key).and_then(|n| n.gaussian_sigma()).is_some() => {
                    included.insert(symbol_id(p, &key), Path::named(&key, span));
                }
                Ok(Some(key)) if p.bounded.contains_key(&key) => diags.push(error(
                    Code::BoundedInCovariance,
                    span,
                    format!("covariance `{name}` includes bounded systematic `{raw}` in its JSON"),
                    Code::BoundedInCovariance.explanation(),
                )),
                _ => diags.push(error(
                    Code::UnresolvedName,
                    span,
                    format!("could not resolve Matrix JSON `includes` entry `{raw}` as a Gaussian nuisance of `{name}`"),
                    "declare or import a nuisance with a Gaussian sigma in the artifact's module and use its name, alias or qualified defining name",
                )),
            }
        }
        if before != diags.len() {
            continue;
        }
        if art.includes.is_empty() {
            json_only.push((name, included.into_values().collect()));
        } else {
            let pinned: BTreeSet<_> = art
                .includes
                .iter()
                .map(|n| symbol_id(p, &n.dotted()))
                .collect();
            if !included.keys().eq(pinned.iter()) {
                let mut diag = error(
                    Code::CovarianceIncludesMismatch,
                    span,
                    format!(
                        "Matrix JSON `includes` disagrees with the `includes` clause of `{name}`"
                    ),
                    Code::CovarianceIncludesMismatch.explanation(),
                );
                diag.secondary.push(Label {
                    span: art.includes[0].span,
                    text: "artifact includes clause".into(),
                });
                diags.push(diag);
            }
        }
    }
    for (name, includes) in json_only {
        p.artifacts
            .get_mut(name)
            .expect("loaded matrix declaration")
            .includes = includes;
    }
}

fn parse_schema<T: for<'de> serde::Deserialize<'de>>(
    bytes: &[u8],
    label: &str,
    schema: &str,
    version: impl Fn(&T) -> &str,
) -> Result<T, String> {
    let value: T = parse_json_strict(bytes, label).map_err(|err| err.to_string())?;
    if version(&value) == schema {
        Ok(value)
    } else {
        Err(format!(
            "{label}: schema_version `{}` is not `{schema}`",
            version(&value)
        ))
    }
}

fn parse_artifact(
    p: &ResolvedProgram,
    art: &ResolvedArtifact,
    (store, bytes): (&dyn ArtifactStore, &[u8]),
    (label, sha): (&str, String),
    loaded: &BTreeMap<String, LoadedArtifact>,
    csv_covariances: &mut CsvCovariances,
    diags: &mut Vec<Diagnostic>,
) -> (LoadedArtifact, Option<usize>) {
    let invalid = |error| (LoadedArtifact::Invalid { error }, None);
    if let Err(error) = plumb_domain::data::reject_lfs_pointer(bytes) {
        return invalid(error.to_string());
    }
    let source = |fits_hdu| ArtifactSource {
        file_sha256: sha.clone(),
        fits_hdu,
    };
    let dense = |data: DenseArtifact, source: ArtifactSource| {
        let n = data.shape[0];
        (
            LoadedArtifact::Dense(
                data.into(),
                source,
                art.includes.iter().map(Path::dotted).collect(),
            ),
            Some(n),
        )
    };
    match &art.options {
        ArtifactOptions::Csv(cfg) => {
            return match csv::decode(bytes, cfg) {
                Ok(csv::Data::Dense(data, asym, cells)) => {
                    if let Some(pair) = asym {
                        csv_covariances.asymmetric.insert(label.to_owned(), pair);
                    }
                    if csv_covariances.retain_lexemes && data.shape.len() == 2 {
                        let cells = cells
                            .into_iter()
                            .map(std::borrow::Cow::into_owned)
                            .collect::<Vec<_>>();
                        csv_covariances.lexemes.insert(sha.clone(), cells.into());
                    }
                    dense(data, source(None))
                }
                Ok(csv::Data::Table(table)) => bind_raw_table(
                    p,
                    art,
                    table,
                    BTreeSet::new(),
                    (label, source(None)),
                    loaded,
                    diags,
                ),
                Err(e) => invalid(e.to_string()),
            };
        }
        ArtifactOptions::Fits(cfg) => {
            let decoded = store
                .fits(&sha, cfg)
                .map_or_else(|| fits_data::decode_with(bytes, cfg), Ok);
            return match decoded {
                Ok((fits_data::Data::Dense(data), hdu)) => dense(data, source(Some(hdu))),
                Ok((fits_data::Data::Table(table, text_columns), hdu)) => bind_raw_table(
                    p,
                    art,
                    table,
                    text_columns,
                    (label, source(Some(hdu))),
                    loaded,
                    diags,
                ),
                Err(e) => invalid(e.to_string()),
            };
        }
        ArtifactOptions::Json => {}
    }
    match art.kind {
        ArtifactKind::Csv | ArtifactKind::Fits => unreachable!("artifact has decoding options"),
        ArtifactKind::Axes => {
            match parse_schema::<AxesArtifact>(bytes, label, AXES_SCHEMA, |a| &a.schema_version) {
                Ok(a) => {
                    let rows = a.items.len();
                    (LoadedArtifact::Axes(a, sha), Some(rows))
                }
                Err(e) => invalid(e),
            }
        }
        ArtifactKind::Table => {
            match parse_schema::<TableArtifact>(bytes, label, TABLE_SCHEMA, |a| &a.schema_version) {
                Ok(mut a) => {
                    let rows = a.rows.len();
                    if matches!(&art.ty, Type::Named { args, .. } if args.is_empty())
                        && let Some((row, column)) =
                            a.rows.iter().enumerate().find_map(|(row, entry)| {
                                entry
                                    .values
                                    .iter()
                                    .find(|(_, value)| {
                                        plumb_domain::data::rational::q_from_str(value).is_none()
                                    })
                                    .map(|(column, _)| (row + 1, column))
                            })
                    {
                        return invalid(format!(
                            "JSON table data row {row}, column `{column}` requires a finite exact number"
                        ));
                    }
                    bind_json_axis(
                        art,
                        loaded,
                        &mut a.axis_manifest_sha256,
                        rows,
                        a.rows.iter().map(|row| row.label.as_str()),
                        diags,
                    );
                    (LoadedArtifact::Table(a, source(None)), Some(rows))
                }
                Err(e) => invalid(e),
            }
        }
        ArtifactKind::Matrix => {
            match parse_schema::<MatrixArtifact>(bytes, label, MATRIX_SCHEMA, |a| &a.schema_version)
            {
                Ok(mut a) => {
                    let rows = a.labels.len();
                    if let Some((row, column)) =
                        a.entries.iter().enumerate().find_map(|(row, cells)| {
                            cells
                                .iter()
                                .position(|value| {
                                    plumb_domain::data::rational::q_from_str(value).is_none()
                                })
                                .map(|column| (row + 1, column + 1))
                        })
                    {
                        return invalid(format!(
                            "JSON matrix row {row}, column {column} requires a finite exact number"
                        ));
                    }
                    let inferred_axis = a.axis_manifest_sha256.is_none();
                    bind_json_axis(
                        art,
                        loaded,
                        &mut a.axis_manifest_sha256,
                        rows,
                        a.labels.iter().map(String::as_str),
                        diags,
                    );
                    if inferred_axis
                        && (a.entries.len() != rows || a.entries.iter().any(|r| r.len() != rows))
                    {
                        diags.push(error(Code::ArtifactShapeMismatch, art.span,
                            format!("matrix `{label}` must have {rows} rows and {rows} columns to match its labels"),
                            "supply exactly one row and column per label in the declared axis order"));
                    }
                    (LoadedArtifact::Matrix(a, sha), Some(rows))
                }
                Err(e) => invalid(e),
            }
        }
    }
}

fn bind_json_axis<'a>(
    art: &ResolvedArtifact,
    loaded: &BTreeMap<String, LoadedArtifact>,
    digest: &mut Option<String>,
    rows: usize,
    labels: impl Iterator<Item = &'a str>,
    diags: &mut Vec<Diagnostic>,
) {
    let [path] = art.axes.as_slice() else {
        return;
    };
    let name = path.dotted();
    let Some(LoadedArtifact::Axes(axis, expected)) = loaded.get(&name) else {
        return;
    };
    if let Some(actual) = digest {
        if actual != expected {
            diags.push(error(Code::ArtifactShapeMismatch, art.span,
                format!("artifact `{}` supplies axis digest `{actual}`, but `{name}` has SHA-256 `{expected}`", art.name),
                format!("after checking row order, omit `axis_manifest_sha256` or set it to `{expected}`")));
        }
        return;
    }
    if rows != axis.items.len() {
        diags.push(error(
            Code::ArtifactShapeMismatch,
            art.span,
            format!(
                "artifact `{}` contains {rows} rows, but `{name}` has {}",
                art.name,
                axis.items.len()
            ),
            "supply one data row per axis item",
        ));
    } else if let Some(detail) = axis_label_mismatch(
        axis.items.iter().map(|i| Some(i.id.as_str())),
        labels.map(Some),
    ) {
        diags.push(error(
            Code::ArtifactShapeMismatch,
            art.span,
            detail,
            "align data rows with the manifest and use the manifest's axis IDs as labels",
        ));
    }
    *digest = Some(expected.clone());
}

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

fn bind_raw_table(
    p: &ResolvedProgram,
    art: &ResolvedArtifact,
    table: TableData,
    mut metadata: BTreeSet<String>,
    (label, source): (&str, ArtifactSource),
    loaded: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) -> (LoadedArtifact, Option<usize>) {
    let invalid = |error| (LoadedArtifact::Invalid { error }, None);
    let (format, label_pins, object_pin) = match &art.options {
        ArtifactOptions::Csv(cfg) => ("CSV", &cfg.labels, &cfg.objects),
        ArtifactOptions::Fits(cfg) => ("FITS", &cfg.labels, &cfg.objects),
        ArtifactOptions::Json => unreachable!("raw table has decoding options"),
    };
    if art.is_typed_table() {
        metadata.extend(label_pins.iter().chain(object_pin).cloned());
    }
    let TableData {
        header,
        rows,
        labels,
        objects,
    } = table;
    let Some(axis_path) = art.axes.first() else {
        return invalid(format!("{format} table requires a loaded axis manifest"));
    };
    let axis_name = axis_path.dotted();
    let Some(LoadedArtifact::Axes(axis, axis_sha)) = loaded.get(&axis_name) else {
        return invalid(format!("{format} table requires a loaded axis manifest"));
    };
    let release_bound = p
        .artifacts
        .get(&axis_name)
        .is_some_and(|a| a.release.is_some());
    let n = rows.len();
    let mismatch = |detail: String, help: &str, diags: &mut Vec<Diagnostic>| {
        diags.push(error(
            Code::ArtifactShapeMismatch,
            art.span,
            detail.clone(),
            help,
        ));
        (LoadedArtifact::Invalid { error: detail }, Some(n))
    };
    if release_bound && labels.is_empty() && objects.is_empty() {
        return mismatch(
            format!(
                "{format} table over a release-bound axis manifest must declare `labels` or `objects`"
            ),
            "name the data columns containing the manifest IDs with `labels` or the object names with `objects`",
            diags,
        );
    }
    if art.axes.len() != 1 {
        return mismatch(
            format!(
                "{format} table requires exactly one axis manifest, found {}",
                art.axes.len()
            ),
            "declare one manifest with `axes <manifest>`",
            diags,
        );
    }
    if rows.len() != axis.items.len() {
        return mismatch(
            format!(
                "{format} table has {} rows, but axis manifest `{axis_name}` expects {}",
                rows.len(),
                axis.items.len()
            ),
            "supply one data row per manifest item, in manifest order",
            diags,
        );
    }
    for (i, (actual, item)) in labels.iter().zip(&axis.items).enumerate() {
        if actual != &item.id {
            return mismatch(
                format!(
                    "{format} row {} label `{actual}` does not match axis manifest `{axis_name}` coordinate `{}`",
                    i + 1,
                    item.id
                ),
                "align the data rows with the manifest order and make the `labels` column values match the manifest IDs",
                diags,
            );
        }
    }
    for (i, (actual, item)) in objects.iter().zip(&axis.items).enumerate() {
        let row = i + 1;
        match item.object.as_deref() {
            Some(expected) if actual == expected => {}
            Some(expected) => {
                return mismatch(
                    format!(
                        "{format} row {row} object `{actual}` does not match axis manifest `{axis_name}` object `{expected}`"
                    ),
                    "align the data rows with the manifest order and make the `objects` column values match the manifest objects",
                    diags,
                );
            }
            None => {
                return mismatch(
                    format!(
                        "{format} row {row} has object `{actual}`, but axis manifest `{axis_name}` has no object for that row"
                    ),
                    "supply the corresponding `object` in the axis manifest after checking the row identity",
                    diags,
                );
            }
        }
    }
    let columns: Vec<_> = header
        .into_iter()
        .map(|name| (!metadata.contains(&name)).then_some(name))
        .collect();
    let table = TableArtifact {
        json_schema: None,
        schema_version: TABLE_SCHEMA.into(),
        id: label.into(),
        axis_manifest_sha256: Some(axis_sha.clone()),
        columns: columns.iter().flatten().cloned().collect(),
        rows: rows
            .into_iter()
            .zip(&axis.items)
            .map(|(row, item)| crate::ir::TableRow {
                label: item.id.clone(),
                values: columns
                    .iter()
                    .zip(row)
                    .filter_map(|(name, value)| Some((name.clone()?, value)))
                    .collect(),
            })
            .collect(),
    };
    (LoadedArtifact::Table(table, source), Some(n))
}

fn is_predicate(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Chain { first, links } => {
            is_numeric_cell(first) && links.iter().all(|(_, e)| is_numeric_cell(e))
        }
        ExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            lhs,
            rhs,
        } => is_predicate(lhs) && is_predicate(rhs),
        ExprKind::Unary {
            op: UnOp::Not,
            operand,
        } => is_predicate(operand),
        _ => false,
    }
}

fn is_numeric_cell(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Str(_) | ExprKind::Chain { .. } => false,
        ExprKind::Unary { op: UnOp::Not, .. } => false,
        ExprKind::Unary { operand, .. } => is_numeric_cell(operand),
        ExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            ..
        } => false,
        ExprKind::Binary { lhs, rhs, .. } => is_numeric_cell(lhs) && is_numeric_cell(rhs),
        ExprKind::Call { callee, args } => {
            if let Some(call) = callee
                .builtin_ref()
                .and_then(|n| crate::ast::InterpolationCall::parse(n, args))
            {
                is_numeric_cell(call.x) && call.bound.is_none_or(is_numeric_cell)
            } else {
                args.iter().all(|arg| is_numeric_cell(&arg.value))
            }
        }
        ExprKind::Index { base, .. } => is_numeric_cell(base),
        ExprKind::Subscript { base, index } => is_numeric_cell(base) && is_numeric_cell(index),
        ExprKind::Array(items) => items.iter().all(is_numeric_cell),
        ExprKind::RowIndex { index, .. } => is_numeric_cell(index),
        ExprKind::Lookup { body, .. } => is_numeric_cell(body),
        ExprKind::Deriv { body, .. } => is_numeric_cell(body),
        ExprKind::If { yes, no, .. } => is_numeric_cell(yes) && is_numeric_cell(no),
        ExprKind::Let {
            value: over, body, ..
        }
        | ExprKind::Fold { over, body, .. } => is_numeric_cell(over) && is_numeric_cell(body),
        ExprKind::Number(_)
        | ExprKind::Quantity { .. }
        | ExprKind::Name(_)
        | ExprKind::Hole(_)
        | ExprKind::Error => true,
    }
}

// ---------------------------------------------------------------------------
// Epistemic layers and bias typing
// ---------------------------------------------------------------------------

fn bounded_names(
    resolved: &ResolvedProgram,
    stages: &[crate::span::Spanned<Stage>],
) -> BTreeSet<String> {
    stages
        .iter()
        .filter_map(|stage| match &stage.node {
            Stage::Bounded { name, .. } => Some(name.text.clone()),
            _ => None,
        })
        .chain(resolved.bounded.keys().cloned())
        .collect()
}

fn shared_assuming<'p>(resolved: &'p ResolvedProgram, name: &str) -> Option<&'p [Path]> {
    resolved
        .nuisances
        .get(name)
        .map(|n| n.assuming.as_slice())
        .or_else(|| resolved.bounded.get(name).map(|b| b.assuming.as_slice()))
}

/// Every expression a stage of `obs` reads, with the names the stage binds locally.
fn stage_reads<'o>(obs: &'o ResolvedObservable, stage: &'o Stage) -> Vec<(&'o Expr, Vec<&'o str>)> {
    match stage {
        Stage::Value(expr) | Stage::Shared { along: expr, .. } => vec![(expr, Vec::new())],
        Stage::Transform { var, body } => vec![(body, vec![var.text.as_str()])],
        Stage::Bounded { name, bound, along } => vec![
            (bound, vec!["delta", name.text.as_str()]),
            (along, Vec::new()),
        ],
        Stage::Noise { model, .. } => {
            let bounded = obs
                .stages
                .iter()
                .filter_map(|s| match &s.node {
                    Stage::Bounded { name, .. } => Some(name.text.as_str()),
                    _ => None,
                })
                .collect();
            vec![(model, bounded)]
        }
        Stage::Select { mode, predicate } => vec![(predicate, mode.predicate_locals().to_vec())],
        Stage::Conditioned {
            valid_when: Some(predicate),
            ..
        } => vec![(predicate, crate::ast::VALIDITY_LOCALS.to_vec())],
        Stage::Conditioned {
            valid_when: None, ..
        }
        | Stage::DerivedFrom(_)
        | Stage::Assuming(_)
        | Stage::NoNoise(_)
        | Stage::Supersedes { .. } => Vec::new(),
    }
}

type OntologySubject = (String, Option<String>);

#[derive(Default)]
struct OntologyCache(BTreeMap<OntologySubject, bool>);

impl OntologyCache {
    fn carries(
        &mut self,
        root: OntologySubject,
        mut inputs: impl FnMut(&OntologySubject, &mut Vec<OntologySubject>) -> bool,
    ) -> bool {
        if let Some(&answer) = self.0.get(&root) {
            return answer;
        }

        let mut dependents = BTreeMap::from([(root.clone(), Vec::new())]);
        let mut pending = vec![root.clone()];
        let mut positive = Vec::new();
        let mut reads = Vec::new();
        while let Some(subject) = pending.pop() {
            if inputs(&subject, &mut reads) {
                positive.push(subject);
                reads.clear();
                continue;
            }

            for input in reads.drain(..) {
                if let Some(&answer) = self.0.get(&input) {
                    if answer {
                        positive.push(subject.clone());
                        break;
                    }
                    continue;
                }
                dependents
                    .entry(input)
                    .or_insert_with_key(|input| {
                        pending.push(input.clone());
                        Vec::new()
                    })
                    .push(subject.clone());
            }
        }

        // Propagate all known positives before caching negatives, even when reads form a cycle.
        while let Some(subject) = positive.pop() {
            if let Some(downstream) = dependents.remove(&subject) {
                positive.extend(downstream);
                self.0.insert(subject, true);
            }
        }
        self.0
            .extend(dependents.into_keys().map(|subject| (subject, false)));
        self.0[&root]
    }
}

/// Direct ontology grants and reads for one declaration or table column.
fn ontology_inputs(
    program: &ElaboratedProgram,
    bridge_grants: BridgeGrants,
    compare_carries_ontology: CompareOntology,
    (name, column): &OntologySubject,
    inputs: &mut Vec<OntologySubject>,
) -> bool {
    let resolved = &program.resolved;
    let ontology = |p: &Path| {
        resolved
            .assumptions
            .get(&p.dotted())
            .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology)
    };
    let whole = |path: &Path| (path.dotted(), None);
    let reads = |e: &Expr, locals: &[&str], inputs: &mut Vec<OntologySubject>| {
        crate::ast::data_names(
            e,
            &mut locals.to_vec(),
            &|source| resolved.is_table_name(source, None),
            &mut |path, column| inputs.push((path.dotted(), column.map(str::to_owned))),
        );
    };
    let judges_ontology = |judges: &[crate::span::Spanned<Judge>],
                           accept_locals: &[&str],
                           inputs: &mut Vec<OntologySubject>| {
        for judge in judges {
            match &judge.node {
                Judge::Assuming(paths) if paths.iter().any(ontology) => return true,
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    for expr in bindings.iter().flat_map(|b| b.value.exprs()) {
                        reads(expr, &[], inputs);
                    }
                }
                Judge::Accept(expr) => reads(expr, accept_locals, inputs),
                Judge::Assuming(_) | Judge::Expect { .. } => {}
            }
        }
        false
    };
    let read_prop = |prop, mut locals, inputs: &mut Vec<OntologySubject>| {
        proposition_names(
            prop,
            &mut locals,
            Some(&|source| resolved.is_table_name(source, None)),
            &mut |path, column| inputs.push((path.dotted(), column.column().map(str::to_owned))),
        );
    };
    if let Some((_, fit, member)) = resolved.fit_target(name) {
        let fit = &fit.decl;
        if judges_ontology(&fit.judges, &[fit.parameter_name(), "chi2", "dof"], inputs) {
            return true;
        }
        inputs.extend(fit.observations_with_pins().map(whole));
        for (expr, binder) in fit.output_expressions(member) {
            reads(expr, binder.as_slice(), inputs);
        }
    } else if let Some(obs) = resolved.observables.get(name) {
        for stage in &obs.stages {
            let paths: &[Path] = match &stage.node {
                Stage::Conditioned { requires, .. } => requires,
                Stage::Assuming(paths) | Stage::NoNoise(paths) => paths,
                Stage::Noise { assuming, .. } => assuming,
                _ => &[],
            };
            if paths.iter().any(ontology) {
                return true;
            }
            match &stage.node {
                Stage::Shared { nuisance, .. } => inputs.push(whole(nuisance)),
                Stage::DerivedFrom(paths) => inputs.extend(paths.iter().map(whole)),
                _ => {}
            }
            for (expr, locals) in stage_reads(obs, &stage.node) {
                reads(expr, &locals, inputs);
            }
        }
    } else if let Some(theory) = resolved.theories.get(name) {
        if theory.grants.iter().any(ontology) {
            return true;
        }
        let locals: Vec<&str> = theory
            .params
            .iter()
            .map(|p| p.name.text.as_str())
            .chain(theory.defs.keys().map(String::as_str))
            .collect();
        for constraint in &theory.constraints {
            reads(&constraint.predicate, &locals, inputs);
        }
        for def in theory.defs.values() {
            let mut locals = locals.clone();
            locals.extend(def.params.iter().map(|p| p.name.text.as_str()));
            for expr in def.expressions() {
                reads(expr, &locals, inputs);
            }
        }
    } else if let Some(bridge) = resolved.bridges.get(name) {
        if bridge_grants(program, bridge).into_iter().any(ontology) {
            return true;
        }
        inputs.push((bridge.theory.clone(), None));
        let theory = resolved.theories.get(&bridge.theory);
        for arm in &bridge.arms {
            let mut locals: Vec<&str> = arm.binders.iter().map(|b| b.text.as_str()).collect();
            if let Some(t) = theory {
                locals.extend(t.params.iter().map(|p| p.name.text.as_str()));
                locals.extend(t.defs.keys().map(String::as_str));
            }
            reads(&arm.body, &locals, inputs);
        }
    } else if let Some(reduction) = resolved.reductions.get(name) {
        if reduction
            .requires
            .iter()
            .chain(&reduction.grants)
            .any(ontology)
        {
            return true;
        }
        for arm in &reduction.arms {
            let locals: Vec<&str> = arm.binders.iter().map(|b| b.text.as_str()).collect();
            reads(&arm.body, &locals, inputs);
        }
    } else if let Some(claim) = resolved.claims.get(name) {
        if judges_ontology(&claim.judges, &[], inputs) {
            return true;
        }
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                reads(subject, &[], inputs);
                reads(condition, &[], inputs);
            }
            Goal::Prop(prop) => read_prop(prop, Vec::new(), inputs),
        }
    } else if let Some(condition) = resolved.conditions.get(name) {
        let params = condition
            .params
            .iter()
            .map(|p| p.name.text.as_str())
            .collect();
        read_prop(&condition.body, params, inputs);
    } else if let Some(cmp) = resolved.compares.get(name) {
        let statistics = cmp.accept_statistic_names();
        let locals: Vec<_> = statistics.iter().map(String::as_str).collect();
        if compare_carries_ontology(program, cmp) || judges_ontology(&cmp.judges, &locals, inputs) {
            return true;
        }
        inputs.extend(cmp.observed.iter().map(whole));
    } else if let Some(def) = resolved.defs.get(name) {
        if let Some(fixed) = &def.def.fixed {
            inputs.push(whole(&fixed.source));
        }
        let params: Vec<&str> = def
            .def
            .params
            .iter()
            .map(|p| p.name.text.as_str())
            .collect();
        for expr in def.def.expressions() {
            reads(expr, &params, inputs);
        }
    } else if let Some(table) = resolved.tables.get(name) {
        for cell in table.cells(column.as_deref()) {
            reads(cell, &[], inputs);
        }
    } else if let Some(convention) = resolved.conventions.get(name) {
        reads(&convention.value, &[], inputs);
    } else if let Some(nuis) = resolved.nuisances.get(name) {
        if nuis.assuming.iter().any(ontology) {
            return true;
        }
        reads(&nuis.prior, &[], inputs);
    } else if let Some(bounded) = resolved.bounded.get(name) {
        if bounded.assuming.iter().any(ontology) {
            return true;
        }
        reads(&bounded.bound, &["delta", &bounded.name], inputs);
    } else if let Some((owner, _)) = name.rsplit_once('.') {
        inputs.push((owner.to_string(), None));
    }
    false
}

fn check_supersessions(
    resolved: &ResolvedProgram,
    obs: &ResolvedObservable,
    diags: &mut Vec<Diagnostic>,
) {
    for stage in &obs.stages {
        let Stage::Supersedes { target, unless } = &stage.node else {
            continue;
        };
        let name = target.dotted();
        let replaced = resolved.observables.get(&name);
        let invalid = if obs.layer == Layer::Prediction {
            Some(format!(
                "benchmark `{}` cannot supersede an observation",
                obs.name
            ))
        } else if symbol_id(resolved, &name) == symbol_id(resolved, &obs.name) {
            Some(format!("`{name}` cannot supersede itself"))
        } else if replaced.is_some_and(|t| t.layer == Layer::Prediction) {
            Some(format!(
                "`{name}` is a benchmark. Only measurements and inferences can be superseded"
            ))
        } else {
            None
        };
        if let Some(message) = invalid {
            diags.push(error(
                Code::InvalidSupersession,
                stage.span,
                message,
                "declare `supersedes` on a deeper-tier `measurement` or `inference` and name the summary it replaces",
            ));
            continue;
        }
        let Some(replaced) = replaced else {
            continue;
        };
        let required: BTreeSet<String> = replaced
            .stages
            .iter()
            .flat_map(|s| match &s.node {
                Stage::Conditioned { requires, .. } => requires.as_slice(),
                _ => &[],
            })
            .map(Path::dotted)
            .collect();
        for path in unless {
            if !required.contains(&path.dotted()) {
                diags.push(error(
                    Code::InvalidSupersession,
                    path.span,
                    format!("`{name}` is not conditioned on `{}`", path.dotted()),
                    format!(
                        "name an assumption from the `conditioned on ... requires` clause of `{name}`"
                    ),
                ));
            }
        }
    }
}

type BridgeGrants = for<'p> fn(&'p ElaboratedProgram, &'p ResolvedBridge) -> Vec<&'p Path>;
type CompareOntology = fn(&ElaboratedProgram, &ResolvedCompare) -> bool;

pub fn check_epistemics(
    program: &ElaboratedProgram,
    bridge_grants: BridgeGrants,
    compare_carries_ontology: CompareOntology,
    diags: &mut Vec<Diagnostic>,
) {
    let resolved = &program.resolved;
    let mut ontology = OntologyCache::default();
    let inputs = |subject: &OntologySubject, inputs: &mut Vec<OntologySubject>| {
        ontology_inputs(
            program,
            bridge_grants,
            compare_carries_ontology,
            subject,
            inputs,
        )
    };
    for obs in resolved.observables.values() {
        let inference_help = |assumption: &str| {
            format!(
                "use `inference {}: {} {{ ... conditioned on model requires {assumption} }}` and keep the existing value and noise clauses",
                obs.name,
                type_text(&obs.ty)
            )
        };
        let has_lineage = obs
            .stages
            .iter()
            .any(|stage| matches!(&stage.node, Stage::DerivedFrom(paths) if !paths.is_empty()));
        if obs.layer == Layer::Prediction && !has_lineage {
            diags.push(error(
                Code::PredictionWithoutLineage,
                obs.name_span,
                format!("benchmark `{}` has no `derived from` lineage", obs.name),
                "add a `derived from` clause naming the inputs that contributed to the benchmark",
            ));
        }

        check_supersessions(resolved, obs, diags);

        if obs.layer == Layer::Measurement {
            for stage in &obs.stages {
                let paths: &[Path] = match &stage.node {
                    Stage::Conditioned { requires, .. } => requires,
                    Stage::Assuming(paths) | Stage::NoNoise(paths) => paths,
                    Stage::Noise { assuming, .. } => assuming,
                    _ => &[],
                };
                for path in paths {
                    let ontology = resolved
                        .assumptions
                        .get(&path.dotted())
                        .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology);
                    if ontology {
                        diags.push(error(
                            Code::OntologyInMeasurement,
                            path.span,
                            format!(
                                "measurement `{}` depends on the physical ontology `{}`",
                                obs.name,
                                path.dotted()
                            ),
                            inference_help(&path.dotted()),
                        ));
                    }
                }
                if let Stage::Shared { nuisance, .. } = &stage.node
                    && let Some(assuming) = shared_assuming(resolved, &nuisance.dotted())
                {
                    for path in assuming {
                        if resolved
                            .assumptions
                            .get(&path.dotted())
                            .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology)
                        {
                            diags.push(error(
                                Code::OntologyInMeasurement,
                                nuisance.span,
                                format!(
                                    "measurement `{}` pulls in physical ontology `{}` via shared systematic `{}`",
                                    obs.name,
                                    path.dotted(),
                                    nuisance.dotted()
                                ),
                                inference_help(&path.dotted()),
                            ));
                        }
                    }
                }
                let mut upstream = Vec::new();
                match &stage.node {
                    Stage::Shared { nuisance, .. }
                        if shared_assuming(resolved, &nuisance.dotted()).is_some_and(|a| {
                            !a.iter().any(|p| {
                                resolved
                                    .assumptions
                                    .get(&p.dotted())
                                    .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology)
                            })
                        }) =>
                    {
                        upstream.push((nuisance, None));
                    }
                    Stage::DerivedFrom(paths) => {
                        upstream.extend(paths.iter().map(|path| (path, None)))
                    }
                    _ => {}
                }
                for (expr, mut locals) in stage_reads(obs, &stage.node) {
                    crate::ast::data_names(
                        expr,
                        &mut locals,
                        &|source| resolved.is_table_name(source, None),
                        &mut |path, column| upstream.push((path, column)),
                    );
                }
                for (path, column) in upstream {
                    let ref_name = path.dotted();
                    if ontology.carries((ref_name.clone(), column.map(str::to_owned)), inputs) {
                        diags.push(error(
                            Code::OntologyInMeasurement,
                            path.span,
                            format!(
                                "measurement `{}` depends on `{ref_name}`, which carries a physical ontology",
                                obs.name
                            ),
                            inference_help("<assumption>"),
                        ));
                    }
                }
            }
        }

        let bounded = bounded_names(resolved, &obs.stages);
        let mut matrices = BTreeSet::new();
        for stage in &obs.stages {
            let Stage::Noise { model, .. } = &stage.node else {
                continue;
            };
            visit_names(model, &mut |path| {
                let name = path.dotted();
                if bounded.contains(&name) {
                    diags.push(error(
                        Code::BoundedInCovariance,
                        path.span,
                        format!(
                            "bounded systematic `{name}` is added to a statistical noise model"
                        ),
                        Code::BoundedInCovariance.explanation(),
                    ));
                }
                if resolved.artifacts.get(&name).is_some_and(|art| {
                    matches!(
                        art.kind,
                        ArtifactKind::Matrix | ArtifactKind::Fits | ArtifactKind::Csv
                    )
                }) {
                    matrices.insert(name);
                }
            });
        }

        let mut seen_shared: BTreeMap<SymbolId, Span> = BTreeMap::new();
        for stage in &obs.stages {
            let Stage::Shared { nuisance, .. } = &stage.node else {
                continue;
            };
            let nuisance_name = nuisance.dotted();
            let id = symbol_id(resolved, &nuisance_name);
            if let Some(&first_span) = seen_shared.get(&id) {
                let mut diag = error(
                    Code::NuisanceDoubleCounted,
                    nuisance.span,
                    format!(
                        "nuisance `{nuisance_name}` is shared more than once on `{}`",
                        obs.name
                    ),
                    "remove the duplicate `shared` clause",
                );
                diag.secondary.push(Label {
                    span: first_span,
                    text: "first shared here".into(),
                });
                diags.push(diag);
                continue;
            }
            seen_shared.insert(id.clone(), nuisance.span);
            for matrix in &matrices {
                let Some(pin) = resolved.artifacts[matrix]
                    .includes
                    .iter()
                    .find(|p| symbol_id(resolved, &p.dotted()) == id)
                else {
                    continue;
                };
                let mut diag = error(
                    Code::NuisanceDoubleCounted,
                    nuisance.span,
                    format!(
                        "nuisance `{nuisance_name}` is already included in covariance `{matrix}`"
                    ),
                    "remove the separate `shared` clause or use a covariance that excludes the nuisance",
                );
                diag.secondary.push(Label {
                    span: pin.span,
                    text: format!("`{matrix}` already includes `{nuisance_name}`"),
                });
                diags.push(diag);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Declared roles
// ---------------------------------------------------------------------------

fn axis_role_diagnostic(
    span: Span,
    context: &str,
    role: Option<&str>,
    reason: AxesRoleError,
) -> Diagnostic {
    if reason == AxesRoleError::Missing {
        return error(
            Code::RoleMismatch,
            span,
            format!("{context} omits `role`"),
            "add a declared `role` to every row of an axis manifest used by an observable or fit",
        );
    }
    let role = role.unwrap_or_default();
    let names = |matches: BTreeSet<String>| {
        matches
            .into_iter()
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (detail, help) = match reason {
        AxesRoleError::Missing => unreachable!(),
        AxesRoleError::Undeclared => (
            "which is not a declared role",
            "use a declared role name, or declare this role with `role <path> : <unit>`".into(),
        ),
        AxesRoleError::CaseMismatch(matches) => (
            "which differs in case from a declared role",
            format!("did you mean {}?", names(matches)),
        ),
        AxesRoleError::QualificationCollision => (
            "which matches both a declared role name and a module-qualified role name",
            "rename the role whose declared name collides with the module-qualified name".into(),
        ),
        AxesRoleError::Ambiguous(matches) => (
            "which several declared roles match",
            format!("use one of the qualified role names: {}", names(matches)),
        ),
    };
    error(
        Code::RoleMismatch,
        span,
        format!("{context} names role `{role}`, {detail}"),
        help,
    )
}

/// Every scalar observable has the dimension of its declared role, and every row of a vector
/// observable names a declared role of the observable's dimension. Returns the role of each axis row.
fn check_declared_roles(
    p: &ResolvedProgram,
    artifacts: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<String, Vec<Option<String>>> {
    let mut axes_roles = BTreeMap::new();
    for (name, artifact) in artifacts {
        if let LoadedArtifact::Axes(manifest, _) = artifact {
            let rows = manifest
                .items
                .iter()
                .map(|item| p.axis_item_role(item).ok().map(str::to_string))
                .collect();
            axes_roles.insert(name.clone(), rows);
        }
    }
    let mismatch = |span: Span, what: String, got: &Dim, role: &str, want: &Dim| {
        error(
            Code::DimensionMismatch,
            span,
            format!(
                "{what} has dimension {} but role `{role}` is declared with dimension {}",
                dim_text(got),
                dim_text(want)
            ),
            "give the observable the unit of its declared role, or declare a role of this dimension",
        )
    };
    for obs in p.observables.values() {
        let Type::Named { name, args, .. } = &obs.ty else {
            continue;
        };
        let [TypeArg::Name(first), unit] = args.as_slice() else {
            continue;
        };
        let dim = type_arg_dim(&p.units, unit);
        if name.text == "Scalar" {
            if let Some(role) = p.roles.get(&first.dotted())
                && !role.dim(&p.units).compatible(&dim)
            {
                diags.push(mismatch(
                    unit.span(),
                    format!("`{}`", obs.name),
                    &dim,
                    &role.name,
                    &role.dim(&p.units),
                ));
            }
            continue;
        }
        let Some(LoadedArtifact::Axes(manifest, _)) = artifacts.get(&first.dotted()) else {
            continue;
        };
        let mut reported = BTreeSet::new();
        for item in &manifest.items {
            if !reported.insert((item.role.as_deref(), item.role_key.as_deref())) {
                continue;
            }
            match p.axis_item_role(item) {
                Ok(key) => {
                    let role = &p.roles[key];
                    if p.fit_target(&obs.name).is_none() && !role.dim(&p.units).compatible(&dim) {
                        diags.push(mismatch(
                            unit.span(),
                            format!("`{}`", obs.name),
                            &dim,
                            &role.name,
                            &role.dim(&p.units),
                        ));
                    }
                }
                Err(why) => {
                    let undeclared = why == AxesRoleError::Undeclared;
                    let diag = axis_role_diagnostic(
                        first.span,
                        &format!("axis manifest `{}`", first.dotted()),
                        item.role.as_deref(),
                        why,
                    );
                    diags.push(if undeclared && let Some(role) = item.role.as_deref() {
                        diag.with_suggestion(role, p.roles.keys().map(|key| p.role_name(key)))
                    } else {
                        diag
                    });
                }
            }
        }
    }
    axes_roles
}

// ---------------------------------------------------------------------------
// Observable shapes and dimensions
// ---------------------------------------------------------------------------

fn shape_of(units: &Units, ty: &Type) -> Option<ObservableShape> {
    let Type::Named { name, args, .. } = ty else {
        return None;
    };
    let [TypeArg::Name(first), unit] = args.as_slice() else {
        return None;
    };
    let dim = type_arg_dim(units, unit);
    match name.text.as_str() {
        "Scalar" => Some(ObservableShape::Scalar {
            role: first.dotted(),
            dim,
        }),
        "Vector" => Some(ObservableShape::Vector {
            axes: first.dotted(),
            dim,
        }),
        _ => None,
    }
}

#[derive(Debug, Clone)]
enum Bind {
    Val(Dim),
    BareZero,
    Coordinate(coordinates::Identity, Dim),
    Named(SignatureType),
    Row(String),
}

fn type_bind(units: &Units, ty: &Type) -> Bind {
    SignatureType::from_type(units, ty).into_bind()
}

fn matrix_element_dim(units: &Units, ty: &Type) -> Option<Dim> {
    let Type::Named { args, .. } = ty else {
        return None;
    };
    match args.as_slice() {
        [] => Some(Dim::dimensionless()),
        [unit] => Some(type_arg_dim(units, unit)),
        _ => None,
    }
}

fn bind_value(bind: &Bind) -> Dim {
    match bind {
        Bind::Val(dim) | Bind::Coordinate(_, dim) => dim.clone(),
        Bind::BareZero => Dim::dimensionless(),
        Bind::Named(_) | Bind::Row(_) => Dim::Any,
    }
}

#[derive(Debug, Clone, PartialEq)]
enum SignatureType {
    Scalar(Dim),
    Named(String, Vec<SignatureArg>),
}

#[derive(Debug, Clone, PartialEq)]
enum SignatureArg {
    Dimension(Dim),
    Name(String),
}

impl SignatureType {
    fn from_type(units: &Units, ty: &Type) -> Self {
        match ty {
            Type::Unit(unit) => Self::Scalar(unit_dim(units, unit)),
            Type::Named { name, args, .. } if name.text == "Dimensionless" && args.is_empty() => {
                Self::Scalar(Dim::dimensionless())
            }
            Type::Named { name, args, .. } => Self::Named(
                name.text.clone(),
                args.iter()
                    .map(|arg| match arg {
                        TypeArg::Name(path) if path.dotted() != "Dimensionless" => {
                            SignatureArg::Name(path.dotted())
                        }
                        _ => SignatureArg::Dimension(type_arg_dim(units, arg)),
                    })
                    .collect(),
            ),
        }
    }

    fn into_bind(self) -> Bind {
        match self {
            Self::Scalar(dim) => Bind::Val(dim),
            named => Bind::Named(named),
        }
    }

    fn function_result(&self) -> Option<Self> {
        let Self::Named(name, args) = self else {
            return None;
        };
        if name != "Function" {
            return None;
        }
        Some(match args.last()? {
            SignatureArg::Dimension(dim) => Self::Scalar(dim.clone()),
            SignatureArg::Name(name) => Self::Named(name.clone(), Vec::new()),
        })
    }

    fn compatible(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Scalar(a), Self::Scalar(b)) => a.compatible(b),
            _ => self == other,
        }
    }

    fn text(&self) -> String {
        match self {
            Self::Scalar(dim) => dim_text(dim),
            Self::Named(name, args) if args.is_empty() => name.clone(),
            Self::Named(name, args) => {
                let args = args
                    .iter()
                    .map(|arg| match arg {
                        SignatureArg::Dimension(dim) => dim_text(dim),
                        SignatureArg::Name(name) => name.clone(),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{name}[{args}]")
            }
        }
    }
}

fn constant_dim(name: &str) -> Option<Dim> {
    Some(match name {
        "pi" | "ones" => Dim::dimensionless(),
        "inf" => Dim::Any,
        _ => return None,
    })
}

fn is_known_dimensionless(dim: &Dim) -> bool {
    matches!(dim, Dim::Known { .. }) && dim.is_dimensionless()
}

fn frac_text(label: &str, f: Frac) -> String {
    if f == Frac::ONE {
        label.to_string()
    } else if f.den == 1 {
        format!("{label}^{}", f.num)
    } else {
        format!("{label}^({}/{})", f.num, f.den)
    }
}

fn vec_text(v: &DimRatVec) -> Vec<String> {
    [
        ("length", v.l),
        ("time", v.t),
        ("mass", v.m),
        ("magnitude", v.mag),
        ("temperature", v.temp),
        ("angle", v.angle),
        ("electric current", v.current),
        ("amount of substance", v.amount),
    ]
    .into_iter()
    .filter(|(_, f)| !f.is_zero())
    .map(|(label, f)| frac_text(label, f))
    .collect()
}

pub fn dim_text(dim: &Dim) -> String {
    match dim {
        Dim::Any => "an unconstrained dimension".into(),
        Dim::Array { len, element } => {
            format!("an array of {len} elements of {}", dim_text(element))
        }
        Dim::Known {
            base,
            sym,
            log_scale,
        } => {
            let mut parts = vec_text(base);
            for (name, v) in sym {
                parts.push(format!("({})^{name}", vec_text(v).join(" ")));
            }
            if parts.is_empty() {
                if *log_scale {
                    "a dimensionless logarithm".into()
                } else {
                    "dimensionless".into()
                }
            } else {
                parts.join(" ")
            }
        }
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

fn reduce(n: i64, d: i64) -> Option<(i64, i64)> {
    if d == 0 {
        return None;
    }
    let g = gcd(n.unsigned_abs(), d.unsigned_abs());
    let n = i128::from(n) / i128::from(g);
    let d = i128::from(d) / i128::from(g);
    let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
    Some((i64::try_from(n).ok()?, i64::try_from(d).ok()?))
}

fn decimal_rat(d: &Decimal) -> Option<(i64, i64)> {
    let digits: i64 = d.digits.parse().ok()?;
    let scale = 10i64.checked_pow(d.exp10.unsigned_abs())?;
    if d.exp10 >= 0 {
        Some((digits.checked_mul(scale)?, 1))
    } else {
        reduce(digits, scale)
    }
}

fn const_rat(expr: &Expr) -> Option<(i64, i64)> {
    match &expr.kind {
        ExprKind::Number(d) => decimal_rat(d),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => {
            let (n, d) = const_rat(operand)?;
            Some((n.checked_neg()?, d))
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = const_rat(lhs)?;
            let (c, d) = const_rat(rhs)?;
            match op {
                BinOp::Add | BinOp::Sub => {
                    let rhs_num = c.checked_mul(b)?;
                    let lhs_num = a.checked_mul(d)?;
                    let num = if *op == BinOp::Add {
                        lhs_num.checked_add(rhs_num)?
                    } else {
                        lhs_num.checked_sub(rhs_num)?
                    };
                    reduce(num, b.checked_mul(d)?)
                }
                BinOp::Mul => reduce(a.checked_mul(c)?, b.checked_mul(d)?),
                BinOp::Div => reduce(a.checked_mul(d)?, b.checked_mul(c)?),
                _ => None,
            }
        }
        _ => None,
    }
}

fn const_frac(expr: &Expr) -> Option<Frac> {
    let (n, d) = const_rat(expr)?;
    Frac::try_new(n, d)
}

fn bare_zero(expr: &Expr) -> bool {
    matches!(const_rat(expr), Some((0, _)))
}

#[derive(Debug, Clone, Default)]
struct Scope<'p> {
    theory: Option<&'p ResolvedTheory>,
    locals: Vec<(String, Bind)>,
    mixin_template: bool,
}

impl<'p> Scope<'p> {
    fn in_theory(theory: Option<&'p ResolvedTheory>) -> Self {
        Self {
            theory,
            ..Self::default()
        }
    }

    fn in_definition(units: &Units, theory: Option<&'p ResolvedTheory>, def: &Def) -> Self {
        let mut scope = Self::in_theory(theory);
        for param in &def.params {
            scope.push(&param.name.text, type_bind(units, &param.ty));
        }
        scope
    }

    fn push(&mut self, name: &str, bind: Bind) {
        self.locals.push((name.to_string(), bind));
    }

    fn pop(&mut self) {
        self.locals.pop();
    }

    fn local(&self, name: &str) -> Option<&Bind> {
        self.locals
            .iter()
            .rev()
            .find(|(local, _)| local == name)
            .map(|(_, bind)| bind)
    }
}

enum ReferencedType<'p> {
    Value(SignatureType),
    Def(Option<&'p ResolvedTheory>, &'p Def),
}

enum Callee<'p> {
    NonCallable,
    Function(Dim),
    Def(Option<&'p ResolvedTheory>, &'p Def),
    Theory(&'p ResolvedTheory),
    ParamReplacingDef(Dim),
    Builtin(&'p str),
    Opaque,
}

/// A rule bound needs a known dimension throughout its scalar input expression.
pub fn certifies_scalar_input(
    p: &ResolvedProgram,
    typed_tables: &BTreeMap<String, TypedTable>,
    theory: Option<&ResolvedTheory>,
    expr: &Expr,
) -> bool {
    let shapes = BTreeMap::new();
    let artifacts = BTreeMap::new();
    let mut memo = DefDimensions::new();
    let mut typer = Typer::new(p, typed_tables, &artifacts, &shapes, &mut memo);
    typer.require_scalar = true;
    let dim = typer.infer(expr, &mut Scope::in_theory(theory));
    typer.diags.is_empty() && !dim.is_array()
}

fn arm_argument_dimensions(arm: &Arm, args: &[Arg], dims: Vec<Dim>) -> Option<Vec<Dim>> {
    if args.len() != arm.binders.len() {
        return None;
    }
    let mut slots = vec![None; args.len()];
    for (arg, dim) in args.iter().zip(dims) {
        let index = match &arg.name {
            Some(name) => arm
                .binders
                .iter()
                .position(|binder| binder.text == name.text)?,
            None => slots.iter().position(Option::is_none)?,
        };
        if slots[index].replace(dim).is_some() {
            return None;
        }
    }
    slots.into_iter().collect()
}

type CoordinateArms<'p> = BTreeMap<String, (Option<&'p ResolvedTheory>, &'p Arm)>;
pub type BoundCoordinateRoles<'p> = BTreeMap<(&'p str, &'p str), BTreeSet<&'p str>>;

struct CoordinateCalls<'p> {
    root: &'p str,
    arms: &'p CoordinateArms<'p>,
    bound_roles: &'p BoundCoordinateRoles<'p>,
    definitions: BTreeMap<(String, String), coordinates::Identity>,
}

struct CoordinateRow<'p> {
    unit: Dim,
    coordinates: &'p BTreeMap<&'p str, Dim>,
    matched_column: Option<&'p str>,
}

#[derive(Default)]
struct OdeChecks {
    signatures: BTreeMap<Span, OdeDimensions>,
    zero_aliases: BTreeSet<Span>,
}

struct OdeDimensions {
    inputs: Vec<(String, Dim)>,
    states: BTreeMap<String, Dim>,
}

pub fn coordinate_binding_dimensions<'p>(
    program: &ElaboratedProgram,
    at: &BTreeMap<&'p str, &BindingValue>,
    theory: Option<&'p ResolvedTheory>,
) -> BTreeMap<&'p str, Result<Dim, String>> {
    let mut dimensions: BTreeMap<_, _> = theory
        .into_iter()
        .flat_map(|theory| &theory.params)
        .map(|param| {
            (
                param.name.text.as_str(),
                Ok(bind_value(&type_bind(&program.resolved.units, &param.ty))),
            )
        })
        .collect();
    let mut memo = DefDimensions::new();
    let mut typer = Typer::new(
        &program.resolved,
        &program.typed_tables,
        &program.artifacts,
        &program.observable_shapes,
        &mut memo,
    );
    typer.known_dimensions = true;
    for (&name, binding) in at {
        let mut scope = Scope::default();
        let dim = match binding {
            BindingValue::Exact(expr) => typer.infer(expr, &mut scope),
            BindingValue::Interval { lo, hi } => typer.range_dim(lo, hi, &mut scope, true),
        };
        let diagnostic = typer.diags.drain(..).next();
        dimensions.insert(name, diagnostic.map_or(Ok(dim), |diag| Err(diag.message)));
    }
    dimensions
}

pub fn check_coordinate_arm(
    program: &ElaboratedProgram,
    role: &str,
    dimensions: impl Iterator<Item = Dim>,
    coordinates: &BTreeMap<&str, Dim>,
    arms: &CoordinateArms<'_>,
    bound_roles: &BoundCoordinateRoles<'_>,
) -> Result<(), String> {
    let mut memo = DefDimensions::new();
    let unit = program
        .resolved
        .roles
        .get(role)
        .map_or(Dim::Any, |r| r.dim(&program.resolved.units));
    let mut typer = Typer::in_row(program, unit, coordinates, &mut memo);
    typer.coordinate_calls = Some(CoordinateCalls {
        root: role,
        arms,
        bound_roles,
        definitions: BTreeMap::new(),
    });
    typer.coordinate_arm(role, dimensions);
    typer
        .diags
        .into_iter()
        .next()
        .map_or(Ok(()), |diag| Err(diag.message))
}

pub fn check_coordinate_stage(
    program: &ElaboratedProgram,
    observable: &ResolvedObservable,
    stage: &Stage,
    coordinates: &BTreeMap<&str, Dim>,
) -> Result<(), String> {
    let mut memo = DefDimensions::new();
    let unit = program
        .observable_shapes
        .get(&observable.name)
        .map_or(Dim::Any, |shape| shape.dim().clone());
    let mut typer = Typer::in_row(program, unit.clone(), coordinates, &mut memo);
    let bounded = bounded_names(&program.resolved, &observable.stages);
    typer.known_dimensions = matches!(stage, Stage::Conditioned { .. });
    typer.check_observable_stage(observable, stage, &unit, &bounded);
    if let Some(diag) = typer.diags.into_iter().next() {
        if let Some(column) = typer.coordinate_row.and_then(|row| row.matched_column) {
            return Err(format!(
                "measurement stage uses coordinate `{column}`: {}",
                diag.message
            ));
        }
        if matches!(stage, Stage::Conditioned { .. }) {
            return Err(format!("validity premise: {}", diag.message));
        }
    }
    Ok(())
}

pub fn check_fit_offset(
    program: &ElaboratedProgram,
    offset: &Expr,
    unit: &Dim,
    coordinates: &BTreeMap<&str, Dim>,
) -> Result<(), String> {
    let mut memo = DefDimensions::new();
    let mut typer = Typer::in_row(program, unit.clone(), coordinates, &mut memo);
    typer.known_dimensions = true;
    typer.expect_dim(offset, unit, &mut Scope::default(), "fit offset");
    typer
        .diags
        .into_iter()
        .next()
        .map_or(Ok(()), |diag| Err(diag.message))
}

struct Typer<'p, 'm> {
    holes: Option<Box<holes::Index<'p>>>,
    subscript_lengths: BTreeMap<(Option<Span>, Span), usize>,
    require_scalar: bool,
    role_arms: Option<&'m RoleArms<'p>>,
    active_arms: BTreeSet<Span>,
    checked_arms: BTreeMap<Span, Vec<Option<Vec<Dim>>>>,
    known_dimensions: bool,
    infer_coordinate_columns: bool,
    coordinate_calls: Option<CoordinateCalls<'p>>,
    coordinate_row: Option<CoordinateRow<'p>>,
    p: &'p ResolvedProgram,
    typed_tables: &'p BTreeMap<String, TypedTable>,
    artifacts: &'p BTreeMap<String, LoadedArtifact>,
    shapes: &'p BTreeMap<String, ObservableShape>,
    memo: &'m mut DefDimensions,
    result_types: BTreeMap<(Option<&'p str>, Span), SignatureType>,
    active: BTreeSet<(String, String)>,
    /// Present while checking ODE premises and claims in their own definition cache.
    ode_checks: Option<OdeChecks>,
    /// Number of reads in an enclosure proposition, or `None` where reads are forbidden.
    certified_reads: Option<usize>,
    diags: Vec<Diagnostic>,
}

impl<'p, 'm> Typer<'p, 'm> {
    fn in_row(
        program: &'p ElaboratedProgram,
        unit: Dim,
        coordinates: &'p BTreeMap<&'p str, Dim>,
        memo: &'m mut DefDimensions,
    ) -> Self {
        let mut typer = Self::new(
            &program.resolved,
            &program.typed_tables,
            &program.artifacts,
            &program.observable_shapes,
            memo,
        );
        typer.coordinate_row = Some(CoordinateRow {
            unit,
            coordinates,
            matched_column: None,
        });
        typer
    }

    fn new(
        p: &'p ResolvedProgram,
        typed_tables: &'p BTreeMap<String, TypedTable>,
        artifacts: &'p BTreeMap<String, LoadedArtifact>,
        shapes: &'p BTreeMap<String, ObservableShape>,
        memo: &'m mut DefDimensions,
    ) -> Self {
        Self {
            holes: None,
            subscript_lengths: BTreeMap::new(),
            require_scalar: false,
            role_arms: None,
            active_arms: BTreeSet::new(),
            checked_arms: BTreeMap::new(),
            known_dimensions: false,
            infer_coordinate_columns: false,
            coordinate_calls: None,
            coordinate_row: None,
            p,
            typed_tables,
            artifacts,
            shapes,
            memo,
            result_types: BTreeMap::new(),
            active: BTreeSet::new(),
            ode_checks: None,
            certified_reads: None,
            diags: Vec::new(),
        }
    }

    fn dim_error(&mut self, span: Span, message: String) {
        self.diags.push(error(
            Code::DimensionMismatch,
            span,
            message,
            "check the units and arithmetic so both sides carry the same physical dimension",
        ));
    }

    fn expression_error(&mut self, span: Span, message: String, help: &str) {
        self.diags
            .push(error(Code::DimensionMismatch, span, message, help));
    }

    fn column_error(&mut self, span: Span, table: &str, column: &str, columns: &[&str]) {
        let help = if columns.is_empty() {
            "declare columns on the table before indexing it".to_owned()
        } else {
            format!("available columns are `{}`", columns.join("`, `"))
        };
        self.expression_error(span, format!("`{table}` has no column `{column}`"), &help);
    }

    fn run(&mut self) {
        let p = self.p;
        for def in p.defs.values() {
            self.check_definition(None, &def.def);
        }
        for theory in p.theories.values() {
            for def in theory.defs.values() {
                self.check_definition(Some(theory), def);
            }
        }
        self.check_nuisances();
        self.check_conventions();
        self.check_observables();
        self.check_mixins();
        self.check_bridges();
        self.check_conditions();
        self.check_claims();
        self.check_compares();
        self.check_tables();
        for scope in self.p.scopes.values() {
            let check_blocks = scope
                .entries
                .iter()
                .filter(|entry| matches!(entry.node, ScopeEntry::AuditBlock { .. }))
                .count();
            for entry in &scope.entries {
                if let ScopeEntry::Policy(crate::ast::ScopePolicy::QDmap(value)) = &entry.node {
                    if check_blocks < 2 {
                        self.diags.push(error(
                            Code::MissingClause,
                            entry.span,
                            "`accept q_dmap` requires at least two check blocks",
                            "add another observation check block to this scope or remove the q_dmap cut",
                        ));
                    }
                    if q_from_str(value).is_none_or(|q| q.is_negative()) {
                        self.diags.push(error(
                            Code::UnexpectedToken,
                            entry.span,
                            "the q_dmap threshold must be a nonnegative number",
                            "use `accept q_dmap <= 9`",
                        ));
                    }
                }
                if let ScopeEntry::AuditBlock {
                    accept,
                    replacements,
                    ..
                } = &entry.node
                {
                    let mut groups = BTreeSet::new();
                    for budget in replacements {
                        let members: BTreeSet<_> =
                            budget.observed.iter().map(Path::dotted).collect();
                        if members.len() != budget.observed.len() || !groups.insert(members) {
                            self.diags.push(error(
                                Code::InvalidSupersession,
                                budget.accept.span,
                                "duplicate observation or repeated observation group in a replacement budget",
                                "name each observation once and supply one cut per routed group",
                            ));
                        }
                    }
                    for expr in accept {
                        if is_alpha_cut(expr) {
                            if scope
                                .alpha()
                                .and_then(q_from_str)
                                .is_none_or(|p| !p.is_positive() || p >= One::one())
                            {
                                self.diags.push(error(Code::MissingClause, expr.span,
                                    "`accept chi2 <= alpha` requires a scope alpha strictly between zero and one",
                                    "add a scope policy such as `alpha 0.05`"));
                            }
                        } else {
                            self.accept(expr, &mut Scope::default(), true);
                        }
                    }
                }
            }
        }
    }

    /// Inline table columns carry no units, so every cell must be a dimensionless exact number.
    fn check_tables(&mut self) {
        for table in self.p.tables.values() {
            for cell in table.cells(None) {
                if is_numeric_cell(cell) {
                    self.expect_dimensionless(cell, &mut Scope::default(), "a table cell");
                } else {
                    self.diags.push(error(
                        Code::DimensionMismatch,
                        cell.span,
                        "table cells must be exact numbers",
                        "write the cell as an exact number such as `1`, `-2/3` or `0.5`",
                    ));
                }
            }
        }
    }

    fn observable_dim(&self, name: &str) -> Dim {
        self.shapes
            .get(name)
            .map_or(Dim::Any, |shape| shape.dim().clone())
    }

    // A unitless exact zero can take a contextual unit. An explicit `0 kg` still has mass.
    fn ode_zero(&self, expr: &Expr) -> bool {
        self.ode_checks
            .as_ref()
            .is_some_and(|ode| ode.zero_aliases.contains(&expr.span) || bare_zero(expr))
    }

    fn zero_alias(&self, expr: &Expr, scope: &Scope<'p>) -> bool {
        match &expr.kind {
            ExprKind::Name(path) => {
                if !path.declaration
                    && let [id] = path.segments.as_slice()
                    && let Some(local) = scope.local(&id.text)
                {
                    return matches!(local, Bind::BareZero);
                }
                matches!(self.callee(path, scope), Callee::Def(_, def)
                    if def.params.is_empty() && def.ty.is_none() && self.ode_zero(&def.body))
            }
            ExprKind::Let { body, .. } => self.ode_zero(body),
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.ode_zero(operand),
            ExprKind::If { yes, no, .. } => self.ode_zero(yes) && self.ode_zero(no),
            _ => false,
        }
    }

    fn expect_dim(&mut self, expr: &Expr, want: &Dim, scope: &mut Scope<'p>, what: &str) {
        let before = self.diags.len();
        let got = self.infer(expr, scope);
        if let Some(holes) = &mut self.holes {
            holes.expect_dim(expr, want);
        }
        if self.diags.len() == before && !got.compatible(want) && !self.ode_zero(expr) {
            self.dim_error(
                expr.span,
                format!(
                    "{what} requires dimension {}, but the value has dimension {}",
                    dim_text(want),
                    dim_text(&got)
                ),
            );
        }
    }

    fn expect_dimensionless(&mut self, expr: &Expr, scope: &mut Scope<'p>, what: &str) {
        self.expect_dim(expr, &Dim::dimensionless(), scope, what);
    }

    fn noise_model(&mut self, model: &Expr, want: &Dim, scope: &mut Scope<'p>) {
        match &model.kind {
            ExprKind::Call { callee, args }
                if callee.builtin_ref() == Some("published_interval") =>
            {
                for arg in args {
                    if arg
                        .name
                        .as_ref()
                        .is_some_and(|n| n.text == "lower" || n.text == "upper")
                    {
                        self.expect_dim(&arg.value, want, scope, "a published interval endpoint");
                    } else {
                        self.expect_dimensionless(&arg.value, scope, "a published interval level");
                    }
                }
            }
            ExprKind::Call { callee, args } if callee.builtin_ref() == Some("published_limit") => {
                for arg in args {
                    self.expect_dimensionless(&arg.value, scope, "a published confidence level");
                }
            }
            ExprKind::Call { callee, args } if callee.builtin_ref() == Some("gaussian") => {
                if let Some(precision) = args
                    .iter()
                    .find(|arg| arg.name.as_ref().is_some_and(|n| n.text == "precision"))
                {
                    if args.len() != 1 {
                        self.diags.push(error(
                            Code::DuplicateClause,
                            model.span,
                            "`precision` must be the sole Gaussian noise argument",
                            "choose one of `sigma`, `cov`, or `precision`",
                        ));
                    }
                    let is_matrix = matches!(&precision.value.kind, ExprKind::Name(path)
                        if matches!(self.artifacts.get(&path.dotted()),
                            Some(LoadedArtifact::Matrix(..) | LoadedArtifact::Dense(..))));
                    if !is_matrix {
                        self.dim_error(
                            precision.value.span,
                            "Gaussian precision requires a matrix artifact".into(),
                        );
                    } else if let ExprKind::Name(path) = &precision.value.kind
                        && let Type::Named { args, .. } = &self.p.artifacts[&path.dotted()].ty
                        && let [unit] = args.as_slice()
                        && !type_arg_dim(&self.p.units, unit)
                            .compatible(&want.pow_const(Frac::from_int(-2)))
                    {
                        self.dim_error(
                            precision.value.span,
                            "precision matrix entries require the inverse square of the observable dimension".into(),
                        );
                    }
                    return;
                }
                for arg in args {
                    if arg.name.as_ref().is_some_and(|n| n.text == "sigma") {
                        self.expect_dim(&arg.value, want, scope, "the noise `sigma`");
                    } else if arg.name.as_ref().is_some_and(|n| n.text == "cov")
                        && let ExprKind::Name(path) = &arg.value.kind
                        && let Some(art) = self.p.artifacts.get(&path.dotted())
                        && matches!(
                            self.artifacts.get(&path.dotted()),
                            Some(LoadedArtifact::Matrix(..) | LoadedArtifact::Dense(..))
                        )
                        && let Type::Named { args, .. } = &art.ty
                        && let [unit] = args.as_slice()
                    {
                        if !type_arg_dim(&self.p.units, unit)
                            .compatible(&want.pow_const(Frac::from_int(2)))
                        {
                            self.dim_error(
                                arg.value.span,
                                "covariance matrix entries require the square of the observable dimension".into(),
                            );
                        }
                    } else {
                        self.infer(&arg.value, scope);
                    }
                }
            }
            _ => {
                self.infer(model, scope);
            }
        }
    }

    fn check_fixed_reference(&mut self, def: &Def) {
        let Some(fixed) = &def.fixed else { return };
        let p = self.p;
        let Some(source) = p.observables.get(&fixed.source.dotted()) else {
            return;
        };
        let Some(premise) = p.assumptions.get(&fixed.premise.dotted()) else {
            return;
        };
        let supplied = source.stages.iter().any(|stage| {
            matches!((&stage.node, &def.body.kind),
                (Stage::Value(Expr {kind:ExprKind::Name(a),..}), ExprKind::Name(b))
                if p.defs.contains_key(&a.dotted()) && symbol_id(p,&a.dotted()) == symbol_id(p,&b.dotted()))
        });
        if !supplied
            || !def.params.is_empty()
            || def.guard.is_some()
            || source.layer == Layer::Prediction
            || matches!(&source.ty, Type::Named { name,.. } if name.text == "Vector")
            || source
                .stages
                .iter()
                .any(|s| matches!(&s.node, Stage::Transform { .. } | Stage::Select { .. }))
        {
            self.diags.push(error(
                Code::InvalidArgument,
                def.body.span,
                "a fixed input must name the centre of its declared measurement or inference",
                "alias the scalar definition used directly as the source value",
            ));
        }
        if premise.kind != AssumptionKind::StatisticalModel || premise.statement.trim().is_empty() {
            self.diags.push(error(
                Code::InvalidArgument,
                fixed.premise.span,
                "a fixed input needs a statistical premise stating what is held fixed",
                "declare the statistical assumption and explain the conditioning or linearization",
            ));
        }
    }

    fn check_definition(&mut self, theory: Option<&'p ResolvedTheory>, def: &'p Def) {
        self.check_fixed_reference(def);
        let before = self.diags.len();
        self.def_dim(theory, def);
        // A directly annotated untyped cell is checked against its row when evaluated.
        if let Some(ty) = &def.ty
            && self.diags.len() == before
            && !self.untyped_table_cell(&def.body)
        {
            let want = SignatureType::from_type(&self.p.units, ty);
            match self.expr_result_type(
                &def.body,
                Scope::in_definition(&self.p.units, theory, def),
                0,
            ) {
                Ok(got) if !got.compatible(&want) => self.dim_error(
                    def.body.span,
                    format!(
                        "the body of `{}` has type {}, but its declared type is {}",
                        def.name.text,
                        got.text(),
                        want.text()
                    ),
                ),
                Err(why) => self.dim_error(
                    def.body.span,
                    format!(
                        "cannot establish the result type of `{}`: {why}",
                        def.name.text
                    ),
                ),
                _ => {}
            }
        }
    }

    fn untyped_table_cell(&self, expr: &Expr) -> bool {
        let ExprKind::Index { base, column } = &expr.kind else {
            return false;
        };
        let ExprKind::Name(path) = &base.kind else {
            return false;
        };
        let name = path.dotted();
        !self.typed_tables.contains_key(&name)
            && matches!(self.artifacts.get(&name),
                Some(LoadedArtifact::Table(table, _)) if table.columns.contains(&column.value))
    }

    fn def_dim(&mut self, theory: Option<&'p ResolvedTheory>, def: &'p Def) -> Dim {
        let key = (
            theory.map(|t| t.name.clone()).unwrap_or_default(),
            def.name.text.clone(),
        );
        if let Some(dim) = self.memo.get(&key) {
            return dim.clone();
        }
        let declared = def
            .ty
            .as_ref()
            .map(|ty| bind_value(&type_bind(&self.p.units, ty)));
        if self.active.len() >= 128 || !self.active.insert(key.clone()) {
            return if self.require_scalar || self.ode_checks.is_some() {
                Dim::Any
            } else {
                declared.unwrap_or(Dim::Any)
            };
        }
        let mut scope = Scope::in_definition(&self.p.units, theory, def);
        if let Some(guard) = &def.guard {
            self.infer(guard, &mut scope);
            if !is_predicate(guard) {
                self.dim_error(
                    guard.span,
                    format!(
                        "the domain guard of `{}` requires a boolean predicate",
                        def.name.text
                    ),
                );
            }
        }
        let result = match &declared {
            Some(want) => {
                let what = format!("the body of `{}`", def.name.text);
                self.expect_dim(&def.body, want, &mut scope, &what);
                want.clone()
            }
            None => self.infer(&def.body, &mut scope),
        };
        self.active.remove(&key);
        self.remember_coordinate(&key, &def.body, &scope);
        self.memo.insert(key, result.clone());
        result
    }

    fn theory_param(&self, theory: &ResolvedTheory, name: &str) -> Option<Bind> {
        theory
            .params
            .iter()
            .find(|param| param.name.text == name)
            .map(|param| type_bind(&self.p.units, &param.ty))
    }

    fn lookup_value(&mut self, path: &Path, scope: &Scope<'p>) -> Dim {
        let p = self.p;
        match path.segments.as_slice() {
            _ if path.role_ref().is_some() && self.coordinate_calls.is_some() => {
                self.call(path, &[], &mut scope.clone())
            }
            _ if let Some(role) = path.role_ref() => {
                self.check_role_arguments(path, &[], &[], scope);
                self.role_reference(role, None)
            }
            [single] => {
                let name = single.text.as_str();
                if !path.declaration
                    && let Some(bind) = scope.local(name)
                {
                    return bind_value(bind);
                }
                if let Some(theory) = scope.theory.filter(|_| !path.declaration) {
                    if let Some(bind) = self.theory_param(theory, name) {
                        return bind_value(&bind);
                    }
                    if let Some(def) = theory.defs.get(name) {
                        return self.def_value(Some(theory), def);
                    }
                }
                if let Some(def) = p.defs.get(name) {
                    return self.def_value(None, &def.def);
                }
                if let Some(shape) = self.shapes.get(name) {
                    return shape.dim().clone();
                }
                if let Some(nuis) = p.nuisances.get(name) {
                    return bind_value(&type_bind(&self.p.units, &nuis.ty));
                }
                if let Some(convention) = p.conventions.get(name) {
                    if self.require_scalar
                        || self.coordinate_row.is_some()
                        || self.ode_checks.is_some()
                    {
                        let key = ("@convention".to_owned(), name.to_owned());
                        if let Some(known) = self.memo.get(&key) {
                            return known.clone();
                        }
                        if self.active.len() >= 128 || !self.active.insert(key.clone()) {
                            return Dim::Any;
                        }
                        let mut scope = Scope::default();
                        let dim = if self.coordinate_row.is_some() || self.ode_checks.is_some() {
                            let declared = bind_value(&type_bind(&self.p.units, &convention.ty));
                            self.expect_dim(&convention.value, &declared, &mut scope, name);
                            declared
                        } else {
                            self.infer(&convention.value, &mut scope)
                        };
                        self.active.remove(&key);
                        self.remember_coordinate(&key, &convention.value, &scope);
                        self.memo.insert(key, dim.clone());
                        return dim;
                    }
                    return bind_value(&type_bind(&self.p.units, &convention.ty));
                }
                if let Some(row) = &self.coordinate_row
                    && let Some(LoadedArtifact::Dense(data, ..)) = self.artifacts.get(name)
                    && data.shape.len() == 1
                {
                    return row.unit.clone();
                }
                if let Some(art) = p.artifacts.get(name)
                    && let Some(dim) = matrix_element_dim(&self.p.units, &art.ty)
                {
                    match self.artifacts.get(name) {
                        Some(LoadedArtifact::Matrix(matrix, _)) => {
                            return Dim::array(
                                matrix.entries.len(),
                                Dim::array(matrix.entries.first().map_or(0, Vec::len), dim),
                            );
                        }
                        Some(LoadedArtifact::Dense(data, ..))
                            if let [rows, cols] = data.shape.as_slice() =>
                        {
                            return Dim::array(*rows, Dim::array(*cols, dim));
                        }
                        _ => {}
                    }
                }
                path.builtin_ref()
                    .and_then(constant_dim)
                    .unwrap_or(Dim::Any)
            }
            [head, member] => {
                if self.require_scalar || (!path.declaration && scope.local(&head.text).is_some()) {
                    return Dim::Any;
                }
                let Some(theory) = p.theories.get(&head.text) else {
                    return Dim::Any;
                };
                if let Some(bind) = self.theory_param(theory, &member.text) {
                    return bind_value(&bind);
                }
                match theory.defs.get(&member.text) {
                    Some(def) => self.def_value(Some(theory), def),
                    None => Dim::Any,
                }
            }
            _ => Dim::Any,
        }
    }

    fn role_reference(&mut self, role: &str, args: Option<(&[Arg], Vec<Dim>)>) -> Dim {
        if let Some((lexical, arm)) = self.role_arms.and_then(|resolve| resolve(role)) {
            match args {
                None => self.check_role_arm(role, lexical, arm, None),
                Some((args, dims)) => {
                    if let Some(dims) = arm_argument_dimensions(arm, args, dims) {
                        self.check_role_arm(role, lexical, arm, Some(dims));
                    }
                }
            }
        }
        self.p
            .roles
            .get(role)
            .map_or(Dim::Any, |role| role.dim(&self.p.units))
    }

    fn check_role_arm(
        &mut self,
        role: &str,
        lexical: Option<&'p ResolvedTheory>,
        arm: &'p Arm,
        dims: Option<Vec<Dim>>,
    ) {
        if self
            .checked_arms
            .get(&arm.span)
            .is_some_and(|seen| seen.contains(&dims))
            || self.active_arms.contains(&arm.span)
        {
            return;
        }
        if self.active_arms.len() >= 128 {
            self.dim_error(
                arm.span,
                "role bindings are nested too deeply to check their dimensions".into(),
            );
            return;
        }
        self.active_arms.insert(arm.span);
        let mut scope = Scope::in_theory(lexical);
        if let Some(dims) = &dims {
            for (binder, dim) in arm.binders.iter().zip(dims) {
                scope.push(&binder.text, Bind::Val(dim.clone()));
            }
        }
        // A bare role read supplies no locals. The arm reads lexical definitions,
        // conventions, and theory parameters directly.
        if let Some(role_decl) = self.p.roles.get(role) {
            let what = format!("the arm for role `{role}`");
            self.expect_dim(&arm.body, &role_decl.dim(&self.p.units), &mut scope, &what);
        }
        self.active_arms.remove(&arm.span);
        self.checked_arms.entry(arm.span).or_default().push(dims);
    }

    fn def_value(&mut self, theory: Option<&'p ResolvedTheory>, def: &'p Def) -> Dim {
        if def.params.is_empty() {
            self.def_dim(theory, def)
        } else {
            Dim::Any
        }
    }

    fn symbol_name(&self, path: &Path, scope: &Scope<'p>) -> String {
        if let [single] = path.segments.as_slice()
            && !path.declaration
            && scope.local(&single.text).is_none()
            && let Some(theory) = scope.theory
            && self.theory_param(theory, &single.text).is_some()
        {
            return format!("{}.{}", theory.name, single.text);
        }
        path.dotted()
    }

    fn callee(&self, path: &Path, scope: &Scope<'p>) -> Callee<'p> {
        let p = self.p;
        match path.segments.as_slice() {
            [single] => {
                let name = single.text.as_str();
                if !path.declaration
                    && let Some(bind) = scope.local(name)
                {
                    return match bind {
                        Bind::Named(ty) => ty
                            .function_result()
                            .map(|result| Callee::Function(bind_value(&result.into_bind())))
                            .unwrap_or(Callee::NonCallable),
                        Bind::Val(Dim::Any) if scope.mixin_template => Callee::Opaque,
                        _ => Callee::NonCallable,
                    };
                }
                if let Some(theory) = scope.theory.filter(|_| !path.declaration) {
                    if let Some(def) = theory.defs.get(name) {
                        return Callee::Def(Some(theory), def);
                    }
                    if p.parameter_replaces_def(theory, name)
                        && let Some(bind) = self.theory_param(theory, name)
                    {
                        return Callee::ParamReplacingDef(bind_value(&bind));
                    }
                    if let Some(Bind::Named(ty)) = self.theory_param(theory, name)
                        && let Some(result) = ty.function_result()
                    {
                        return Callee::Function(bind_value(&result.into_bind()));
                    }
                }
                if let Some(def) = p.defs.get(name) {
                    return Callee::Def(None, &def.def);
                }
                if let Some(theory) = p.theories.get(name) {
                    return Callee::Theory(theory);
                }
                match MATH_BUILTINS
                    .iter()
                    .find(|b| Some(**b) == path.builtin_ref())
                {
                    Some(builtin) => Callee::Builtin(builtin),
                    None => Callee::Opaque,
                }
            }
            [head, member]
                if !self.require_scalar
                    && (path.declaration || scope.local(&head.text).is_none()) =>
            {
                if let Some(theory) = p.theories.get(&head.text) {
                    if let Some(def) = theory.defs.get(&member.text) {
                        return Callee::Def(Some(theory), def);
                    }
                    if p.parameter_replaces_def(theory, &member.text)
                        && let Some(bind) = self.theory_param(theory, &member.text)
                    {
                        return Callee::ParamReplacingDef(bind_value(&bind));
                    }
                }
                Callee::Opaque
            }
            _ => Callee::Opaque,
        }
    }

    /// Binds `args` to `params` as the evaluators do. A `def` call must bind every parameter; a theory
    /// call leaves unbound parameters symbolic.
    fn check_args(
        &mut self,
        callee: &Path,
        params: &'p [Param],
        args: &[Arg],
        complete: bool,
        scope: &mut Scope<'p>,
    ) {
        let name = callee.dotted();
        let mut bound = BTreeSet::new();
        for arg in args {
            let param = match &arg.name {
                Some(named) => {
                    let param = params.iter().find(|p| p.name.text == named.text);
                    if param.is_none() {
                        self.call_error(
                            named.span,
                            format!("`{name}` has no parameter `{}`", named.text),
                        );
                    } else if !bound.insert(named.text.as_str()) {
                        self.call_error(
                            named.span,
                            format!("parameter `{}` of `{name}` is bound twice", named.text),
                        );
                    }
                    param
                }
                None => {
                    let param = params
                        .iter()
                        .find(|p| !bound.contains(p.name.text.as_str()));
                    match param {
                        Some(param) => {
                            bound.insert(param.name.text.as_str());
                        }
                        None => self.call_error(
                            arg.value.span,
                            format!("`{name}` takes {} argument(s)", params.len()),
                        ),
                    }
                    param
                }
            };
            match param.map(|param| (param, type_bind(&self.p.units, &param.ty))) {
                Some((param, Bind::Val(want))) => {
                    let what = format!("argument `{}` of `{name}`", param.name.text);
                    self.expect_dim(&arg.value, &want, scope, &what);
                }
                Some((param, Bind::Named(want))) if want.function_result().is_some() => {
                    let callable = match &arg.value.kind {
                        ExprKind::Name(path) => match self.callee(path, scope) {
                            Callee::Def(owner, def) if !def.params.is_empty() => {
                                let result = match &def.ty {
                                    Some(ty) => Ok(SignatureType::from_type(&self.p.units, ty)),
                                    None => self.expr_result_type(
                                        &def.body,
                                        Scope::in_definition(&self.p.units, owner, def),
                                        0,
                                    ),
                                };
                                let SignatureType::Named(_, signature) = &want else {
                                    unreachable!()
                                };
                                let types = def
                                    .params
                                    .iter()
                                    .map(|p| SignatureType::from_type(&self.p.units, &p.ty))
                                    .chain(result);
                                def.params.len() + 1 == signature.len()
                                    && types
                                        .map(|ty| match ty {
                                            SignatureType::Scalar(dim) => {
                                                SignatureArg::Dimension(dim)
                                            }
                                            other => SignatureArg::Name(other.text()),
                                        })
                                        .eq(signature.iter().cloned())
                            }
                            Callee::Builtin(_) => true,
                            _ => self
                                .expr_result_type(&arg.value, scope.clone(), 0)
                                .is_ok_and(|got| got.compatible(&want)),
                        },
                        _ => self
                            .expr_result_type(&arg.value, scope.clone(), 0)
                            .is_ok_and(|got| got.compatible(&want)),
                    };
                    if !callable {
                        self.dim_error(
                            arg.value.span,
                            format!(
                                "argument `{}` of `{name}` must be a function of type {}",
                                param.name.text,
                                want.text()
                            ),
                        );
                    }
                }
                Some((param, Bind::Named(want))) => {
                    match self.expr_result_type(&arg.value, scope.clone(), 0) {
                        Ok(got) if got.compatible(&want) => {}
                        Ok(got) => self.dim_error(
                            arg.value.span,
                            format!(
                                "argument `{}` of `{name}` has type {}, expected {}",
                                param.name.text,
                                got.text(),
                                want.text()
                            ),
                        ),
                        Err(why) => self.dim_error(
                            arg.value.span,
                            format!(
                                "cannot establish the type of argument `{}` of `{name}`: {why}",
                                param.name.text
                            ),
                        ),
                    }
                    self.infer(&arg.value, scope);
                }
                _ => {
                    self.infer(&arg.value, scope);
                }
            }
            if let (Some(holes), Some(param)) = (&mut self.holes, param) {
                holes.declared(&arg.value, &param.ty);
            }
        }
        let missing: Vec<&str> = params
            .iter()
            .map(|p| p.name.text.as_str())
            .filter(|p| !bound.contains(p))
            .collect();
        if complete && !missing.is_empty() {
            self.call_error(
                callee.span,
                format!("`{name}` is missing argument(s) `{}`", missing.join("`, `")),
            );
        }
    }

    fn call_error(&mut self, span: Span, message: String) {
        self.diags.push(error(
            Code::DimensionMismatch,
            span,
            message,
            "pass each declared parameter exactly once, positionally or by name",
        ));
    }

    fn infer_args(&mut self, args: &[Arg], scope: &mut Scope<'p>) -> Vec<Dim> {
        args.iter()
            .map(|arg| self.infer(&arg.value, scope))
            .collect()
    }

    fn coordinate_arm(&mut self, role: &str, dimensions: impl Iterator<Item = Dim>) {
        let Some((theory, arm)) = self
            .coordinate_calls
            .as_ref()
            .and_then(|calls| calls.arms.get(role))
            .copied()
        else {
            return;
        };
        let key = ("@role".to_string(), role.to_string());
        if self.active.len() >= 128 || !self.active.insert(key.clone()) {
            self.dim_error(
                arm.label.span,
                format!("cannot type the coordinate inputs of `{role}`"),
            );
            return;
        }
        let mut scope = Scope::in_theory(theory);
        for (binder, dim) in arm.binders.iter().zip(dimensions) {
            let label = self.binder_identity(role, &binder.text);
            scope.push(&binder.text, Bind::Coordinate(label, dim));
        }
        let want = self
            .p
            .roles
            .get(role)
            .map_or(Dim::Any, |r| r.dim(&self.p.units));
        self.expect_dim(
            &arm.body,
            &want,
            &mut scope,
            &format!("the axis-bound arm for `{role}`"),
        );
        self.active.remove(&key);
    }

    fn call(&mut self, callee: &Path, args: &[Arg], scope: &mut Scope<'p>) -> Dim {
        if let Some(role) = callee.role_ref()
            && let Some((_, arm)) = self
                .coordinate_calls
                .as_ref()
                .and_then(|calls| calls.arms.get(role))
                .copied()
            && !(args.is_empty() && !arm.binders.is_empty())
        {
            let mut unused: Vec<_> = self
                .p
                .arm_arguments(role, arm)
                .into_iter()
                .enumerate()
                .collect();
            let mut dims = vec![Dim::Any; unused.len()];
            for arg in args {
                let dim = self.infer(&arg.value, scope);
                let at = match &arg.name {
                    Some(name) => unused.iter().position(|(_, b)| *b == name.text),
                    None => (!unused.is_empty()).then_some(0),
                };
                let Some(at) = at else {
                    self.call_error(
                        arg.value.span,
                        format!("unexpected coordinate argument to `{role}`"),
                    );
                    continue;
                };
                let (index, input) = unused.remove(at);
                if self.p.roles[role].coordinates.is_empty() && arg.name.is_none() {
                    self.check_positional_input(role, input, &arg.value, scope);
                }
                dims[index] = dim;
            }
            if unused.is_empty() {
                self.coordinate_arm(role, dims.into_iter());
            } else {
                self.call_error(
                    callee.span,
                    format!("missing coordinate argument to `{role}`"),
                );
            }
            return self
                .p
                .roles
                .get(role)
                .map_or(Dim::Any, |r| r.dim(&self.p.units));
        }
        if let Some(role) = callee.role_ref() {
            let dims = self.infer_args(args, scope);
            self.check_role_arguments(callee, args, &dims, scope);
            return self.role_reference(role, Some((args, dims)));
        }
        if let Some(read) = self.p.certified_state(callee) {
            let actual = self.infer_args(args, scope);
            match &mut self.certified_reads {
                None => self.diags.push(error(
                    Code::MethodGoalMismatch,
                    callee.span,
                    format!(
                        "`{}` reads the solution that premise `{}` certifies, which only an `ode_enclosure` claim can read",
                        callee.dotted(),
                        read.premise.name
                    ),
                    "state the bound in a claim checked `by ode_enclosure`",
                )),
                Some(reads) => *reads += 1,
            }
            if args.len() != read.params.len() + 1 || args.iter().any(|a| a.name.is_some()) {
                let params: Vec<_> = read
                    .params
                    .iter()
                    .map(|(var, _)| var.text.as_str())
                    .collect();
                self.call_error(
                    callee.span,
                    format!(
                        "`{}` takes `{}` and then {}, positionally",
                        callee.dotted(),
                        read.ode.var.text,
                        if params.is_empty() {
                            "nothing else".to_owned()
                        } else {
                            format!("`{}`", params.join("`, `"))
                        }
                    ),
                );
                return Dim::Any;
            }
            let Some(signature) = self
                .ode_checks
                .as_ref()
                .and_then(|ode| ode.signatures.get(&read.ode.var.span))
            else {
                // A read outside an enclosure goal is already a method error.
                return Dim::Any;
            };
            for (i, ((arg, got), (name, want))) in
                args.iter().zip(actual).zip(&signature.inputs).enumerate()
            {
                if !got.compatible(want) && !self.ode_zero(&arg.value) {
                    self.diags.push(error(
                        Code::DimensionMismatch,
                        arg.value.span,
                        format!(
                            "argument {} (`{}`) of `{}` requires dimension {}, but the value has dimension {}",
                            i + 1, name, callee.dotted(), dim_text(want), dim_text(&got)
                        ),
                        "pass the independent variable first, then the parameters in declaration order, with their declared units",
                    ));
                }
            }
            return signature
                .states
                .get(read.state)
                .cloned()
                .unwrap_or(Dim::Any);
        }
        match self.callee(callee, scope) {
            Callee::Function(ret) => {
                self.infer_args(args, scope);
                ret
            }
            Callee::NonCallable => {
                self.infer_args(args, scope);
                self.dim_error(
                    callee.span,
                    format!("`{}` is a value and cannot be called", callee.dotted()),
                );
                Dim::Any
            }
            Callee::Opaque => {
                self.infer_args(args, scope);
                Dim::Any
            }
            Callee::ParamReplacingDef(dim) => {
                self.positional(&callee.dotted(), callee.span, args, 0);
                dim
            }
            Callee::Def(theory, def) => {
                self.check_args(callee, &def.params, args, true, scope);
                self.def_dim(theory, def)
            }
            Callee::Theory(theory) => {
                self.check_args(callee, &theory.params, args, false, scope);
                Dim::Any
            }
            Callee::Builtin(name) => self.builtin(name, callee.span, args, scope),
        }
    }

    fn positional(&mut self, name: &str, span: Span, args: &[Arg], arity: usize) {
        if args.iter().all(|a| a.name.is_none()) && args.len() == arity {
            return;
        }
        self.diags.push(error(
            Code::DimensionMismatch,
            span,
            format!("`{name}` takes {arity} positional argument(s)"),
            format!("call `{name}` with {arity} unnamed argument(s)"),
        ));
    }

    fn builtin(&mut self, name: &str, span: Span, args: &[Arg], scope: &mut Scope<'p>) -> Dim {
        if matches!(name, "interp_linear" | "interp_monotone") {
            return self.interpolation_dim(name, span, args, scope);
        }
        if name == "len"
            && let [arg] = args
            && let ExprKind::Name(path) = &arg.value.kind
            && (path.declaration || scope.local(&path.dotted()).is_none())
            && self.p.is_table_name(path, scope.theory)
        {
            self.positional(name, span, args, 1);
            self.table_name(&arg.value, scope);
            return Dim::dimensionless();
        }
        if matches!(name, "dot" | "len" | "matvec" | "transpose") {
            let dims = self.infer_args(args, scope);
            self.positional(
                name,
                span,
                args,
                if matches!(name, "len" | "transpose") {
                    1
                } else {
                    2
                },
            );
            return match (name, dims.as_slice()) {
                ("len", [Dim::Array { .. }]) => Dim::dimensionless(),
                (
                    "dot",
                    [
                        Dim::Array { len: n, element: a },
                        Dim::Array { len: m, element: b },
                    ],
                ) if n == m && !a.is_array() && !b.is_array() => a.mul_dim(b),
                ("transpose", [Dim::Array { len: rows, element }])
                    if let Dim::Array { len: cols, element } = element.as_ref() =>
                {
                    Dim::array(*cols, Dim::array(*rows, *element.clone()))
                }
                (
                    "matvec",
                    [
                        Dim::Array { len, element: row },
                        Dim::Array { len: n, element: b },
                    ],
                ) if let Dim::Array {
                    len: cols,
                    element: a,
                } = row.as_ref()
                    && cols == n
                    && !b.is_array() =>
                {
                    Dim::array(*len, a.mul_dim(b))
                }
                _ => {
                    let help = match name {
                        "len" => "pass one table, vector, or matrix",
                        "transpose" => "pass one matrix with equal-length rows",
                        "dot" => "pass two vectors of equal length",
                        _ => "pass a matrix and a vector whose length equals the number of columns",
                    };
                    let message = if name == "len" {
                        "`len` expected an inline table, typed table artifact, vector, or matrix"
                            .to_owned()
                    } else {
                        format!("incompatible shape for `{name}`")
                    };
                    self.expression_error(span, message, help);
                    Dim::Any
                }
            };
        }
        match name {
            "sinh" | "cosh" | "tanh" | "atan" | "asin" | "acos" => {
                let dims = self.infer_args(args, scope);
                if !matches!(args,[a] if a.name.is_none()) || dims != [Dim::dimensionless()] {
                    self.dim_error(
                        span,
                        format!("{name} requires one dimensionless positional argument"),
                    );
                }
                if matches!(name, "atan" | "asin" | "acos") {
                    Dim::from_vec(DimRatVec::ANGLE)
                } else {
                    Dim::dimensionless()
                }
            }
            "sin" | "cos" | "tan" => {
                let dims = self.infer_args(args, scope);
                if !matches!(args, [arg] if arg.name.is_none())
                    || dims != [Dim::from_vec(DimRatVec::ANGLE)]
                {
                    self.dim_error(
                        span,
                        format!("`{name}` requires one positional angle argument"),
                    );
                }
                Dim::dimensionless()
            }
            "log10" | "ln" | "exp" | "mod" | "chebyshev" => {
                let arity = if matches!(name, "mod" | "chebyshev") {
                    2
                } else {
                    1
                };
                self.positional(name, span, args, arity);
                for arg in args {
                    let what = format!("the argument of `{name}`");
                    self.expect_dimensionless(&arg.value, scope, &what);
                }
                if name == "chebyshev"
                    && let Some(degree) = args.first()
                    && (matches!(degree.value.kind, ExprKind::Number(_))
                        || const_rat(&degree.value).is_some())
                    && !const_rat(&degree.value).is_some_and(|(n, d)| {
                        d == 1 && (0..=crate::ast::MAX_CHEBYSHEV_DEGREE as i64).contains(&n)
                    })
                {
                    self.diags.push(error(
                        Code::InvalidArgument,
                        degree.value.span,
                        "`chebyshev` needs an exact integer degree from 0 to 64",
                        "write the degree as a whole number from 0 to 64",
                    ));
                }
                if name == "log10" {
                    Dim::log_scale()
                } else {
                    Dim::dimensionless()
                }
            }
            "sqrt" => {
                self.positional(name, span, args, 1);
                let dims = self.infer_args(args, scope);
                dims.first().map_or(Dim::Any, |d| {
                    if d.is_array() {
                        self.dim_error(span, "`sqrt` requires a scalar".into());
                    }
                    d.pow_const(Frac::new(1, 2))
                })
            }
            "abs" => {
                self.positional(name, span, args, 1);
                let dims = self.infer_args(args, scope);
                let dim = dims.into_iter().next().unwrap_or(Dim::Any);
                if dim.is_array() {
                    self.dim_error(span, "`abs` requires a scalar".into());
                }
                dim
            }
            "min" | "max" => {
                self.positional(name, span, args, 2);
                let mut acc: Option<Dim> = None;
                for arg in args {
                    let before = self.diags.len();
                    let dim = self.infer(&arg.value, scope);
                    if dim.is_array() {
                        self.dim_error(
                            arg.value.span,
                            format!("`{name}` requires scalar arguments"),
                        );
                    }
                    acc = Some(match acc {
                        None => dim,
                        Some(prev) => {
                            match self.additive_dim(&args[0].value, &prev, &arg.value, &dim) {
                                Some(next) => next,
                                None => {
                                    if self.diags.len() == before {
                                        self.dim_error(
                                            arg.value.span,
                                            format!(
                                                "`{name}` mixes {} with {}",
                                                dim_text(&prev),
                                                dim_text(&dim)
                                            ),
                                        );
                                    }
                                    prev
                                }
                            }
                        }
                    });
                }
                acc.unwrap_or(Dim::Any)
            }
            _ => {
                self.infer_args(args, scope);
                Dim::dimensionless()
            }
        }
    }

    fn interpolation_dim(
        &mut self,
        name: &str,
        span: Span,
        args: &[Arg],
        scope: &mut Scope<'p>,
    ) -> Dim {
        let Some(call) = crate::ast::InterpolationCall::parse(name, args) else {
            let help = match name {
                "interp_monotone" if args.len() == 5 => {
                    "only `interp_linear` accepts an error bound. Remove the fifth argument or use `interp_linear`"
                }
                "interp_monotone" => "write `interp_monotone(table, \"x\", \"y\", coordinate)`",
                _ => {
                    "write `interp_linear(table, \"x\", \"y\", coordinate)` with an optional fifth error-bound argument"
                }
            };
            self.expression_error(
                span,
                format!("`{name}` needs a table name, two quoted column names, and a coordinate"),
                help,
            );
            return Dim::Any;
        };
        let table = call.table.dotted();
        let shadowed = call.table.segments.first().is_some_and(|head| {
            scope.local(&head.text).is_some()
                || scope.theory.is_some_and(|theory| {
                    theory.defs.contains_key(&head.text)
                        || self.theory_param(theory, &head.text).is_some()
                })
        });
        if shadowed {
            self.expression_error(
                call.table.span,
                format!("a local binding hides the table name `{table}`"),
                "rename the local binding or qualify the table name",
            );
            return Dim::Any;
        }
        let Some((xd, yd)) = typed_tables::interpolation_dimensions(
            self.p,
            self.typed_tables,
            &table,
            call.x_column,
            call.y_column,
        ) else {
            let columns: Vec<&str> = if let Some(typed) = self.typed_tables.get(&table) {
                typed.columns.keys().map(String::as_str).collect()
            } else if let Some(inline) = self.p.tables.get(&table) {
                inline.columns.iter().map(|c| c.text.as_str()).collect()
            } else {
                self.expression_error(
                    call.table.span,
                    format!("`{table}` has no typed columns for interpolation"),
                    "use an inline table or declare the units of a pinned Table's columns in header order",
                );
                return Dim::Any;
            };
            for column in [call.x_column, call.y_column] {
                if !columns.contains(&column) {
                    self.column_error(span, &table, column, &columns);
                }
            }
            return Dim::Any;
        };
        self.expect_dim(call.x, &xd, scope, "the interpolation coordinate");
        if let Some(bound) = call.bound {
            self.expect_dim(bound, &yd, scope, "the interpolation error bound");
        }
        yd
    }

    fn infinite_endpoint(&mut self, bound: &Expr, scope: &Scope<'p>) -> bool {
        let bare = match &bound.kind {
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => operand,
            _ => bound,
        };
        matches!(&bare.kind, ExprKind::Name(path)
            if path.builtin_ref() == Some("inf")
                && scope.local("inf").is_none()
                && matches!(self.lookup_value(path, scope), Dim::Any))
    }

    fn range_dim(&mut self, lo: &Expr, hi: &Expr, scope: &mut Scope<'p>, strict: bool) -> Dim {
        let span = lo.span.merge(hi.span);
        // An infinite endpoint has no unit of its own. The ODE checker refuses unbounded boxes.
        let mut endpoint = |e| {
            if self.ode_checks.is_some() && self.infinite_endpoint(e, scope) {
                None
            } else {
                Some(self.infer(e, scope))
            }
        };
        let (lo_dim, hi_dim) = match (endpoint(lo), endpoint(hi)) {
            (None, None) => return Dim::dimensionless(),
            (lo, hi) => (lo.unwrap_or(Dim::Any), hi.unwrap_or(Dim::Any)),
        };
        if let Some(holes) = &mut self.holes {
            if !is_known_dimensionless(&hi_dim) {
                holes.expect_dim(lo, &hi_dim);
            }
            if !is_known_dimensionless(&lo_dim) {
                holes.expect_dim(hi, &lo_dim);
            }
        }
        if lo_dim.is_array() || hi_dim.is_array() {
            self.expression_error(
                span,
                "range endpoints must be scalar".into(),
                "supply one number or quantity at each endpoint",
            );
            return Dim::Any;
        }
        // Only zero has the same value in every unit of a guarded scalar input.
        let may_inherit_unit = |endpoint| {
            if self.ode_checks.is_some() {
                self.ode_zero(endpoint)
            } else {
                !strict || bare_zero(endpoint)
            }
        };
        let dim = match lo_dim.unify_additive(&hi_dim) {
            Some(dim) => dim,
            None if is_known_dimensionless(&lo_dim) && may_inherit_unit(lo) => hi_dim,
            None if is_known_dimensionless(&hi_dim) && may_inherit_unit(hi) => lo_dim,
            None => {
                self.dim_error(
                    span,
                    format!(
                        "range endpoints have dimensions {} and {}",
                        dim_text(&lo_dim),
                        dim_text(&hi_dim)
                    ),
                );
                return Dim::Any;
            }
        };
        if self.ode_checks.is_some() {
            self.check_ode_dimension(span, &dim, true);
        }
        dim
    }

    fn infer(&mut self, expr: &Expr, scope: &mut Scope<'p>) -> Dim {
        let before = self.diags.len();
        let dim = match &expr.kind {
            ExprKind::Number(_) => Dim::dimensionless(),
            ExprKind::Quantity { unit, .. } => unit_dim(&self.p.units, unit),
            ExprKind::Str(_) | ExprKind::Hole(_) | ExprKind::Error => Dim::Any,
            ExprKind::Name(path) => self.lookup_value(path, scope),
            ExprKind::Unary { op, operand } => {
                let dim = self.infer(operand, scope);
                match op {
                    UnOp::Neg => dim,
                    UnOp::Not => {
                        if dim.is_array() {
                            self.expression_error(
                                operand.span,
                                "logical negation requires a predicate".into(),
                                "compare scalar elements to form a predicate",
                            );
                        }
                        Dim::dimensionless()
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, scope),
            ExprKind::Chain { first, links } => {
                let mut prev = self.infer(first, scope);
                let mut zero = self.ode_zero(first);
                if prev.is_array() {
                    self.expression_error(
                        first.span,
                        "comparisons require scalar operands".into(),
                        "select an element or compute a scalar such as a dot product",
                    );
                }
                for (_, link) in links {
                    let before = self.diags.len();
                    let next = self.infer(link, scope);
                    if self.ode_zero(link) {
                        continue;
                    }
                    if self.diags.len() == before {
                        if next.is_array() {
                            self.expression_error(
                                link.span,
                                "comparisons require scalar operands".into(),
                                "select an element or compute a scalar such as a dot product",
                            );
                        } else if !zero && !prev.is_array() && !prev.compatible(&next) {
                            self.dim_error(
                                link.span,
                                format!(
                                    "comparison requires matching dimensions. The left side has dimension {} and the right side has dimension {}",
                                    dim_text(&prev),
                                    dim_text(&next)
                                ),
                            );
                        }
                    }
                    prev = next;
                    zero = false;
                }
                Dim::dimensionless()
            }
            ExprKind::Call { callee, args } => self.call(callee, args, scope),
            ExprKind::Deriv { var, body } => self.derivative_dim(var, body, scope),
            ExprKind::Let { var, value, body } => self.let_dim(&var.text, value, body, scope),
            ExprKind::If { guard, yes, no } => self.piecewise_dim(expr.span, guard, yes, no, scope),
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => self.fold_dim(op, &var.text, over, body, scope),
            ExprKind::Array(items) => self.array_dim(items, expr.span, scope),
            ExprKind::Subscript { base, index } => {
                if !is_numeric_cell(index) {
                    self.expression_error(
                        index.span,
                        "an array index must be numeric".into(),
                        "use a dimensionless integer index such as `0`",
                    );
                }
                self.expect_dimensionless(index, scope, "an array index");
                match self.infer(base, scope) {
                    Dim::Array { len, element } => {
                        self.subscript_lengths
                            .insert((scope.theory.map(|t| t.span), expr.span), len);
                        *element
                    }
                    _ => {
                        self.expression_error(
                            base.span,
                            "numeric indexing requires a vector or matrix".into(),
                            "index a vector or matrix, or use a quoted column name on a table row",
                        );
                        Dim::Any
                    }
                }
            }
            ExprKind::Lookup {
                var,
                table,
                predicate,
                body,
            } => self.lookup_dim(&var.text, table, predicate, body, scope),
            ExprKind::RowIndex { table, index } => {
                self.row_index_table(table, index, scope);
                self.dim_error(
                    expr.span,
                    "a table row requires a quoted column index".into(),
                );
                Dim::Any
            }
            ExprKind::Index { base, column } => self.index_dim(base, column, scope),
        };
        if let Some(holes) = &mut self.holes {
            holes.inferred(expr, scope, &dim);
        }
        if matches!(dim, Dim::Any)
            && (self.known_dimensions || (self.require_scalar && self.diags.is_empty()))
        {
            self.dim_error(expr.span, "expected a known scalar dimension".into());
        }
        if self.ode_checks.is_some() && self.diags.len() == before {
            // Powers of the same symbol can cancel locally. Across bindings two symbols
            // with the same spelling need not denote the same exponent.
            let crosses_scope = matches!(
                expr.kind,
                ExprKind::Name(_)
                    | ExprKind::Call { .. }
                    | ExprKind::Let { .. }
                    | ExprKind::Fold { .. }
                    | ExprKind::Lookup { .. }
            );
            self.check_ode_dimension(expr.span, &dim, crosses_scope);
            if is_known_dimensionless(&dim)
                && self.zero_alias(expr, scope)
                && let Some(checks) = &mut self.ode_checks
            {
                checks.zero_aliases.insert(expr.span);
            }
        }
        dim
    }

    fn check_ode_dimension(&mut self, span: Span, dim: &Dim, crosses_scope: bool) {
        match dim {
            Dim::Any => self.dim_error(span, "expected a known scalar dimension".into()),
            Dim::Array { element, .. } => self.check_ode_dimension(span, element, crosses_scope),
            Dim::Known { sym, .. } if crosses_scope && !sym.is_empty() => self.dim_error(
                span,
                "an ODE quantity's dimension cannot depend on a local exponent".into(),
            ),
            Dim::Known { .. } => {}
        }
    }

    fn array_dim(&mut self, items: &[Expr], span: Span, scope: &mut Scope<'p>) -> Dim {
        let Some((first, rest)) = items.split_first() else {
            self.expression_error(
                span,
                "a vector or matrix literal must be nonempty".into(),
                "supply at least one element in each row",
            );
            return Dim::Any;
        };
        let mut element = self.infer(first, scope);
        for item in rest {
            let next = self.infer(item, scope);
            if let Some(dim) = element.unify_additive(&next) {
                element = dim;
            } else {
                self.expression_error(
                    item.span,
                    "array elements must have matching dimensions and shapes".into(),
                    "use elements with the same physical dimension and matrix rows of the same length",
                );
            }
        }
        if matches!(&element, Dim::Array { element, .. } if element.is_array()) {
            self.expression_error(
                span,
                "array literals may have at most two dimensions".into(),
                "write a vector of scalars or a matrix of rows",
            );
            return Dim::Any;
        }
        if items.iter().any(|item| !is_numeric_cell(item)) {
            self.expression_error(
                span,
                "array elements must be numeric expressions".into(),
                "supply numeric values or expressions for the entries",
            );
        }
        Dim::array(items.len(), element)
    }

    fn fold_dim(
        &mut self,
        op: &Path,
        var: &str,
        over: &Expr,
        body: &Expr,
        scope: &mut Scope<'p>,
    ) -> Dim {
        let op = op.dotted();
        if matches!(op.as_str(), "integral" | "sum" | "prod")
            && matches!(over.kind, ExprKind::Array(_))
        {
            self.expression_error(
                over.span,
                format!("`{op}` cannot run over an array literal"),
                if op == "integral" {
                    "write `range(lo, hi)` or use `sum` with a table for a discrete fold"
                } else {
                    "write a table name for a discrete fold or use `integral` with `range(lo, hi)`"
                },
            );
            return Dim::Any;
        }
        if matches!(op.as_str(), "sum" | "prod") {
            let bind = if let Some((lo, hi)) = over.positional_range() {
                for (bound, label) in [(lo, "range lower bound"), (hi, "range upper bound")] {
                    if !self.infinite_endpoint(bound, scope) {
                        self.expect_integer_coordinate(bound, scope, label);
                    }
                }
                Bind::Val(Dim::dimensionless())
            } else {
                let Some(name) = self.table_name(over, scope) else {
                    return Dim::Any;
                };
                if self
                    .typed_tables
                    .get(&name)
                    .is_some_and(|table| table.nrows == 0)
                {
                    self.diags.push(error(
                        Code::InvalidFoldTable,
                        over.span,
                        format!("fold table `{name}` requires nonempty rows"),
                        Code::InvalidFoldTable.explanation(),
                    ));
                    return Dim::Any;
                }
                Bind::Row(name)
            };
            scope.push(var, bind);
            let body_dim = self.infer(body, scope);
            scope.pop();
            if op == "prod" && !is_known_dimensionless(&body_dim) {
                self.dim_error(body.span, "product bodies must be dimensionless".into());
            } else if op == "sum" && matches!(body_dim, Dim::Any | Dim::Array { .. }) {
                self.dim_error(
                    body.span,
                    "sum bodies require a known scalar dimension".into(),
                );
            }
            return body_dim;
        }
        let var_dim = match (&over.kind, op.as_str()) {
            (ExprKind::Call { callee, args }, "certified_root")
                if callee.builtin_ref() == Some("range")
                    && matches!(args.as_slice(), [lo, hi] if lo.name.is_none() && hi.name.is_none()) =>
            {
                self.range_dim(&args[0].value, &args[1].value, scope, true)
            }
            (_, "certified_root") => {
                self.dim_error(
                    over.span,
                    "certified_root requires a bracket written as range(lo, hi)".into(),
                );
                Dim::Any
            }
            (ExprKind::Call { callee, args }, "integral")
                if callee.builtin_ref() == Some("range") && args.len() >= 2 =>
            {
                self.range_dim(&args[0].value, &args[1].value, scope, self.require_scalar)
            }
            _ => {
                self.infer(over, scope);
                Dim::Any
            }
        };
        scope.push(var, Bind::Val(var_dim.clone()));
        let body_dim = self.infer(body, scope);
        scope.pop();
        match op.as_str() {
            "integral" => body_dim.mul_dim(&var_dim),
            "certified_root" => {
                if matches!(body_dim, Dim::Any | Dim::Array { .. }) && !scope.mixin_template {
                    self.dim_error(
                        body.span,
                        "certified_root requires a scalar residual".into(),
                    );
                }
                var_dim
            }
            _ => Dim::Any,
        }
    }

    fn table_name(&mut self, expr: &Expr, scope: &Scope<'p>) -> Option<String> {
        if let ExprKind::Name(path) = &expr.kind {
            let name = path.dotted();
            if (path.declaration || scope.local(&name).is_none())
                && self.p.is_table_name(path, scope.theory)
            {
                if self.p.tables.contains_key(&name) || self.typed_tables.contains_key(&name) {
                    return Some(name);
                }
                self.dim_error(
                    expr.span,
                    format!("table `{name}` requires loaded data and one declared unit per column"),
                );
                return None;
            }
        }
        self.diags.push(error(
            Code::InvalidFoldTable,
            expr.span,
            "expected an inline table or typed table artifact",
            "use the name of a `table` declaration or an artifact with a declared unit for each column",
        ));
        None
    }

    fn expect_integer_coordinate(&mut self, expr: &Expr, scope: &mut Scope<'p>, what: &str) {
        let dim = self.infer(expr, scope);
        if !is_known_dimensionless(&dim) || !is_numeric_cell(expr) {
            self.dim_error(expr.span, format!("{what} must be a dimensionless scalar"));
        }
    }

    fn row_index_table(
        &mut self,
        table: &Expr,
        index: &Expr,
        scope: &mut Scope<'p>,
    ) -> Option<String> {
        self.expect_integer_coordinate(index, scope, "row index");
        self.table_name(table, scope)
    }

    fn lookup_dim(
        &mut self,
        var: &str,
        table: &Expr,
        predicate: &Expr,
        body: &Expr,
        scope: &mut Scope<'p>,
    ) -> Dim {
        let Some(name) = self.table_name(table, scope) else {
            return Dim::Any;
        };
        scope.push(var, Bind::Row(name));
        self.infer(predicate, scope);
        if !is_predicate(predicate) {
            self.dim_error(
                predicate.span,
                "lookup where requires a comparison or boolean predicate".into(),
            );
        }
        let dim = self.infer(body, scope);
        scope.pop();
        if matches!(dim, Dim::Any | Dim::Array { .. }) || !is_numeric_cell(body) {
            self.dim_error(
                body.span,
                "lookup body requires a known scalar dimension".into(),
            );
        }
        dim
    }

    fn index_dim(
        &mut self,
        base: &Expr,
        column: &crate::ast::StrLit,
        scope: &mut Scope<'p>,
    ) -> Dim {
        let table = match &base.kind {
            ExprKind::RowIndex { table, index } => {
                match self.row_index_table(table, index, scope) {
                    Some(name) => Some(name),
                    None => return Dim::Any,
                }
            }
            ExprKind::Name(path) => {
                let name = path.dotted();
                if let Some(dim) = scope.local(&format!("{}[{}]", name, column.value)) {
                    return bind_value(dim);
                }
                match scope.local(&name) {
                    Some(Bind::Row(table)) => Some(table.clone()),
                    None if self.typed_tables.contains_key(&name) => Some(name),
                    None => {
                        if let Some(LoadedArtifact::Table(table, _)) = self.artifacts.get(&name) {
                            if !table.columns.contains(&column.value) {
                                self.missing_column(
                                    column,
                                    table.columns.iter().map(String::as_str),
                                );
                                return Dim::Any;
                            }
                            if let Some(row) = &mut self.coordinate_row {
                                if let Some(key) =
                                    coordinates::column_binder(self.p, &name, &column.value)
                                    && let Some((&name, dim)) = row.coordinates.get_key_value(key)
                                {
                                    row.matched_column.get_or_insert(name);
                                    return dim.clone();
                                }
                                return row.unit.clone();
                            }
                            if self.infer_coordinate_columns {
                                return self
                                    .source_column_dim(&name, &column.value)
                                    .unwrap_or(Dim::Any);
                            }
                        }
                        None
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(table) = table {
            if let Some(inline) = self.p.tables.get(&table) {
                if inline.columns.iter().any(|c| c.text == column.value) {
                    return Dim::dimensionless();
                }
                self.missing_column(column, inline.columns.iter().map(|name| name.text.as_str()));
                return Dim::Any;
            }
            if let Some(typed) = self.typed_tables.get(&table) {
                if let Some((ty, _)) = typed.columns.get(&column.value) {
                    return type_arg_dim(&self.p.units, ty);
                }
                self.missing_column(column, typed.columns.keys().map(String::as_str));
                return Dim::Any;
            }
            self.dim_error(
                column.span,
                format!("table has no column `{}`", column.value),
            );
            return Dim::Any;
        }
        if self.infer(base, scope).is_array() {
            self.expression_error(
                column.span,
                "vectors and matrices require a numeric subscript".into(),
                "use a dimensionless integer index such as `0`",
            );
        }
        Dim::Any
    }

    fn missing_column<'a>(
        &mut self,
        column: &crate::ast::StrLit,
        columns: impl IntoIterator<Item = &'a str>,
    ) {
        self.diags.push(error(
            Code::DimensionMismatch,
            column.span,
            format!("table has no column `{}`", column.value),
            plumb_domain::data::csv::column_help(&column.value, columns),
        ));
    }

    fn derivative_dim(&mut self, var: &Path, body: &Expr, scope: &mut Scope<'p>) -> Dim {
        let body = self.infer(body, scope);
        let coordinate = self.lookup_value(var, scope);
        if let Some(holes) = &mut self.holes {
            holes.derivative(var, &coordinate);
        }
        body.div_dim(&coordinate)
    }
    fn let_dim(&mut self, name: &str, value: &Expr, body: &Expr, scope: &mut Scope<'p>) -> Dim {
        let dim = self.infer(value, scope);
        if let Some(holes) = &mut self.holes {
            holes.let_binding(name, value, body);
        }
        let bind = if self.ode_zero(value) {
            Bind::BareZero
        } else if let Some(key) = self.coordinate_identity(value, scope) {
            Bind::Coordinate(key, dim.clone())
        } else if matches!(dim, Dim::Any) {
            self.expr_result_type(value, scope.clone(), 0)
                .map(SignatureType::into_bind)
                .unwrap_or(Bind::Val(dim))
        } else {
            Bind::Val(dim)
        };
        scope.push(name, bind);
        let result = self.infer(body, scope);
        scope.pop();
        result
    }

    // Branches and result types need a known dimension before there is a consumer row.
    // Keep source-derived types out of the ordinary definition cache.
    fn infer_result_dim(&mut self, expr: &Expr, scope: &mut Scope<'p>) -> Dim {
        let before = self.diags.len();
        let dim = self.infer(expr, scope);
        if !matches!(dim, Dim::Any)
            || self.diags.len() != before
            || self.known_dimensions
            || self.coordinate_row.is_some()
            || self.ode_checks.is_some()
            || self.artifacts.is_empty()
        {
            return dim;
        }
        let mut memo = DefDimensions::new();
        let mut typer = Typer::new(
            self.p,
            self.typed_tables,
            self.artifacts,
            self.shapes,
            &mut memo,
        );
        typer.active.clone_from(&self.active);
        typer.infer_coordinate_columns = true;
        typer.known_dimensions = true;
        let dim = typer.infer(expr, scope);
        if typer.diags.is_empty() {
            dim
        } else {
            Dim::Any
        }
    }

    fn piecewise_dim(
        &mut self,
        span: Span,
        guard: &Expr,
        yes: &Expr,
        no: &Expr,
        scope: &mut Scope<'p>,
    ) -> Dim {
        self.infer(guard, scope);
        if !is_predicate(guard) {
            self.dim_error(
                guard.span,
                "if requires a comparison or boolean predicate".into(),
            );
        }
        let a = self.infer_result_dim(yes, scope);
        let b = self.infer_result_dim(no, scope);
        if !matches!(a, Dim::Any)
            && !matches!(b, Dim::Any)
            && let Some(d) = self.additive_dim(yes, &a, no, &b)
            && is_numeric_cell(yes)
            && is_numeric_cell(no)
        {
            d
        } else {
            self.dim_error(
                span,
                "if arms must have compatible scalar dimensions".into(),
            );
            Dim::Any
        }
    }

    fn additive_dim(&self, lhs: &Expr, l: &Dim, rhs: &Expr, r: &Dim) -> Option<Dim> {
        l.unify_additive(r).or_else(|| {
            if !r.is_array() && self.ode_zero(lhs) {
                Some(r.clone())
            } else if !l.is_array() && self.ode_zero(rhs) {
                Some(l.clone())
            } else {
                None
            }
        })
    }

    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, scope: &mut Scope<'p>) -> Dim {
        let before = self.diags.len();
        let l = self.infer(lhs, scope);
        let r = self.infer(rhs, scope);
        if (l.is_array() || r.is_array())
            && !match op {
                BinOp::Add | BinOp::Sub => l.is_array() && r.is_array(),
                BinOp::Mul => l.is_array() != r.is_array(),
                BinOp::Div => !r.is_array(),
                _ => false,
            }
        {
            let help = match op {
                BinOp::Add | BinOp::Sub => "use two arrays of the same shape and element dimension",
                BinOp::Mul => "multiply by a scalar or use `dot` or `matvec` for a product",
                BinOp::Div => "divide by a scalar",
                _ => "select a scalar element before applying this operator",
            };
            self.expression_error(
                rhs.span,
                "operator is not defined for these vector or matrix operands".into(),
                help,
            );
            return Dim::Any;
        }
        match op {
            BinOp::Add | BinOp::Sub => match self.additive_dim(lhs, &l, rhs, &r) {
                Some(dim) => dim,
                None => {
                    if self.diags.len() == before {
                        let verb = if op == BinOp::Add { "add" } else { "subtract" };
                        let message =
                            format!("cannot {verb} {} and {}", dim_text(&l), dim_text(&r));
                        if l.is_array() {
                            self.expression_error(
                                rhs.span,
                                message,
                                "use two arrays of the same shape and element dimension",
                            );
                        } else {
                            self.dim_error(rhs.span, message);
                        }
                    }
                    l
                }
            },
            BinOp::Mul => l.mul_dim(&r),
            BinOp::Div => l.div_dim(&r),
            BinOp::Pow => {
                if self.diags.len() == before && !r.is_dimensionless() {
                    self.dim_error(
                        rhs.span,
                        format!("an exponent must be dimensionless, found {}", dim_text(&r)),
                    );
                }
                if let Some(exp) = const_frac(rhs) {
                    l.pow_const(exp)
                } else if let ExprKind::Name(path) = &rhs.kind {
                    l.pow_sym(&self.symbol_name(path, scope))
                } else if is_known_dimensionless(&l) {
                    Dim::dimensionless()
                } else {
                    if self.diags.len() == before && !matches!(l, Dim::Any) {
                        self.dim_error(
                            rhs.span,
                            format!("cannot raise {} to a non-constant exponent", dim_text(&l)),
                        );
                    }
                    Dim::Any
                }
            }
            BinOp::And | BinOp::Or => Dim::dimensionless(),
        }
    }

    fn prop(&mut self, prop: &Prop, scope: &mut Scope<'p>) {
        match prop {
            Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
                let bind = match domain {
                    Domain::Interval { lo, hi, .. } => {
                        let dim = self.range_dim(lo, hi, scope, self.require_scalar);
                        if self.ode_zero(lo) && self.ode_zero(hi) {
                            Bind::BareZero
                        } else {
                            Bind::Val(dim)
                        }
                    }
                    Domain::Family(table) => Bind::Row(table.dotted()),
                };
                scope.push(&var.text, bind);
                self.prop(body, scope);
                scope.pop();
            }
            Prop::Limit { var, to, lhs, rhs } => {
                self.infer(to, scope);
                scope.push(&var.text, Bind::Val(Dim::Any));
                let before = self.diags.len();
                let l = self.infer(lhs, scope);
                let r = self.infer(rhs, scope);
                if self.diags.len() == before && !l.compatible(&r) {
                    self.dim_error(
                        rhs.span,
                        format!("limit of {} cannot tend to {}", dim_text(&l), dim_text(&r)),
                    );
                }
                scope.pop();
            }
            Prop::Invariant {
                target,
                vars,
                images,
            } => {
                let p = self.p;
                let theory = p
                    .bridges
                    .get(&target.dotted())
                    .and_then(|bridge| p.theories.get(&bridge.theory))
                    .or_else(|| p.theories.get(&target.dotted()));
                let mut inner = Scope {
                    theory: theory.or(scope.theory),
                    locals: scope.locals.clone(),
                    mixin_template: scope.mixin_template,
                };
                for (var, image) in vars.iter().zip(images) {
                    match theory.and_then(|t| self.theory_param(t, &var.text)) {
                        Some(Bind::Val(want)) => {
                            let what = format!("the image of `{}`", var.text);
                            self.expect_dim(image, &want, &mut inner, &what);
                        }
                        _ => {
                            self.infer(image, &mut inner);
                        }
                    }
                }
            }
            Prop::Ode(ode) => self.ode(ode, scope),
            Prop::Holds(expr) => {
                self.infer(expr, scope);
                if let Some(holes) = &mut self.holes {
                    holes.predicate(expr);
                }
            }
        }
    }

    // States carry the dimension of their initial values and each right-hand side is a rate per
    // unit of the independent variable. A residual bound is a rate of its state and an error bound
    // has the state's dimension, so bounds shared by a piece need states of one dimension.
    fn ode(&mut self, ode: &crate::ast::Ode, scope: &mut Scope<'p>) {
        let Domain::Interval { lo, hi, .. } = &ode.domain else {
            return;
        };
        let time = self.range_dim(lo, hi, scope, self.require_scalar);
        let mut states = BTreeMap::new();
        for eq in &ode.equations {
            let before = self.diags.len();
            let dim = self.ode_state_dim(ode, eq, &time, scope);
            if dim.is_array() {
                self.dim_error(eq.initial.span, "an ODE state must be scalar".into());
            } else if self.ode_checks.is_some() && self.diags.len() == before {
                self.check_ode_dimension(eq.initial.span, &dim, true);
                self.check_ode_dimension(eq.rhs.span, &dim.div_dim(&time), true);
            }
            states.insert(eq.state.text.clone(), dim);
        }
        for eq in &ode.equations {
            if let Some(within) = &eq.within {
                let what = format!("the initial tolerance for `{}`", eq.state.text);
                self.expect_dim(within, &states[&eq.state.text], scope, &what);
            }
        }
        for on in ode.pieces.iter().filter_map(|piece| piece.on.as_ref()) {
            self.expect_dim(&on.lo, &time, scope, "the start of a piece");
            self.expect_dim(&on.hi, &time, scope, "the end of a piece");
        }
        scope.push(&ode.var.text, Bind::Val(time.clone()));
        for surrogate in ode.pieces.iter().flat_map(|piece| &piece.surrogates) {
            if let Some(dim) = states.get(&surrogate.state.text) {
                let what = format!("the surrogate for `{}`", surrogate.state.text);
                self.expect_dim(&surrogate.value, dim, scope, &what);
            }
        }
        for (name, dim) in &states {
            scope.push(name, Bind::Val(dim.clone()));
        }
        for eq in &ode.equations {
            let what = format!("the rate of `{}`", eq.state.text);
            self.expect_dim(
                &eq.rhs,
                &states[&eq.state.text].div_dim(&time),
                scope,
                &what,
            );
        }
        for _ in &states {
            scope.pop();
        }
        scope.pop();
        for piece in &ode.pieces {
            for surrogate in &piece.surrogates {
                if let (Some(bounds), Some(dim)) =
                    (&surrogate.bounds, states.get(&surrogate.state.text))
                {
                    self.ode_bounds(bounds, dim, &time, scope, &surrogate.state.text);
                }
            }
            let Some(bounds) = &piece.bounds else {
                continue;
            };
            let shared: Vec<(&str, &Dim)> = piece
                .surrogates
                .iter()
                .filter(|s| s.bounds.is_none())
                .filter_map(|s| Some((s.state.text.as_str(), states.get(&s.state.text)?)))
                .collect();
            let Some((first, dim)) = shared.first() else {
                continue;
            };
            if let Some((other, other_dim)) = shared.iter().find(|(_, d)| !d.compatible(dim)) {
                self.expression_error(
                    bounds.residual.span,
                    format!(
                        "one residual bound and one error bound apply to `{first}` with dimension {} and `{other}` with dimension {}",
                        dim_text(dim),
                        dim_text(other_dim)
                    ),
                    "give each surrogate its own bounds: `y approx s residual <= eps, error <= delta`",
                );
                continue;
            }
            self.ode_bounds(bounds, dim, &time, scope, first);
        }
        if let Some(checks) = &mut self.ode_checks {
            // At this point only the enclosing quantifiers remain. Preserve every slot,
            // including parameters shadowed by a later parameter or by time.
            let mut inputs = vec![(ode.var.text.clone(), time)];
            inputs.extend(
                scope
                    .locals
                    .iter()
                    .map(|(name, bind)| (name.clone(), bind_value(bind))),
            );
            checks
                .signatures
                .insert(ode.var.span, OdeDimensions { inputs, states });
        }
    }

    fn ode_state_dim(
        &mut self,
        ode: &crate::ast::Ode,
        eq: &crate::ast::OdeEquation,
        time: &Dim,
        scope: &mut Scope<'p>,
    ) -> Dim {
        // A bare zero needs a unit from the same component. Only the surrogate sees time.
        let hint = |typer: &mut Self, expr: &Expr, scope: &mut Scope<'p>| {
            let dim = typer.infer(expr, scope);
            (!typer.ode_zero(expr)).then_some(dim)
        };
        if let Some(dim) = hint(self, &eq.initial, scope)
            .or_else(|| eq.within.as_ref().and_then(|e| hint(self, e, scope)))
        {
            return dim;
        }
        for piece in &ode.pieces {
            let Some(s) = piece
                .surrogates
                .iter()
                .find(|s| s.state.text == eq.state.text)
            else {
                continue;
            };
            if let Some(bounds) = crate::ast::Ode::bounds(piece, s) {
                if let Some(dim) = hint(self, &bounds.error, scope) {
                    return dim;
                }
                if let Some(rate) = hint(self, &bounds.residual, scope) {
                    return rate.mul_dim(time);
                }
            }
            scope.push(&ode.var.text, Bind::Val(time.clone()));
            let dim = hint(self, &s.value, scope);
            scope.pop();
            if let Some(dim) = dim {
                return dim;
            }
        }
        Dim::dimensionless()
    }

    fn ode_bounds(
        &mut self,
        bounds: &crate::ast::OdeBounds,
        dim: &Dim,
        time: &Dim,
        scope: &mut Scope<'p>,
        state: &str,
    ) {
        let what = format!("the residual bound for `{state}`");
        self.expect_dim(&bounds.residual, &dim.div_dim(time), scope, &what);
        let what = format!("the error bound for `{state}`");
        self.expect_dim(&bounds.error, dim, scope, &what);
    }

    fn check_nuisances(&mut self) {
        for nuisance in self.p.nuisances.values() {
            let want = bind_value(&type_bind(&self.p.units, &nuisance.ty));
            self.noise_model(&nuisance.prior, &want, &mut Scope::default());
        }
    }

    fn check_conventions(&mut self) {
        let p = self.p;
        for convention in p.conventions.values() {
            let want = bind_value(&type_bind(&self.p.units, &convention.ty));
            let what = format!("convention `{}`", convention.name);
            self.expect_dim(&convention.value, &want, &mut Scope::default(), &what);
        }
        for bounded in p.bounded.values() {
            let mut scope = Scope::default();
            scope.push("delta", Bind::Val(Dim::Any));
            self.infer(&bounded.bound, &mut scope);
        }
    }

    fn check_observables(&mut self) {
        let p = self.p;
        let mut pairs = BTreeMap::new();
        for (key, c) in &p.correlations {
            let mut pair = c.pair.each_ref().map(|path| symbol_id(p, &path.dotted()));
            pair.sort();
            if pairs
                .insert(pair, symbol_id(p, key))
                .is_some_and(|old| old != symbol_id(p, key))
            {
                self.diags.push(error(
                    Code::DuplicateDefinition,
                    c.cov.span,
                    "duplicate covariance for the same observable pair",
                    "declare one cross covariance per pair",
                ));
            }
            if !matches!(&c.cov.kind,ExprKind::Name(path) if p.artifacts.contains_key(&path.dotted()))
            {
                let [a, b] = c.pair.each_ref().map(|v| self.observable_dim(&v.dotted()));
                self.expect_dim(
                    &c.cov,
                    &a.mul_dim(&b),
                    &mut Scope::default(),
                    "cross covariance",
                );
                if c.pair.iter().any(|v| {
                    matches!(
                        self.shapes.get(&v.dotted()),
                        Some(ObservableShape::Vector { .. })
                    )
                }) {
                    self.diags.push(error(
                        Code::ArtifactShapeMismatch,
                        c.cov.span,
                        "scalar covariance requires two scalars",
                        "supply an axis-labelled covariance matrix",
                    ));
                }
            }
        }
        for obs in p.observables.values() {
            let od = self.observable_dim(&obs.name);
            let bounded = bounded_names(p, &obs.stages);
            for stage in &obs.stages {
                self.check_observable_stage(obs, &stage.node, &od, &bounded);
            }
        }
    }

    fn check_observable_stage(
        &mut self,
        obs: &ResolvedObservable,
        stage: &Stage,
        od: &Dim,
        bounded: &BTreeSet<String>,
    ) {
        let mut scope = Scope::default();
        match stage {
            Stage::Value(expr) => {
                let what = format!("the value of `{}`", obs.name);
                self.expect_dim(expr, od, &mut scope, &what);
            }
            Stage::Transform { var, body } => {
                scope.push(&var.text, Bind::Val(od.clone()));
                let what = format!("the transform of `{}`", obs.name);
                self.expect_dim(body, od, &mut scope, &what);
            }
            Stage::Shared { nuisance, along } => {
                if let Some(systematic) = self.p.bounded.get(&nuisance.dotted()) {
                    scope.push("delta", Bind::Val(od.clone()));
                    self.infer(&systematic.bound, &mut scope);
                    scope.pop();
                    self.expect_dimensionless(along, &mut scope, "a `shared` response");
                } else if let Some(nuis) = self.p.nuisances.get(&nuisance.dotted()) {
                    let nd = bind_value(&type_bind(&self.p.units, &nuis.ty));
                    let before = self.diags.len();
                    let along_dim = self.infer(along, &mut scope);
                    let combined = match along_dim {
                        Dim::Any => nd.clone(),
                        _ => nd.mul_dim(&along_dim),
                    };
                    if self.diags.len() == before && !combined.compatible(od) {
                        self.diags.push(error(
                        Code::DimensionMismatch,
                        along.span,
                        format!(
                            "shared nuisance `{}` ({}) along response ({}) has dimension {}, expected {}",
                            nuis.name,
                            dim_text(&nd),
                            dim_text(&along_dim),
                            dim_text(&combined),
                            dim_text(od)
                        ),
                        "ensure the shared nuisance unit times its `along` sensitivity matches the observable's physical dimension",
                    ));
                    }
                } else {
                    self.expect_dimensionless(along, &mut scope, "a `shared` response");
                }
            }
            Stage::Bounded { bound, along, .. } => {
                scope.push("delta", Bind::Val(od.clone()));
                self.infer(bound, &mut scope);
                scope.pop();
                self.expect_dimensionless(along, &mut scope, "a `bounded` response");
            }
            Stage::Noise { model, .. } => {
                let mut mixes_bounded = false;
                visit_names(model, &mut |path| {
                    mixes_bounded |= bounded.contains(&path.dotted());
                });
                if !mixes_bounded {
                    self.noise_model(model, od, &mut scope);
                }
            }
            Stage::Select {
                mode: SelectMode::ModelCoordinate,
                ..
            } => {
                if let Some((cell, table, role)) = stage.model_coordinate()
                    && let Some(decl) = self.p.roles.get(&role.dotted())
                {
                    self.expect_dim(
                        cell,
                        &decl.dim(&self.p.units),
                        &mut scope,
                        "a model coordinate column",
                    );
                    self.check_model_coordinate(cell, table, role);
                }
            }
            Stage::Select { mode, predicate } => {
                if *mode != SelectMode::MaskCovariate {
                    scope.push("x", Bind::Val(od.clone()));
                }
                self.infer(predicate, &mut scope);
            }
            Stage::Conditioned {
                valid_when: Some(expr),
                ..
            } => {
                for name in crate::ast::VALIDITY_LOCALS {
                    scope.push(name, Bind::Val(od.clone()));
                }
                self.infer(expr, &mut scope);
            }
            Stage::Conditioned { .. }
            | Stage::DerivedFrom(_)
            | Stage::Assuming(_)
            | Stage::NoNoise(_)
            | Stage::Supersedes { .. } => {}
        }
    }

    fn check_param_bounds(&mut self, param: &Param, scope: &mut Scope<'p>) {
        let Some((lo, hi)) = &param.bounds else {
            return;
        };
        let want = bind_value(&type_bind(&self.p.units, &param.ty));
        let what = format!("a bound of parameter `{}`", param.name.text);
        self.expect_dim(lo, &want, scope, &what);
        self.expect_dim(hi, &want, scope, &what);
    }

    fn check_mixins(&mut self) {
        for mixin in self.p.mixins.values() {
            let ItemKind::Mixin {
                members,
                predictions,
                ..
            } = &mixin.kind
            else {
                unreachable!();
            };
            // An uninstantiated body can read unknown members from its eventual host.
            let authoring = self.holes.is_some();
            let units = &self.p.units;
            let template_scope = |expr| {
                let mut scope = Scope {
                    mixin_template: true,
                    ..Scope::default()
                };
                visit_names(expr, &mut |path| {
                    if let [name] = path.segments.as_slice() {
                        scope.push(&name.text, Bind::Val(Dim::Any));
                    }
                });
                if authoring {
                    for member in members {
                        if let Member::Param { param, .. } = &member.node {
                            scope.push(&param.name.text, type_bind(units, &param.ty));
                        }
                    }
                }
                scope
            };
            for member in members {
                match &member.node {
                    Member::Param { param, .. } => {
                        if let Some((lo, hi)) = &param.bounds {
                            let want = bind_value(&type_bind(&self.p.units, &param.ty));
                            let what = format!("a bound of parameter `{}`", param.name.text);
                            for bound in [lo, hi] {
                                self.expect_dim(bound, &want, &mut template_scope(bound), &what);
                            }
                        }
                    }
                    Member::Def { def, .. } => {
                        let mut scope = template_scope(&def.body);
                        for param in &def.params {
                            scope.push(&param.name.text, type_bind(&self.p.units, &param.ty));
                        }
                        let want = def
                            .ty
                            .as_ref()
                            .map_or(Dim::Any, |ty| bind_value(&type_bind(&self.p.units, ty)));
                        self.expect_dim(
                            &def.body,
                            &want,
                            &mut scope,
                            &format!("the body of `{}`", def.name.text),
                        );
                    }
                    _ => {}
                }
            }
            for prediction in predictions {
                let ItemKind::Predict { arms, .. } = &prediction.kind else {
                    unreachable!();
                };
                for arm in arms {
                    let want = self
                        .p
                        .roles
                        .get(&arm.label.dotted())
                        .map_or(Dim::Any, |role| role.dim(&self.p.units));
                    let mut scope = template_scope(&arm.body);
                    self.arm_scope(&arm.label.dotted(), arm, &mut scope);
                    self.expect_dim(
                        &arm.body,
                        &want,
                        &mut scope,
                        &format!("the arm for role `{}`", arm.label.dotted()),
                    );
                }
            }
        }
    }

    fn check_bridges(&mut self) {
        let p = self.p;
        for theory in p.theories.values() {
            for constraint in &theory.constraints {
                let predicate = &constraint.predicate;
                if !is_predicate(predicate) {
                    self.diags.push(error(
                        Code::DimensionMismatch,
                        predicate.span,
                        "a theory's `where` clause requires a boolean predicate",
                        "write a comparison such as `w0 + wa < 0`",
                    ));
                    continue;
                }
                self.known_dimensions = true;
                self.infer(predicate, &mut Scope::in_theory(Some(theory)));
                self.known_dimensions = false;
            }
            for param in &theory.params {
                if theory.origins.get(&param.name.text) == Some(&theory.name)
                    && param.bounds.is_some()
                    && matches!(bind_value(&type_bind(&self.p.units, &param.ty)), Dim::Any)
                {
                    self.dim_error(
                        param.name.span,
                        format!(
                            "free parameter `{}` needs a scalar type with defined units",
                            param.name.text
                        ),
                    );
                }
                self.check_param_bounds(param, &mut Scope::default());
            }
            for original in theory
                .overridden_mixin_members
                .values()
                .filter_map(|member| member.parameter.as_ref())
            {
                self.check_param_bounds(&original.param, &mut Scope::default());
            }
        }
        self.check_overrides();
        for bridge in p.bridges.values() {
            let declared = p.theories.get(&bridge.theory);
            let owner = format!("prediction `{}`", bridge.name);
            self.check_arms(&bridge.arms, Scope::in_theory(declared), &owner, None);
            // An inherited bridge reads the members of the theory it is evaluated for, so its arms are
            // typed again in every theory that inherits them.
            let Some(declared) = declared else {
                continue;
            };
            for theory in p.theories.values() {
                let chain = p.theory_chain(theory);
                let Some(depth) = chain.iter().position(|t| {
                    if bridge.mixin.is_some() {
                        t.name == declared.name
                    } else {
                        symbol_id(p, &t.name) == symbol_id(p, &declared.name)
                    }
                }) else {
                    continue;
                };
                if depth == 0 {
                    continue;
                }
                let owner = format!(
                    "prediction `{}`, inherited by theory `{}`,",
                    bridge.name, theory.name
                );
                self.check_arms(
                    &bridge.arms,
                    Scope::in_theory(Some(theory)),
                    &owner,
                    Some(&chain[..depth]),
                );
            }
        }
        for reduction in p.reductions.values() {
            let owner = format!("rule `{}`", reduction.name);
            self.check_arms(&reduction.arms, Scope::default(), &owner, None);
            for predicate in &reduction.valid_when {
                let supported = predicate.rule_input_bound().is_some_and(|bound| {
                    if bound.modulus.is_some()
                        && (p.defs.contains_key("mod")
                            || p.theories.contains_key("mod")
                            || !certifies_scalar_input(p, self.typed_tables, None, predicate))
                    {
                        return false;
                    }
                    reduction
                        .inputs
                        .iter()
                        .any(|input| input.dotted() == bound.role)
                });
                if !supported {
                    self.diags.push(error(
                        Code::RoleMismatch,
                        predicate.span,
                        format!("validity of {owner} must compare one input role or its scalar remainder with a numeric literal"),
                        "write a separate `valid when input > 0 unit` or `valid when mod(input, 1) == 0` clause for each bound",
                    ));
                }
                self.infer(predicate, &mut Scope::default());
            }
        }
    }

    /// A member that replaces an inherited one keeps its signature and dimension, so everything that
    /// read the inherited member still means the same kind of quantity.
    fn check_overrides(&mut self) {
        let p = self.p;
        for theory in p.theories.values() {
            let Some(parent) = theory
                .extends
                .as_ref()
                .and_then(|(parent, _)| p.theories.get(parent))
            else {
                continue;
            };
            for (name, origin) in &theory.origins {
                if *origin != theory.name {
                    continue;
                }
                let Some((was_params, was)) = self.member_signature(parent, name) else {
                    continue;
                };
                let Some((params, now)) = self.member_signature(theory, name) else {
                    continue;
                };
                let (was_arity, arity) = (was_params.len(), params.len());
                let changed_param = params
                    .iter()
                    .zip(&was_params)
                    .position(|(a, b)| !a.compatible(b));
                let span = theory
                    .params
                    .iter()
                    .find(|param| param.name.text == *name)
                    .map(|param| param.name.span)
                    .or_else(|| theory.defs.get(name).map(|def| def.name.span))
                    .unwrap_or(theory.name_span);
                if arity != was_arity {
                    self.dim_error(
                        span,
                        format!(
                            "`{name}` takes {arity} argument(s) but replaces a member of `{}` that takes {was_arity}",
                            parent.name
                        ),
                    );
                } else if let Some(index) = changed_param {
                    self.dim_error(
                        span,
                        format!(
                            "parameter {} of `{name}` has type {} but replaces a member of `{}` whose parameter has type {}",
                            index + 1,
                            params[index].text(),
                            parent.name,
                            was_params[index].text()
                        ),
                    );
                } else if !now.compatible(&was) {
                    self.dim_error(
                        span,
                        format!(
                            "`{name}` has type {} but replaces a member of `{}` with type {}",
                            now.text(),
                            parent.name,
                            was.text()
                        ),
                    );
                }
            }
        }
    }

    /// The argument and result types of a theory member.
    fn member_signature(
        &mut self,
        theory: &'p ResolvedTheory,
        name: &str,
    ) -> Option<(Vec<SignatureType>, SignatureType)> {
        if let Some(param) = theory.params.iter().find(|param| param.name.text == name) {
            return Some((
                Vec::new(),
                SignatureType::from_type(&self.p.units, &param.ty),
            ));
        }
        let def = theory.defs.get(name)?;
        let params = def
            .params
            .iter()
            .map(|p| SignatureType::from_type(&self.p.units, &p.ty))
            .collect();
        let result = match &def.ty {
            Some(ty) => Ok(SignatureType::from_type(&self.p.units, ty)),
            None => self.expr_result_type(
                &def.body,
                Scope::in_definition(&self.p.units, Some(theory), def),
                0,
            ),
        };
        match result {
            Ok(result) => Some((params, result)),
            Err(why) => {
                self.dim_error(
                    def.body.span,
                    format!("cannot establish the result type of `{name}`: {why}"),
                );
                None
            }
        }
    }

    fn expr_result_type(
        &mut self,
        expr: &Expr,
        mut scope: Scope<'p>,
        depth: usize,
    ) -> Result<SignatureType, &'static str> {
        if depth >= 64 {
            return Err("expression nesting exceeds the type-checking limit");
        }
        let mut aliases = BTreeSet::new();
        let mut expr = expr;
        let result = loop {
            let reference = match &expr.kind {
                ExprKind::Name(path) => self.referenced_type(path, false, &scope)?,
                ExprKind::Call { callee, .. } => self.referenced_type(callee, true, &scope)?,
                ExprKind::Let { var, value, body } => {
                    let value = self.expr_result_type(value, scope.clone(), depth + 1)?;
                    scope.push(&var.text, value.into_bind());
                    expr = body;
                    continue;
                }
                ExprKind::If { yes, no, .. } => {
                    let a = self.expr_result_type(yes, scope.clone(), depth + 1)?;
                    let b = self.expr_result_type(no, scope, depth + 1)?;
                    if !a.compatible(&b) {
                        return Err("the branches have different result types");
                    }
                    break a;
                }
                _ => None,
            };
            match reference {
                Some(ReferencedType::Value(ty)) => break ty,
                Some(ReferencedType::Def(owner, def)) => {
                    if let Some(ty) = &def.ty {
                        break SignatureType::from_type(&self.p.units, ty);
                    }
                    let key = (owner.map(|t| t.name.as_str()), def.name.span);
                    if let Some(ty) = self.result_types.get(&key) {
                        break ty.clone();
                    }
                    if !aliases.insert(key) {
                        return Err("the definition depends on itself");
                    }
                    expr = &def.body;
                    scope = Scope::in_definition(&self.p.units, owner, def);
                }
                None => {
                    let dim = self.infer_result_dim(expr, &mut scope);
                    break SignatureType::Scalar(dim);
                }
            }
        };
        if matches!(result, SignatureType::Scalar(Dim::Any)) {
            return Err("the expression has no known scalar dimension or named value type");
        }
        for key in aliases {
            self.result_types.insert(key, result.clone());
        }
        Ok(result)
    }

    fn referenced_type(
        &self,
        path: &Path,
        call: bool,
        scope: &Scope<'p>,
    ) -> Result<Option<ReferencedType<'p>>, &'static str> {
        let (owner, name) = match path.segments.as_slice() {
            [name] => (scope.theory, name.text.as_str()),
            [owner, name] => (self.p.theories.get(&owner.text), name.text.as_str()),
            _ => (None, ""),
        };
        let local = (path.segments.len() == 1)
            .then(|| scope.local(name))
            .flatten();
        let binding = local
            .cloned()
            .or_else(|| owner.and_then(|t| self.theory_param(t, name)));
        if let Some(bind) = binding {
            let ty = match bind {
                Bind::Named(ty) => ty,
                Bind::BareZero => SignatureType::Scalar(Dim::dimensionless()),
                Bind::Val(dim) | Bind::Coordinate(_, dim) => SignatureType::Scalar(dim),
                Bind::Row(_) => return Err("a table row is not a standalone value"),
            };
            if !call
                || (local.is_none()
                    && owner.is_some_and(|t| self.p.parameter_replaces_def(t, name)))
            {
                return Ok(Some(ReferencedType::Value(ty)));
            }
            if let Some(result) = ty.function_result() {
                return Ok(Some(ReferencedType::Value(result)));
            }
        }
        if let Some(t) = owner
            && let Some(def) = t.defs.get(name)
        {
            if !call && !def.params.is_empty() {
                return Err("the definition requires arguments");
            }
            return Ok(Some(ReferencedType::Def(Some(t), def)));
        }
        let name = path.dotted();
        if let Some(global) = self.p.defs.get(&name) {
            if !call && !global.def.params.is_empty() {
                return Err("the definition requires arguments");
            }
            return Ok(Some(ReferencedType::Def(None, &global.def)));
        }
        if !call {
            if let Some(convention) = self.p.conventions.get(&name) {
                return Ok(Some(ReferencedType::Value(SignatureType::from_type(
                    &self.p.units,
                    &convention.ty,
                ))));
            }
            if let Some(artifact) = self.p.artifacts.get(&name) {
                return Ok(Some(ReferencedType::Value(SignatureType::from_type(
                    &self.p.units,
                    &artifact.ty,
                ))));
            }
            if self.p.tables.contains_key(&name) {
                return Ok(Some(ReferencedType::Value(SignatureType::Named(
                    "Table".into(),
                    Vec::new(),
                ))));
            }
            if let Some(observable) = self.p.observables.get(&name)
                && matches!(self.shapes.get(&name), Some(ObservableShape::Vector { .. }))
            {
                return Ok(Some(ReferencedType::Value(SignatureType::from_type(
                    &self.p.units,
                    &observable.ty,
                ))));
            }
        }
        Ok(None)
    }

    /// Types every arm against its role; `nearer` lists the theories between the one in scope and the
    /// bridge's own, whose bridges replace the inherited arm for the roles they target.
    fn check_arms(
        &mut self,
        arms: &'p [Arm],
        mut scope: Scope<'p>,
        owner: &str,
        nearer: Option<&[&'p ResolvedTheory]>,
    ) {
        let p = self.p;
        for arm in arms {
            let role = arm.label.dotted();
            let replaced = nearer.is_some_and(|levels| {
                levels.iter().any(|level| {
                    p.bridges.values().any(|b| {
                        symbol_id(p, &b.theory) == symbol_id(p, &level.name)
                            && b.arm(&role).is_some()
                    })
                })
            });
            if replaced {
                continue;
            }
            let target = p
                .roles
                .get(&role)
                .map_or(Dim::Any, |r| r.dim(&self.p.units));
            let depth = scope.locals.len();
            self.arm_scope(&role, arm, &mut scope);
            let what = format!("the arm of {owner} for role `{role}`");
            self.expect_dim(&arm.body, &target, &mut scope, &what);
            scope.locals.truncate(depth);
            for shift in &arm.shared {
                let mut shift_scope = Scope::default();
                if let Some(systematic) = p.bounded.get(&shift.systematic.dotted()) {
                    shift_scope.push("delta", Bind::Val(target.clone()));
                    self.infer(&systematic.bound, &mut shift_scope);
                    shift_scope.pop();
                }
                self.expect_dimensionless(&shift.along, &mut shift_scope, "a `shared` response");
            }
        }
    }

    fn check_conditions(&mut self) {
        for condition in self.p.conditions.values() {
            let mut scope = Scope::default();
            for param in &condition.params {
                scope.push(&param.name.text, type_bind(&self.p.units, &param.ty));
            }
            self.prop(&condition.body, &mut scope);
        }
    }

    fn judges(
        &mut self,
        judges: &[crate::span::Spanned<Judge>],
        theory: Option<&'p ResolvedTheory>,
        compare: Option<&ResolvedCompare>,
    ) {
        let consistency_graph = compare.is_some_and(|c| c.method.name.text == "consistency_graph");
        for judge in judges {
            let mut scope = Scope::default();
            match &judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    if self.holes.is_none()
                        && compare.is_some()
                        && (matches!(judge.node, Judge::At(_)) || consistency_graph)
                    {
                        // The comparison plan resolves physical coordinates after fit elaboration.
                        continue;
                    }
                    for binding in bindings {
                        let want = theory.and_then(|t| self.theory_param(t, &binding.name.text));
                        for expr in binding.value.exprs() {
                            match &want {
                                Some(Bind::Val(want))
                                    if matches!(judge.node, Judge::At(_)) || consistency_graph =>
                                {
                                    let what =
                                        format!("the value bound to `{}`", binding.name.text);
                                    self.expect_dim(expr, want, &mut scope, &what);
                                }
                                _ => {
                                    self.infer(expr, &mut scope);
                                }
                            }
                        }
                    }
                }
                Judge::Accept(expr) if compare.is_some() => {
                    self.accept(expr, &mut scope, consistency_graph);
                }
                Judge::Accept(expr) => {
                    self.infer(expr, &mut scope);
                }
                Judge::Assuming(_) | Judge::Expect { .. } => {}
            }
        }
    }

    fn accept(&mut self, expr: &Expr, scope: &mut Scope<'p>, consistency_graph: bool) {
        for statistic in ["chi2", "pull", "p_value", "excess"] {
            scope.push(statistic, Bind::Val(Dim::dimensionless()));
        }
        if consistency_graph
            && let ExprKind::Chain { first, links } = &expr.kind
            && matches!(&first.kind, ExprKind::Name(p) if p.dotted().ends_with(".chi2"))
        {
            for (_, rhs) in links {
                self.expect_dimensionless(rhs, scope, "the block chi2 budget");
            }
        } else {
            self.infer(expr, scope);
        }
    }

    fn check_claims(&mut self) {
        // A definition checked in a permissive context can hide an unknown intermediate dimension.
        let mut memo = DefDimensions::new();
        let mut ode = Typer::new(
            self.p,
            self.typed_tables,
            self.artifacts,
            self.shapes,
            &mut memo,
        );
        ode.ode_checks = Some(OdeChecks::default());
        let mut open_enclosures = Vec::new();
        for premise in self.p.assumptions.values() {
            let Some(d) = &premise.discharge else {
                continue;
            };
            if !premise.kind.dischargeable() {
                self.diags.push(error(
                    Code::MethodGoalMismatch,
                    premise.name_span,
                    format!(
                        "`{}` has kind `{}`, but only `mathematical` and `numerical` premises may declare `states`",
                        premise.name, premise.kind.label()
                    ),
                    match premise.kind {
                        AssumptionKind::RegimeApproximation => {
                            crate::resolve::undischargeable_help(premise.kind)
                        }
                        AssumptionKind::PhysicalOntology => {
                            "remove `states` and test this premise against data"
                        }
                        _ => "remove `states` and describe this premise with a string literal",
                    },
                ));
                continue;
            }
            // An open premise also authorizes reads. Check it before any caller can use it.
            if stated_ode(&d.states).is_some() {
                ode.prop(&d.states, &mut Scope::default());
            } else if d.claim.is_none() {
                let mut reads = false;
                proposition_names(&d.states, &mut Vec::new(), None, &mut |path, usage| {
                    reads |= matches!(usage, crate::ast::NameUse::Call)
                        && self.p.certified_state(path).is_some();
                });
                if reads {
                    open_enclosures.push(&d.states);
                }
            }
            let Some(by) = &d.claim else {
                continue;
            };
            let claim = self.p.claims.get(&by.dotted());
            if claim.is_some_and(|c| c.method.arg.as_ref().is_some_and(MethodArg::is_refutation)) {
                self.diags.push(error(
                    Code::MethodGoalMismatch,
                    by.span,
                    "a Lean refutation claim cannot discharge a premise",
                    "supply a claim proving the stated proposition",
                ));
                continue;
            }
            let valid = claim.is_some_and(|c| {
                matches!(&c.goal, Goal::Prop(prop) if same_proposition(prop, &d.states))
                    && c.judges
                        .iter()
                        .all(|j| matches!(j.node, Judge::Expect { .. } | Judge::Assuming(_)))
            });
            if !valid {
                self.diags.push(error(
                    Code::MethodGoalMismatch,
                    by.span,
                    "discharge requires a claim of the same proposition the premise states",
                    "supply a matching claim without witness or acceptance restrictions",
                ));
            }
        }
        for prop in open_enclosures {
            ode.certified_reads = Some(0);
            ode.prop(prop, &mut Scope::default());
        }
        for claim in self.p.claims.values() {
            let certified = claim.method.name.text == "ode_enclosure";
            let mut scope = Scope::default();
            ode.certified_reads = certified.then_some(0);
            match &claim.goal {
                Goal::Relation {
                    subject, condition, ..
                } => {
                    self.infer(subject, &mut scope);
                    self.infer(condition, &mut scope);
                }
                Goal::Prop(prop) if certified => ode.prop(prop, &mut scope),
                Goal::Prop(prop) if claim.method.name.text == "ode_residual" => {
                    // A shorthand discharge uses the premise's already checked proposition.
                    let checked = stated_ode(prop).is_some_and(|(_, o)| {
                        ode.ode_checks
                            .as_ref()
                            .is_some_and(|checks| checks.signatures.contains_key(&o.var.span))
                    });
                    if !checked {
                        ode.prop(prop, &mut scope);
                    }
                }
                Goal::Prop(prop) => self.prop(prop, &mut scope),
            }
            if ode.certified_reads.take() == Some(0) {
                self.diags.push(error(
                    Code::MethodGoalMismatch,
                    claim.method.name.span,
                    format!(
                        "claim `{}` reads no certified ODE state, so `ode_enclosure` has nothing to certify",
                        claim.name
                    ),
                    "read a state as `<premise>.<state>(t, ...)`, or check the claim `by interval_enclosure`",
                ));
            }
            let theory = self.p.claim_theory(&claim.goal);
            self.judges(&claim.judges, theory, None);
        }
        self.diags.append(&mut ode.diags);
        self.subscript_lengths.extend(ode.subscript_lengths);
    }

    fn check_typed_masks(&mut self, obs: &ResolvedObservable, compare: &ResolvedCompare) {
        for stage in &obs.stages {
            let Stage::Select {
                mode: SelectMode::MaskCovariate,
                predicate,
            } = &stage.node
            else {
                continue;
            };
            let mut typed = false;
            let mut names = BTreeSet::new();
            crate::ast::free_names(predicate, &mut Vec::new(), &mut |path, column| {
                let name = path.dotted();
                typed |= column.is_some() && self.typed_tables.contains_key(&name);
                if column.is_none() {
                    names.insert(name);
                }
            });
            if !typed {
                continue;
            }
            let mut memo = DefDimensions::new();
            let mut checker = Typer::new(
                self.p,
                self.typed_tables,
                self.artifacts,
                self.shapes,
                &mut memo,
            );
            checker.require_scalar = true;
            let mut scope = Scope::default();
            for judge in &compare.judges {
                if let Judge::At(bindings) = &judge.node {
                    for b in bindings {
                        let n = &b.name.text;
                        if !names.contains(n)
                            || self.p.symbol_origins.contains_key(n)
                            || constant_dim(n).is_some()
                        {
                            continue;
                        }
                        let dim = match &b.value {
                            crate::ast::BindingValue::Exact(e) => {
                                checker.infer(e, &mut Scope::default())
                            }
                            crate::ast::BindingValue::Interval { lo, hi } => checker.range_dim(
                                lo,
                                hi,
                                &mut Scope::default(),
                                checker.require_scalar,
                            ),
                        };
                        scope.push(n, Bind::Val(dim));
                    }
                }
            }
            checker.infer(predicate, &mut scope);
            self.diags.append(&mut checker.diags);
        }
    }

    fn check_compares(&mut self) {
        for compare in self.p.compares.values() {
            self.check_compare(compare);
        }
    }

    fn comparison_theory(&self, compare: &ResolvedCompare) -> Option<&'p ResolvedTheory> {
        let p = self.p;
        let name = compare.model_name();
        p.bridges
            .get(&name)
            .and_then(|bridge| p.theories.get(&bridge.theory))
            .or_else(|| p.theories.get(&name))
    }

    fn check_compare(&mut self, compare: &ResolvedCompare) {
        let p = self.p;
        let theory = self.comparison_theory(compare);
        self.infer(&compare.model, &mut Scope::default());
        if !self.typed_tables.is_empty() {
            for path in &compare.observed {
                if let Some(obs) = p.observables.get(&path.dotted()) {
                    self.check_typed_masks(obs, compare);
                }
            }
        }
        self.judges(&compare.judges, theory, Some(compare));
    }
}

// ---------------------------------------------------------------------------
// Observable roles
// ---------------------------------------------------------------------------

fn shapes_match(
    a: &ObservableShape,
    b: &ObservableShape,
    axes_roles: &BTreeMap<String, Vec<Option<String>>>,
) -> bool {
    match (a, b) {
        (ObservableShape::Scalar { role: r1, .. }, ObservableShape::Scalar { role: r2, .. }) => {
            r1 == r2
        }
        (ObservableShape::Vector { axes: a1, .. }, ObservableShape::Vector { axes: a2, .. }) => {
            a1 == a2
                || matches!(
                    (axes_roles.get(a1), axes_roles.get(a2)),
                    (Some(x), Some(y)) if x == y && x.iter().all(Option::is_some)
                )
        }
        _ => false,
    }
}

fn shape_text(shape: &ObservableShape) -> String {
    match shape {
        ObservableShape::Scalar { role, .. } => format!("a scalar `{role}`"),
        ObservableShape::Vector { axes, .. } => format!("a vector on axes `{axes}`"),
    }
}

fn check_roles(
    resolved: &ResolvedProgram,
    axes_roles: &BTreeMap<String, Vec<Option<String>>>,
    shapes: &BTreeMap<String, ObservableShape>,
    diags: &mut Vec<Diagnostic>,
) {
    let mismatch = |span: Span, observed: &ObservableShape, model: &ObservableShape| {
        error(
            Code::RoleMismatch,
            span,
            format!(
                "expected {} to match the observation, but the model is {}",
                shape_text(observed),
                shape_text(model)
            ),
            "compare quantities with the same observable role, or map the model through a prediction",
        )
    };
    let dim_mismatch = |span: Span, observed: &ObservableShape, model: &ObservableShape| {
        error(
            Code::DimensionMismatch,
            span,
            format!(
                "the model has dimension {} but the observation has dimension {}",
                dim_text(model.dim()),
                dim_text(observed.dim())
            ),
            "compare observables with compatible physical dimensions",
        )
    };
    let check_pair = |span: Span,
                      observed: &ObservableShape,
                      model: &ObservableShape,
                      diags: &mut Vec<Diagnostic>| {
        if !shapes_match(observed, model, axes_roles) {
            diags.push(mismatch(span, observed, model));
        } else if !observed.dim().compatible(model.dim()) {
            diags.push(dim_mismatch(span, observed, model));
        }
    };
    for compare in resolved.compares.values() {
        if compare.method.name.text == "consistency_graph" {
            continue;
        }
        let Some(first) = compare.observed.first() else {
            continue;
        };
        let Some(observed) = shapes.get(&first.dotted()) else {
            continue;
        };
        let model_is_theory = matches!(
            &compare.model.kind,
            ExprKind::Name(path) if resolved.theories.contains_key(&path.dotted())
        );
        if !model_is_theory {
            for other in &compare.observed[1..] {
                if let Some(shape) = shapes.get(&other.dotted()) {
                    if !shapes_match(observed, shape, axes_roles) {
                        diags.push(error(
                            Code::RoleMismatch,
                            other.span,
                            format!(
                                "observation `{}` is {} but `{}` is {}",
                                other.dotted(),
                                shape_text(shape),
                                first.dotted(),
                                shape_text(observed)
                            ),
                            "compare observables with the same role, or compare against a theory whose predictions target each role",
                        ));
                    } else if !observed.dim().compatible(shape.dim()) {
                        diags.push(error(
                            Code::DimensionMismatch,
                            other.span,
                            format!(
                                "observation `{}` has dimension {} but `{}` has dimension {}",
                                other.dotted(),
                                dim_text(shape.dim()),
                                first.dotted(),
                                dim_text(observed.dim())
                            ),
                            "compare observables with compatible physical dimensions",
                        ));
                    }
                }
            }
        }
        match &compare.model.kind {
            ExprKind::Name(path) => {
                let name = path.dotted();
                if let Some(shape) = shapes.get(&name) {
                    check_pair(compare.model.span, observed, shape, diags);
                }
            }
            ExprKind::Call { callee, args } if callee.builtin_ref() == Some("joint") => {
                for arg in args {
                    if let ExprKind::Name(path) = &arg.value.kind
                        && let Some(shape) = shapes.get(&path.dotted())
                    {
                        check_pair(arg.value.span, observed, shape, diags);
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Methods
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GoalShape {
    Relation,
    Invariant,
    Forall,
    Exists,
    Limit,
    Ode,
    Holds,
}

impl GoalShape {
    fn describe(self) -> &'static str {
        match self {
            GoalShape::Relation => "supports/conflicts",
            GoalShape::Invariant => "invariance",
            GoalShape::Forall => "universally quantified",
            GoalShape::Exists => "existential",
            GoalShape::Limit => "limit",
            GoalShape::Ode => "ode",
            GoalShape::Holds => "closed-form",
        }
    }
}

const CLAIM_METHODS: &[(&str, &[GoalShape])] = &[
    ("exact_scaling", &[GoalShape::Invariant]),
    ("asymptotic_ratio", &[GoalShape::Limit]),
    ("ode_residual", &[GoalShape::Ode]),
    ("exact_rational", &[GoalShape::Holds, GoalShape::Forall]),
    ("exact_enumeration", &[GoalShape::Forall]),
    (
        "exact_symbolic",
        &[GoalShape::Holds, GoalShape::Forall, GoalShape::Relation],
    ),
    (
        "exact_witness",
        &[GoalShape::Relation, GoalShape::Exists, GoalShape::Holds],
    ),
    ("sos_certificate", &[GoalShape::Forall, GoalShape::Holds]),
    (
        "finite_monotone_bound",
        &[GoalShape::Relation, GoalShape::Forall, GoalShape::Holds],
    ),
    (
        "interval_enclosure",
        &[GoalShape::Holds, GoalShape::Forall, GoalShape::Relation],
    ),
    ("ode_enclosure", &[GoalShape::Holds, GoalShape::Forall]),
    ("exact_quadrature", &[GoalShape::Holds]),
    (
        "certified_quadrature",
        &[GoalShape::Holds, GoalShape::Forall],
    ),
    (
        "lean",
        &[GoalShape::Holds, GoalShape::Forall, GoalShape::Exists],
    ),
];

const COMPARE_METHODS: &[&str] = &[
    "gaussian_ldlt",
    "consistency_graph",
    "gaussian_bound",
    "postselected_bound",
    "bounded_gaussian",
    "published_null_test",
    "exclusion_contour",
];

const FIT_METHODS: &[&str] = &["validated_gls"];

/// Every accepted method, grouped into claim and statistical checkers.
#[doc(hidden)]
pub fn accepted_methods() -> (Vec<&'static str>, Vec<&'static str>) {
    (
        CLAIM_METHODS.iter().map(|(name, _)| *name).collect(),
        COMPARE_METHODS.iter().chain(FIT_METHODS).copied().collect(),
    )
}

fn prop_shape(prop: &Prop) -> GoalShape {
    match prop {
        Prop::Forall { body, .. } => match prop_shape(body) {
            shape @ (GoalShape::Invariant | GoalShape::Ode) => shape,
            _ => GoalShape::Forall,
        },
        Prop::Exists { .. } => GoalShape::Exists,
        Prop::Limit { .. } => GoalShape::Limit,
        Prop::Invariant { .. } => GoalShape::Invariant,
        Prop::Ode(_) => GoalShape::Ode,
        Prop::Holds(_) => GoalShape::Holds,
    }
}

fn goal_shape(goal: &Goal) -> GoalShape {
    match goal {
        Goal::Relation { .. } => GoalShape::Relation,
        Goal::Prop(prop) => prop_shape(prop),
    }
}

pub(crate) fn claim_method_help(goal: &Goal) -> String {
    let shape = goal_shape(goal);
    let methods = CLAIM_METHODS
        .iter()
        .filter_map(|(name, shapes)| {
            if !shapes.contains(&shape) {
                return None;
            }
            if *name == "lean" {
                return matches!(goal, Goal::Prop(prop) if lean_proposition(prop))
                    .then_some("`by lean \"proof.lean\"`".into());
            }
            Some(format!("`by {name}`"))
        })
        .collect::<Vec<_>>();
    format!(
        "for a {} claim, try {}",
        shape.describe(),
        methods.join(", ")
    )
}

fn lean_proposition(prop: &Prop) -> bool {
    match prop {
        Prop::Forall { body, .. } | Prop::Exists { body, .. } => lean_proposition(body),
        Prop::Holds(expr) => is_predicate(expr),
        Prop::Limit { .. } | Prop::Invariant { .. } | Prop::Ode(_) => false,
    }
}

fn lean_method_argument(arg: Option<&MethodArg>) -> bool {
    let path = match arg {
        Some(MethodArg::Str(path) | MethodArg::LeanRefute(path))
            if path.value.ends_with(".lean") =>
        {
            path
        }
        Some(MethodArg::Lake { project, .. }) => project,
        _ => return false,
    };
    !path.value.contains(['\\', ':', '\0'])
        && !path
            .value
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
}

fn check_methods(resolved: &ResolvedProgram, diags: &mut Vec<Diagnostic>) {
    for f in resolved.fits.values() {
        let f = &f.decl;
        if !FIT_METHODS.contains(&f.method.name.text.as_str())
            || f.method.arg.is_some()
            || (f.linear
                && f.clauses
                    .iter()
                    .any(|c| matches!(c.node, crate::ast::FitClause::Free(..))))
        {
            diags.push(error(
                Code::MethodGoalMismatch,
                f.method.span,
                "incompatible fit method or free coordinate",
                "write `by validated_gls`. For a linear fit, list free coordinates as design columns",
            ));
        }
    }
    for claim in resolved.claims.values() {
        let shape = goal_shape(&claim.goal);
        let method = &claim.method;
        let name = method.name.text.as_str();
        let mut help = claim_method_help(&claim.goal);
        let message = if COMPARE_METHODS.contains(&name) {
            Some(format!(
                "`{name}` is a comparison method and cannot discharge claim `{}`",
                claim.name
            ))
        } else {
            match CLAIM_METHODS.iter().find(|(m, _)| *m == name) {
                None => Some(format!("unknown verification method `{name}`")),
                Some((_, shapes)) if !shapes.contains(&shape) => Some(format!(
                    "`{name}` does not accept a {} goal",
                    shape.describe()
                )),
                Some(_) if name != "lean" && method.arg.is_some() => {
                    help = format!("write `by {name}`");
                    Some(format!("`{name}` takes no method argument"))
                }
                Some(_) if name == "lean" => {
                    if !matches!(&claim.goal, Goal::Prop(prop) if lean_proposition(prop)) {
                        Some(
                            "Lean requires a comparison or boolean proposition over scalar values"
                                .into(),
                        )
                    } else if !lean_method_argument(method.arg.as_ref()) {
                        help = "write `by lean \"proof.lean\"` with the path to your proof".into();
                        Some(
                            "expected a relative .lean proof source or a local Lake theorem".into(),
                        )
                    } else {
                        None
                    }
                }
                Some(_) => None,
            }
        };
        if let Some(message) = message {
            diags.push(error(
                Code::MethodGoalMismatch,
                method.name.span,
                message,
                help,
            ));
        }
    }
    for compare in resolved.compares.values() {
        let name = compare.method.name.text.as_str();
        if !COMPARE_METHODS.contains(&name) {
            diags.push(error(
                Code::MethodGoalMismatch,
                compare.method.name.span,
                format!("`{name}` is not a comparison method"),
                format!(
                    "for a comparison, try {}",
                    COMPARE_METHODS
                        .iter()
                        .map(|name| format!("`by {name}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        } else if compare.method.arg.is_some() {
            diags.push(error(
                Code::MethodGoalMismatch,
                compare.method.name.span,
                format!("`{name}` takes no method argument"),
                format!("write `by {name}`"),
            ));
        }
    }
}

// ---------------------------------------------------------------------------
// Expectations
// ---------------------------------------------------------------------------

fn extract_expectations(
    resolved: &ResolvedProgram,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<String, ExpectationSpec> {
    let claims = resolved
        .claims
        .values()
        .map(|c| (&c.name, c.judges.as_slice()));
    let compares = resolved
        .compares
        .values()
        .map(|c| (&c.name, c.judges.as_slice()));
    let mut out = BTreeMap::new();
    for (name, judges) in claims.chain(compares).chain(
        resolved
            .fits
            .iter()
            .map(|(k, f)| (k, f.decl.judges.as_slice())),
    ) {
        let mut seen = false;
        for judge in judges {
            let Judge::Expect { class, detail, by } = &judge.node else {
                continue;
            };
            if seen {
                diags.push(error(
                    Code::DuplicateClause,
                    judge.span,
                    format!("duplicate `expect` on `{name}`"),
                    "keep one expected verdict per check",
                ));
            }
            seen = true;
            let disposition = match ExpectedDisposition::parse(
                &class.text,
                detail.as_ref().map(|d| d.text.as_str()),
            ) {
                Ok(value) => value,
                Err(message) => {
                    diags.push(error(
                        Code::UnknownWord,
                        judge.span,
                        message,
                        "see `plumb doc verdicts` for valid expectations",
                    ));
                    continue;
                }
            };
            if !by.is_empty()
                && !matches!(
                    (&disposition, by.len()),
                    (ExpectedDisposition::Blocked(_), 1)
                        | (ExpectedDisposition::SystematicsLimited, _)
                )
            {
                diags.push(error(Code::UnexpectedToken, judge.span, "invalid `from` clause on expectation",
                    "use one source for a blocked verdict or one or more sources for a systematics_limited verdict"));
            }
            out.entry(name.clone()).or_insert_with(|| ExpectationSpec {
                disposition,
                by: by.iter().map(Path::dotted).collect(),
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Canonical IR
// ---------------------------------------------------------------------------

fn c_unit(unit: &UnitExpr) -> String {
    let factors: Vec<(String, i8)> = unit
        .factors
        .iter()
        .map(|(ident, exp)| (ident.text.clone(), *exp))
        .collect();
    sexpr(
        "unit",
        normalize_unit_factors(&factors)
            .into_iter()
            .map(|(sym, exp)| format!("{sym}^{exp}")),
    )
}

fn c_type(ty: &Type) -> String {
    match ty {
        Type::Named { name, args, .. } => sexpr(
            "type",
            std::iter::once(name.text.clone()).chain(args.iter().map(|arg| {
                match arg {
                    TypeArg::Name(path) => path.dotted(),
                    TypeArg::Unit(unit) => c_unit(unit),
                    TypeArg::Scaled(scaled) => sexpr(
                        "scaled",
                        [
                            format!("{}e{}", scaled.scale.digits, scaled.scale.exp10),
                            scaled
                                .unit
                                .as_ref()
                                .map_or_else(|| "Dimensionless".to_owned(), c_unit),
                        ],
                    ),
                }
            })),
        ),
        Type::Unit(unit) => c_unit(unit),
    }
}

fn c_paths(tag: &str, paths: &[Path]) -> String {
    sexpr(tag, paths.iter().map(Path::dotted))
}

fn c_params(params: &[Param]) -> String {
    sexpr(
        "params",
        params
            .iter()
            .map(|p| sexpr("param", [p.name.text.clone(), c_type(&p.ty)])),
    )
}

#[doc(hidden)]
pub fn canonical_def(def: &Def) -> String {
    sexpr(
        "def",
        [def.name.text.clone(), c_params(&def.params)]
            .into_iter()
            .chain(def.ty.as_ref().map(|ty| sexpr("returns", [c_type(ty)])))
            .chain(
                def.guard
                    .as_ref()
                    .map(|guard| sexpr("when", [dump_expr(guard)])),
            )
            .chain([dump_expr(&def.body)])
            .chain(
                def.fixed
                    .iter()
                    .map(|f| sexpr("fixed", [f.source.dotted(), f.premise.dotted()])),
            ),
    )
}

#[doc(hidden)]
pub fn canonical_stage(stage: &Stage) -> String {
    match stage {
        Stage::Value(expr) => sexpr("value", [dump_expr(expr)]),
        Stage::Transform { var, body } => sexpr("transform", [var.text.clone(), dump_expr(body)]),
        Stage::Shared { nuisance, along } => sexpr("shared", [nuisance.dotted(), dump_expr(along)]),
        Stage::Bounded { name, bound, along } => sexpr(
            "bounded",
            [name.text.clone(), dump_expr(bound), dump_expr(along)],
        ),
        Stage::NoNoise(paths) => c_paths("noise-none-assuming", paths),
        Stage::Noise { model, assuming } => {
            sexpr("noise", [dump_expr(model), c_paths("assuming", assuming)])
        }
        Stage::Select { mode, predicate } => {
            let mode = match mode {
                SelectMode::MaskCovariate => "mask-covariate",
                SelectMode::ModelCoordinate => "model-coordinate",
                SelectMode::Censor => "censor",
                SelectMode::TruncateObserved => "truncate-observed",
                SelectMode::TruncateLatent => "truncate-latent",
            };
            sexpr("select", [mode.to_string(), dump_expr(predicate)])
        }
        Stage::Conditioned {
            on,
            requires,
            valid_when,
        } => sexpr(
            "conditioned",
            [on.text.clone(), c_paths("requires", requires)]
                .into_iter()
                .chain(
                    valid_when
                        .iter()
                        .map(|e| sexpr("valid-when", [dump_expr(e)])),
                ),
        ),
        Stage::DerivedFrom(paths) => c_paths("derived-from", paths),
        Stage::Assuming(paths) => c_paths("assuming", paths),
        Stage::Supersedes { target, unless } => {
            sexpr("supersedes", [target.dotted(), c_paths("when-not", unless)])
        }
    }
}

fn c_domain(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => sexpr(
            "interval",
            [
                if *lo_closed { "closed" } else { "open" }.to_string(),
                dump_expr(lo),
                dump_expr(hi),
                if *hi_closed { "closed" } else { "open" }.to_string(),
            ],
        ),
        Domain::Family(path) => sexpr("family", [path.dotted()]),
    }
}

/// Compares propositions written in different modules, where a reference to an imported
/// declaration carries a marker the declaring module's own reference lacks.
fn same_proposition(a: &Prop, b: &Prop) -> bool {
    let key = |prop: &Prop| canonical_prop(prop, |path| path.declaration = false);
    key(a) == key(b)
}

#[doc(hidden)]
pub fn canonical_prop(prop: &Prop, mut map: impl FnMut(&mut Path)) -> String {
    let mut prop = prop.clone();
    crate::resolve::Paths {
        key: "",
        f: &mut |_: &str, path: &mut Path| map(path),
    }
    .prop(&mut prop);
    c_prop(&prop)
}

fn c_prop(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } => {
            sexpr("forall", [var.text.clone(), c_domain(domain), c_prop(body)])
        }
        Prop::Exists { var, domain, body } => {
            sexpr("exists", [var.text.clone(), c_domain(domain), c_prop(body)])
        }
        Prop::Limit { var, to, lhs, rhs } => sexpr(
            "limit",
            [
                var.text.clone(),
                dump_expr(to),
                dump_expr(lhs),
                dump_expr(rhs),
            ],
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => sexpr(
            "invariant",
            [
                target.dotted(),
                sexpr("vars", vars.iter().map(|v| v.text.clone())),
                sexpr("images", images.iter().map(dump_expr)),
            ],
        ),
        Prop::Ode(ode) => sexpr(
            "ode",
            [ode.var.text.clone(), c_domain(&ode.domain)]
                .into_iter()
                .chain(dump_ode(ode)),
        ),
        Prop::Holds(expr) => sexpr("holds", [dump_expr(expr)]),
    }
}

fn c_judges(judges: &[crate::span::Spanned<Judge>]) -> Vec<String> {
    judges
        .iter()
        .filter_map(|judge| match &judge.node {
            Judge::At(bindings) | Judge::Witness(bindings) => {
                let tag = if matches!(judge.node, Judge::At(_)) {
                    "at"
                } else {
                    "witness"
                };
                Some(sexpr(tag, bindings.iter().map(dump_binding)))
            }
            Judge::Accept(expr) => Some(sexpr("accept", [dump_expr(expr)])),
            Judge::Assuming(paths) => Some(c_paths("assuming", paths)),
            Judge::Expect { .. } => None,
        })
        .collect()
}

fn c_method(method: &Method) -> String {
    sexpr(
        "by",
        std::iter::once(method.name.text.clone()).chain(method.arg.iter().map(|arg| {
            let text = match arg {
                MethodArg::Str(text) | MethodArg::LeanRefute(text) => quoted(&text.value),
                MethodArg::Lake {
                    theorem,
                    project,
                    module,
                    ..
                } => sexpr(
                    "lake",
                    [quoted(&project.value), module.dotted(), theorem.dotted()],
                ),
            };
            if arg.is_refutation() {
                sexpr("refute", [text])
            } else {
                text
            }
        })),
    )
}

fn c_artifact(art: &ResolvedArtifact, loaded: Option<&LoadedArtifact>) -> String {
    let mut includes: Vec<String> = art.includes.iter().map(Path::dotted).collect();
    includes.sort();
    includes.dedup();
    let from = match &art.from {
        None => "none".to_string(),
        Some((lit, _)) => quoted(&lit.value),
    };
    let bound_sha = match loaded {
        Some(LoadedArtifact::MissingBytes { expected_sha256 }) => quoted(expected_sha256),
        _ => loaded
            .and_then(LoadedArtifact::file_sha256)
            .map_or_else(|| "unbound".to_string(), quoted),
    };
    sexpr(
        "artifact",
        [
            art.name.clone(),
            format!("{:?}", art.kind),
            c_type(&art.ty),
            sexpr("from", [from]),
            sexpr("sha256", [bound_sha]),
            sexpr("axes", art.axes.iter().map(Path::dotted)),
            sexpr("rows", art.rows.iter().map(|(n, _)| n.to_string())),
            sexpr("includes", includes),
        ]
        .into_iter()
        .chain((!art.coordinates().is_empty()).then(|| dump_coordinates(art.coordinates())))
        .chain(match &art.options {
            ArtifactOptions::Csv(cfg) => Some(sexpr(
                "csv",
                [
                    format!("{:?}", cfg.layout),
                    quoted(&cfg.delimiter.to_string()),
                    sexpr("labels", cfg.labels.iter().map(|s| quoted(s))),
                    sexpr("objects", cfg.objects.iter().map(|s| quoted(s))),
                ],
            )),
            ArtifactOptions::Fits(cfg) if cfg != &fits_data::Config::default() => Some(sexpr(
                "fits",
                [
                    sexpr(
                        "hdu",
                        cfg.hdu.as_ref().map(|hdu| match hdu {
                            fits_data::HduSelection::Name(name) => quoted(name),
                            fits_data::HduSelection::Index(n) => n.to_string(),
                        }),
                    ),
                    sexpr("labels", cfg.labels.iter().map(|s| quoted(s))),
                    sexpr("objects", cfg.objects.iter().map(|s| quoted(s))),
                ],
            )),
            _ => None,
        })
        .chain(art.release.iter().map(|r| sexpr("release", [r.dotted()])))
        .chain(art.provenance.iter().flat_map(|record| {
            use crate::parser::dump_provenance_file;
            std::iter::once(dump_provenance_file("producer", &record.script)).chain(
                record
                    .inputs
                    .iter()
                    .map(|file| dump_provenance_file("input", file)),
            )
        })),
    )
}

fn c_compare(c: &ResolvedCompare) -> String {
    sexpr(
        "compare",
        [
            c.name.clone(),
            c_paths("observed", &c.observed),
            dump_expr(&c.model),
        ]
        .into_iter()
        .chain(c_judges(&c.judges))
        .chain(
            c.scope_alpha
                .iter()
                .map(|a| sexpr("accept_alpha", [a.clone()])),
        )
        .chain([c_method(&c.method)]),
    )
}

/// The canonical text of every declaration, keyed by kind and name.
pub fn canonical_items(
    p: &ResolvedProgram,
    artifacts: &BTreeMap<String, LoadedArtifact>,
) -> BTreeMap<String, String> {
    let mut items = BTreeMap::new();
    for a in p.assumptions.values() {
        items.insert(
            format!("assumption:{}", a.name),
            sexpr(
                "assumption",
                [
                    a.name.clone(),
                    format!("{:?}", a.kind),
                    quoted(&a.statement),
                ]
                .into_iter()
                .chain(a.discharge.iter().map(|d| match &d.claim {
                    Some(claim) => sexpr("discharge", [c_prop(&d.states), claim.dotted()]),
                    None => sexpr("states", [c_prop(&d.states)]),
                })),
            ),
        );
    }
    for (name, statement) in &p.catalogues {
        items.insert(
            format!("catalogue:{name}"),
            sexpr("catalogue", [name.clone(), quoted(statement)]),
        );
    }
    for (name, f) in &p.fits {
        let f = &f.decl;
        items.insert(
            format!("fit:{name}"),
            sexpr(
                "agreement",
                crate::parser::fit_header(f)
                    .into_iter()
                    .chain(c_judges(&f.judges))
                    .chain([c_method(&f.method)]),
            ),
        );
    }
    for (name, c) in &p.correlations {
        items.insert(
            format!("correlated:{name}"),
            sexpr(
                "correlated",
                [
                    name.clone(),
                    c_paths("pair", &c.pair),
                    dump_expr(&c.cov),
                    c_paths("assuming", &c.assuming),
                ],
            ),
        );
    }
    for (name, r) in &p.releases {
        items.insert(
            format!("release:{name}"),
            sexpr(
                "release",
                [
                    name.clone(),
                    quoted(&r.statement),
                    sexpr("objects", r.objects.iter().map(Path::dotted)),
                    sexpr("covariance", r.covariance.iter().map(Path::dotted)),
                ],
            ),
        );
    }
    for art in p.artifacts.values() {
        items.insert(
            format!("artifact:{}", art.name),
            c_artifact(art, artifacts.get(&art.name)),
        );
    }
    for t in p.tables.values() {
        items.insert(
            format!("table:{}", t.name),
            sexpr(
                "table",
                [
                    t.name.clone(),
                    sexpr("columns", t.columns.iter().map(|c| c.text.clone())),
                ]
                .into_iter()
                .chain(t.rows.iter().map(|row| {
                    sexpr(
                        "row",
                        std::iter::once(row.label.text.clone())
                            .chain(row.cells.iter().map(dump_expr)),
                    )
                })),
            ),
        );
    }
    for n in p.nuisances.values() {
        items.insert(
            format!("nuisance:{}", n.name),
            sexpr(
                "nuisance",
                [
                    n.name.clone(),
                    c_type(&n.ty),
                    dump_expr(&n.prior),
                    c_paths("assuming", &n.assuming),
                ],
            ),
        );
    }
    for c in p.conventions.values() {
        items.insert(
            format!("convention:{}", c.name),
            sexpr(
                "convention",
                [c.name.clone(), c_type(&c.ty), dump_expr(&c.value)]
                    .into_iter()
                    .chain(
                        c.authority
                            .iter()
                            .map(|text| sexpr("authority", [quoted(text)])),
                    ),
            ),
        );
    }
    for u in p.units.values() {
        items.insert(
            format!("unit:{}", u.symbol),
            sexpr(
                "unit",
                [
                    u.symbol.clone(),
                    quoted(&u.name),
                    sexpr("dimension", vec_text(&u.dimension)),
                    u.exact.to_string(),
                    u.pi_pow.to_string(),
                    sexpr("authority", [quoted(&u.authority)]),
                ],
            ),
        );
    }
    for b in p.bounded.values() {
        items.insert(
            format!("bounded:{}", b.name),
            sexpr(
                "bounded",
                [
                    b.name.clone(),
                    dump_expr(&b.bound),
                    c_paths("assuming", &b.assuming),
                ],
            ),
        );
    }
    for o in p.observables.values() {
        let layer = match o.layer {
            Layer::Measurement => "measurement",
            Layer::Inference => "inference",
            Layer::Prediction => "prediction",
        };
        items.insert(
            format!("observable:{}", o.name),
            sexpr(
                layer,
                [o.name.clone(), c_type(&o.ty)]
                    .into_iter()
                    .chain(o.stages.iter().map(|s| canonical_stage(&s.node))),
            ),
        );
    }
    for r in p.roles.values() {
        items.insert(
            format!("role:{}", r.name),
            sexpr(
                "role",
                [r.name.clone(), c_type(&r.ty), quoted(&r.doc)]
                    .into_iter()
                    .chain((!r.coordinates.is_empty()).then(|| dump_coordinates(&r.coordinates))),
            ),
        );
    }
    for t in p.theories.values() {
        let params: Vec<String> = t
            .params
            .iter()
            .map(|p| {
                sexpr(
                    "param",
                    [p.name.text.clone(), c_type(&p.ty)]
                        .into_iter()
                        .chain(
                            p.bounds
                                .iter()
                                .map(|(lo, hi)| sexpr("in", [dump_expr(lo), dump_expr(hi)])),
                        )
                        .chain(
                            p.backend
                                .iter()
                                .map(|call| sexpr("from", [dump_expr(call)])),
                        ),
                )
            })
            .collect();
        let mut grants: Vec<String> = t.grants.iter().map(Path::dotted).collect();
        grants.sort();
        grants.dedup();
        let declared_grants: BTreeSet<_> = t.declared_grants.iter().map(Path::dotted).collect();
        let origins = t.origins.iter().map(|(member, owner)| {
            let (module, theory) = symbol_id(p, owner);
            sexpr(
                "member",
                [member.clone(), sexpr("theory", [module, theory])]
                    .into_iter()
                    .chain(t.member_mixins.get(member).map(|origin| {
                        let (module, mixin) = symbol_id(p, &origin.mixin);
                        sexpr("mixin", [module, mixin])
                    })),
            )
        });
        items.insert(
            format!("theory:{}", t.name),
            sexpr(
                "theory",
                [
                    t.name.clone(),
                    sexpr(
                        "extends",
                        t.extends.iter().map(|(parent, _)| parent.clone()),
                    ),
                    sexpr("params", params),
                    sexpr("grants", grants),
                    sexpr("origins", origins),
                ]
                .into_iter()
                .chain((!t.relaxations.is_empty()).then(|| c_paths("relax", &t.relaxations)))
                .chain(
                    (!declared_grants.is_empty())
                        .then(|| sexpr("declared_grants", declared_grants)),
                )
                .chain((!t.overridden_mixin_members.is_empty()).then(|| {
                    sexpr(
                        "overridden",
                        t.overridden_mixin_members.iter().map(|(member, origin)| {
                            let (module, mixin) = symbol_id(p, &origin.mixin);
                            sexpr("member", [member.clone(), module, mixin])
                        }),
                    )
                }))
                .chain((!t.includes.is_empty()).then(|| c_paths("includes", &t.includes)))
                .chain(t.defs.values().map(canonical_def))
                .chain(
                    t.constraints
                        .iter()
                        .map(|constraint| sexpr("where", [dump_expr(&constraint.predicate)])),
                ),
            ),
        );
    }
    for (name, paths) in &p.assumption_bundles {
        items.insert(format!("assumptions:{name}"), c_paths("assumptions", paths));
    }
    for (name, item) in &p.mixins {
        let mut kind = item.kind.clone();
        let ItemKind::Mixin { members, .. } = &mut kind else {
            unreachable!();
        };
        members.sort_by_cached_key(|member| match &member.node {
            Member::Include(path) => Some(symbol_id(p, &path.dotted())),
            _ => None,
        });
        items.insert(format!("mixin:{name}"), dump_item(&kind));
    }
    for (name, d) in &p.defs {
        items.insert(format!("def:{name}"), canonical_def(&d.def));
    }
    let c_arms = |arms: &[Arm]| -> Vec<String> {
        arms.iter()
            .map(|arm| {
                sexpr(
                    "arm",
                    [
                        arm.label.dotted(),
                        sexpr("binders", arm.binders.iter().map(|b| b.text.clone())),
                        dump_expr(&arm.body),
                    ]
                    .into_iter()
                    .chain(arm.shared.iter().map(|shift| {
                        sexpr(
                            "shared",
                            [shift.systematic.dotted(), dump_expr(&shift.along)],
                        )
                    })),
                )
            })
            .collect()
    };
    for b in p.bridges.values() {
        items.insert(
            format!("bridge:{}", b.name),
            sexpr(
                "bridge",
                [
                    b.name.clone(),
                    b.theory.clone(),
                    c_paths("targets", &b.targets),
                    c_paths("grants", &b.grants),
                ]
                .into_iter()
                .chain(b.mixin.iter().map(|name| sexpr("mixin", [name.clone()])))
                .chain(c_arms(&b.arms)),
            ),
        );
    }
    for r in p.reductions.values() {
        items.insert(
            format!("reduction:{}", r.name),
            sexpr(
                "reduction",
                [
                    r.name.clone(),
                    c_paths("inputs", &r.inputs),
                    c_paths("targets", &r.targets),
                    c_paths("requires", &r.requires),
                    c_paths("grants", &r.grants),
                ]
                .into_iter()
                .chain(
                    r.valid_when
                        .iter()
                        .map(|e| sexpr("valid_when", [dump_expr(e)])),
                )
                .chain(c_arms(&r.arms)),
            ),
        );
    }
    for c in p.conditions.values() {
        items.insert(
            format!("condition:{}", c.name),
            sexpr(
                "condition",
                [c.name.clone(), c_params(&c.params), c_prop(&c.body)],
            ),
        );
    }
    for c in p.claims.values() {
        let goal = match &c.goal {
            Goal::Prop(prop) => c_prop(prop),
            Goal::Relation {
                subject,
                verb,
                condition,
            } => sexpr(
                match verb {
                    Verb::Supports => "supports",
                    Verb::Conflicts => "conflicts",
                },
                [dump_expr(subject), dump_expr(condition)],
            ),
        };
        items.insert(
            format!("claim:{}", c.name),
            sexpr(
                "claim",
                [c.name.clone(), goal]
                    .into_iter()
                    .chain(c_judges(&c.judges))
                    .chain([c_method(&c.method)]),
            ),
        );
    }
    for c in p.compares.values() {
        items.insert(format!("compare:{}", c.name), c_compare(c));
    }
    for s in p.scopes.values() {
        items.insert(
            format!("scope:{}", s.name),
            sexpr(
                "scope",
                std::iter::once(s.name.clone()).chain(s.entries.iter().map(|entry| {
                    match &entry.node {
                        ScopeEntry::AuditBlock {
                            name,
                            observed,
                            accept,
                            replacements,
                            after,
                        } => sexpr(
                            "audit_block",
                            [
                                name.text.clone(),
                                c_paths("observed", observed),
                                sexpr("accept", accept.iter().map(dump_expr)),
                            ]
                            .into_iter()
                            .chain(
                                replacements
                                    .iter()
                                    .map(crate::parser::dump_replacement_budget),
                            )
                            .chain([c_paths("after", after)]),
                        ),
                        ScopeEntry::Obligation { target, after } => {
                            sexpr("obligation", [target.dotted(), c_paths("after", after)])
                        }
                        ScopeEntry::Policy(policy) => match policy {
                            crate::ast::ScopePolicy::Backend(b) => sexpr("backend", [b.clone()]),
                            crate::ast::ScopePolicy::Baseline(p) => sexpr("baseline", [p.dotted()]),
                            crate::ast::ScopePolicy::FreeParameters(n) => {
                                sexpr("limit_free_parameters", [n.to_string()])
                            }
                            crate::ast::ScopePolicy::Price(n) => {
                                sexpr("limit_price", [n.to_string()])
                            }
                            crate::ast::ScopePolicy::QDmap(value) => {
                                sexpr("q_dmap", [value.clone()])
                            }
                            crate::ast::ScopePolicy::ShareWitness(paths) => {
                                c_paths("share_witness", paths)
                            }
                            crate::ast::ScopePolicy::Alpha(a) => sexpr("alpha", [a.clone()]),
                            crate::ast::ScopePolicy::Allow(paths) => {
                                let mut sorted: Vec<_> = paths.iter().map(Path::dotted).collect();
                                sorted.sort();
                                sorted.dedup();
                                sexpr("allow", sorted)
                            }
                        },
                        ScopeEntry::Open {
                            name,
                            response,
                            phenomenon,
                        } => crate::parser::dump_open(name, response.as_deref(), phenomenon),
                        ScopeEntry::Note { name, text } => sexpr(
                            "note",
                            name.iter().map(Path::dotted).chain([quoted(&text.value)]),
                        ),
                    }
                })),
            ),
        );
    }
    items
}

fn ir_hash(resolved: &ResolvedProgram, items: &BTreeMap<String, String>) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"plumb.ir/v1\n");
    for import in &resolved.imports {
        hasher.update(format!("import {import}\n"));
    }
    for (module, names) in &resolved.import_items {
        let names: Vec<String> = names
            .iter()
            .map(|(local, name)| format!("{name} as {local}"))
            .collect();
        hasher.update(format!("import {module} ({})\n", names.join(", ")));
    }
    for (local, (module, orig)) in &resolved.symbol_origins {
        hasher.update(format!("origin {local}\t{module}::{orig}\n"));
    }
    for (key, text) in items {
        let item_digest = sha256_hex(text.as_bytes());
        hasher.update(format!("{key}\t{item_digest}\n"));
    }
    format!("{:x}", hasher.finalize())
}
