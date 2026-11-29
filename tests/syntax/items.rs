use plumb::check::{MemoryStore, check};
use plumb::syntax::ast::*;
use plumb::syntax::diag::{Code, Severity};
use plumb::syntax::parser::{Parse, dump, dump_expr, format, parse};
use plumb::syntax::span::{FileId, SourceFile};

fn parse_valid(file: &SourceFile) -> Parse {
    let parsed = parse(file);
    assert!(
        parsed.diagnostics.is_empty(),
        "{}: {:?}",
        file.name,
        parsed.diagnostics
    );
    parsed
}

const MODULE: &str = r#"
-- File preamble.
import    std.cosmology -- import note
import std.second
assumption stat.gaussian  : StatisticalModel "Gaussian \"errors\""
artifact data : Vector[data.axes, km/s] -- artifact header
 sha256 ?
 axes data_axis
 rows 02
 includes stat.gaussian, calibration.instrument
artifact data_axis : Axes sha256 "fixed"
table points (radius,sample)
  | first ⇒ 1 kpc,  2.0 km/s -- row note
  | second => 3 kpc, 4 km/s
nuisance offset : mag ~ gaussian(sigma := 0.02 mag)
 assuming calibration.instrument
measurement flux : Scalar[astro.flux, mag]
  -- Stage preamble.
  value data["flux"] -- raw column
  transform x ⇒ x - 0.012 mag
  shared offset along ones
  bounded dust: abs(delta) ≤ 0.02 mag along data["dust"]
  noise gaussian(cov := data_cov) assuming stat.gaussian
  select mask covariate R ≥ 2 kpc
  select censor x > floor
  select truncate observed x < limit
  select truncate latent x < bound
  conditioned on template requires ontology.background
    valid when abs(ratio - 1) ≤ 0.1
  derived from data, template
  assuming calibration.instrument
inference refined : Scalar[astro.flux, mag]
  conditioned on model requires stat.gaussian
prediction baseline : Scalar[astro.flux, mag]
  derived from template
def one := 1e0
def velocity (x : km) (t : s) : km/s := x / t
theory physics param v:km/s grants regime.newtonian
  def travel (t : s) := v*t
bridge response : physics → flux
  | flux, x, t ⇒ travel(t)
  | bias => 0
condition bounded_flux (T : Theory) :=
  ∀ r ∈ (0, ∞], ∃ s in family.stable, 0 ≤ T.flux(r) ≤ s
condition recovery := as x → ∞, model(x) → 1
condition scaling := invariant response under (x, t) → (s*x, s*t)
claim supports_flux : physics(v := 5 km/s) supports bounded_flux(physics)
 at v := 5 km/s, t := 1 s
 witness x := 2 km
 accept score ≤ 1
 assuming regime.newtonian
 expect blocked missing_asset by flux.select, flux.noise
 := by exact_rational std.kernel
claim failure : physics conflicts bounded_flux(physics) := by witness_check "external note"
compare compare_flux : flux, refined ~ response at v := 5 km/s := by gaussian_ldlt
scope scopes.first
  obligation supports_flux
  obligation compare_flux after supports_flux, failure
  open unknown_case "Open question"
-- Final note.
"#;

#[test]
fn every_declaration_and_clause_round_trips() {
    let file = SourceFile::with_id(FileId(13), "all-items.plumb", MODULE);
    let parsed = parse_valid(&file);
    let [
        assumption,
        artifact,
        axes,
        table,
        nuisance,
        measurement,
        inference,
        prediction,
        def,
        typed_def,
        theory,
        bridge,
        condition,
        limit,
        invariant,
        claim,
        conflict,
        compare,
        scope,
    ] = &parsed.module.items[..]
    else {
        panic!("unexpected declarations: {}", dump(&parsed.module));
    };
    assert_eq!(
        parsed
            .module
            .imports
            .iter()
            .map(Path::dotted)
            .collect::<Vec<_>>(),
        ["std.cosmology", "std.second"]
    );
    assert!(
        matches!(&assumption.kind, ItemKind::Assumption { statement: Some(s), .. } if s.value == "Gaussian \"errors\"")
    );
    assert!(matches!(&artifact.kind, ItemKind::Artifact { pins, .. } if
        matches!(&pins[0].node, Pin::Sha256(None)) &&
        matches!(&pins[1].node, Pin::Axes(p) if p.dotted() == "data_axis") &&
        pins[2].node == Pin::Rows(2) &&
        matches!(&pins[3].node, Pin::Includes(p) if p.len() == 2)
    ));
    assert!(matches!(&axes.kind, ItemKind::Artifact { pins, .. } if
        matches!(&pins[0].node, Pin::Sha256(Some(s)) if s.value == "fixed")));
    assert!(
        matches!(&table.kind, ItemKind::Table { columns, rows, .. } if
        columns.len() == 2 && rows.len() == 2 && rows[1].label.text == "second")
    );
    assert!(matches!(&nuisance.kind, ItemKind::Nuisance { assuming, .. } if assuming.len() == 1));
    assert!(
        matches!(&measurement.kind, ItemKind::Observable { layer: Layer::Measurement, stages, .. } if stages.len() == 12)
    );
    assert!(
        matches!(&inference.kind, ItemKind::Observable { layer: Layer::Inference, stages, .. } if
        matches!(&stages[0].node, Stage::Conditioned { valid_when: None, .. }))
    );
    assert!(
        matches!(&prediction.kind, ItemKind::Observable { layer: Layer::Prediction, stages, .. } if
        matches!(&stages[0].node, Stage::DerivedFrom(_)))
    );
    assert!(matches!(&def.kind, ItemKind::Def(def) if def.params.is_empty() && def.ty.is_none()));
    assert!(
        matches!(&typed_def.kind, ItemKind::Def(def) if def.params.len() == 2 && def.ty.is_some())
    );
    assert!(matches!(&theory.kind, ItemKind::Theory { members, .. } if
        matches!(members[0].node, Member::Param(_)) &&
        matches!(members[1].node, Member::Grants(_)) &&
        matches!(members[2].node, Member::Def(_))));
    assert!(matches!(&bridge.kind, ItemKind::Bridge { arms, .. } if
        arms[0].label.text == "flux" && arms[0].binders.len() == 2 && arms[1].binders.is_empty()));
    assert!(
        matches!(&condition.kind, ItemKind::Condition { body: Prop::Forall { body, .. }, .. } if
        matches!(body.as_ref(), Prop::Exists { domain: Domain::Family(_), .. }))
    );
    assert!(
        matches!(&limit.kind, ItemKind::Condition { body: Prop::Limit { to, .. }, .. } if dump_expr(to) == "inf")
    );
    assert!(
        matches!(&invariant.kind, ItemKind::Condition { body: Prop::Invariant { vars, images, .. }, .. } if vars.len() == images.len())
    );
    assert!(
        matches!(&claim.kind, ItemKind::Claim { goal: Goal::Relation { verb: Verb::Supports, .. }, judges, method, .. } if
        judges.len() == 5 && matches!(&method.arg, Some(MethodArg::Path(p)) if p.dotted() == "std.kernel"))
    );
    assert!(
        matches!(&conflict.kind, ItemKind::Claim { goal: Goal::Relation { verb: Verb::Conflicts, .. }, method, .. } if
        matches!(&method.arg, Some(MethodArg::Str(s)) if s.value == "external note"))
    );
    assert!(
        matches!(&compare.kind, ItemKind::Compare { observed, method, .. } if observed.len() == 2 && method.arg.is_none())
    );
    assert!(matches!(&scope.kind, ItemKind::Scope { entries, .. } if entries.len() == 3));

    let canonical = format(&parsed.module, &file);
    assert!(canonical.contains("import std.cosmology -- import note\n"));
    assert!(canonical.contains("artifact data: Vector[data.axes, km/s] -- artifact header\n"));
    assert!(canonical.contains("  | first => 1 kpc, 2 km/s -- row note\n"));
    assert!(canonical.contains("  -- Stage preamble.\n  value data[\"flux\"] -- raw column\n"));
    assert!(canonical.contains("forall r in (0, inf], exists s in family.stable"));
    assert!(canonical.contains("  := by exact_rational std.kernel\n"));
    assert!(canonical.ends_with("-- Final note.\n"));

    let canonical_file = SourceFile::new("canonical.plumb", &canonical);
    let reparsed = parse_valid(&canonical_file);
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert_eq!(format(&reparsed.module, &canonical_file), canonical);
}

#[test]
fn observable_stage_order_and_shapes_are_retained() {
    let file = SourceFile::new("stages.plumb", MODULE);
    let parsed = parse_valid(&file);
    let stages = parsed
        .module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Observable {
                layer: Layer::Measurement,
                stages,
                ..
            } => Some(stages),
            _ => None,
        })
        .expect("measurement");
    let [
        value,
        transform,
        shared,
        bounded,
        noise,
        mask,
        censor,
        observed,
        latent,
        conditioned,
        derived,
        assuming,
    ] = &stages[..]
    else {
        panic!("expected all clauses")
    };
    assert!(matches!(
        value.node,
        Stage::Value(Expr {
            kind: ExprKind::Index { .. },
            ..
        })
    ));
    assert!(
        matches!(&transform.node, Stage::Transform { var, body } if var.text == "x" && dump_expr(body) == "(- x (qty 0.012 mag))")
    );
    assert!(
        matches!(&shared.node, Stage::Shared { nuisance, along } if nuisance.dotted() == "offset" && dump_expr(along) == "ones")
    );
    assert!(
        matches!(&bounded.node, Stage::Bounded { name, along, .. } if name.text == "dust" && dump_expr(along) == "(index data \"dust\")")
    );
    assert!(
        matches!(&noise.node, Stage::Noise { assuming, .. } if assuming[0].dotted() == "stat.gaussian")
    );
    assert!(matches!(
        mask.node,
        Stage::Select {
            mode: SelectMode::MaskCovariate,
            ..
        }
    ));
    assert!(matches!(
        censor.node,
        Stage::Select {
            mode: SelectMode::Censor,
            ..
        }
    ));
    assert!(matches!(
        observed.node,
        Stage::Select {
            mode: SelectMode::TruncateObserved,
            ..
        }
    ));
    assert!(matches!(
        latent.node,
        Stage::Select {
            mode: SelectMode::TruncateLatent,
            ..
        }
    ));
    assert!(
        matches!(&conditioned.node, Stage::Conditioned { on, requires, valid_when: Some(_)}
        if on.text == "template" && requires[0].dotted() == "ontology.background")
    );
    assert!(matches!(&derived.node, Stage::DerivedFrom(paths) if paths.len() == 2));
    assert!(
        matches!(&assuming.node, Stage::Assuming(paths) if paths[0].dotted() == "calibration.instrument")
    );
    assert!(
        stages
            .windows(2)
            .all(|pair| pair[0].span.end <= pair[1].span.start)
    );
}

#[test]
fn formatter_keeps_comments_inside_multiline_expressions() {
    let file = SourceFile::new(
        "comments.plumb",
        "  -- head\n\ndef f := (\n  1 + -- inside\n  2) -- trailing\n-- end",
    );
    let parsed = parse_valid(&file);
    let canonical = format(&parsed.module, &file);
    assert_eq!(
        canonical,
        "-- head\n-- inside\ndef f := 1 + 2 -- trailing\n-- end\n"
    );
    let canonical_file = SourceFile::new("canonical.plumb", &canonical);
    let reparsed = parse_valid(&canonical_file);
    assert_eq!(format(&reparsed.module, &canonical_file), canonical);
    assert_eq!(dump(&reparsed.module), dump(&parsed.module));
}

#[test]
fn assumption_after_noise_on_a_new_line_is_a_separate_stage() {
    let file = SourceFile::new(
        "noise.plumb",
        "measurement m: Scalar\n  noise gaussian(sigma := 1) -- note\n  assuming stat.gaussian\n",
    );
    let parsed = parse_valid(&file);
    let ItemKind::Observable { stages, .. } = &parsed.module.items[0].kind else {
        panic!("expected measurement");
    };
    let [noise, assuming] = &stages[..] else {
        panic!("expected separate noise and assuming stages");
    };
    assert!(matches!(&noise.node, Stage::Noise { assuming, .. } if assuming.is_empty()));
    assert!(
        matches!(&assuming.node, Stage::Assuming(paths) if paths[0].dotted() == "stat.gaussian")
    );
    assert_eq!(format(&parsed.module, &file), file.text);
}

#[test]
fn empty_module_and_comment_only_module() {
    for (input, expected) in [
        ("", ""),
        ("   \n\n", ""),
        (" -- only comment  ", "-- only comment\n"),
    ] {
        let file = SourceFile::new("empty.plumb", input);
        let parsed = parse_valid(&file);
        assert_eq!(format(&parsed.module, &file), expected);
        assert_eq!(dump(&parsed.module), "(module)");
    }
}

#[test]
fn checker_accepts_distinct_obligations_across_sources() {
    let store = MemoryStore::default();
    let one = SourceFile::with_id(
        FileId(1),
        "one.plumb",
        "claim theorem: 1 + 1 == 2 := by exact_rational",
    );
    let two = SourceFile::with_id(
        FileId(2),
        "two.plumb",
        "claim other: 2 * 2 == 4 := by exact_rational",
    );
    let report = check(&[one, two], &store);
    assert!(report.diagnostics.is_empty());
    assert_eq!(report.coverage.total_obligations, 2);
    assert_eq!(report.findings["other"].obligation_id, "other");
    assert_eq!(report.findings["theorem"].obligation_id, "theorem");
}

#[test]
fn checker_rejects_duplicate_claim_and_compare_names() {
    let claim = "claim repeated: 1 == 1 := by exact_rational";
    let compare = "compare repeated: obs ~ model := by gaussian_ldlt";
    let first = SourceFile::with_id(FileId(1), "first.plumb", claim);
    for duplicate in [claim, compare] {
        let second = SourceFile::with_id(FileId(2), "second.plumb", duplicate);
        let report = check(&[first.clone(), second.clone()], &MemoryStore::default());
        let diagnostic = report
            .diagnostics
            .iter()
            .find(|diag| diag.code == Code::DuplicateDefinition)
            .expect("duplicate obligation diagnostic");
        assert_eq!(diagnostic.severity, Severity::Error);
        let span = diagnostic.primary.span;
        assert_eq!(span.file, second.id);
        assert_eq!(
            &second.text[span.start as usize..span.end as usize],
            "repeated"
        );
        assert_eq!(diagnostic.secondary[0].span.file, first.id);
        assert!(report.findings.is_empty());
        assert!(report.ir_sha256.is_empty());
    }
}

#[test]
fn checker_clears_findings_when_any_file_has_errors() {
    let valid = SourceFile::with_id(FileId(10), "valid.plumb", "claim kept: a == b := by method");
    let bad = SourceFile::with_id(
        FileId(11),
        "bad.plumb",
        "claim invalid: 3 unknown == 2 := by method",
    );
    let report = check(&[valid, bad], &MemoryStore::default());
    assert!(
        report.diagnostics.iter().any(|diag| {
            diag.severity == Severity::Error && diag.primary.span.file == FileId(11)
        })
    );
    assert!(report.findings.is_empty());
    assert!(report.ir_sha256.is_empty());
}

#[test]
fn checker_digest_is_stable_for_layout_and_changes_for_semantics() {
    let file = SourceFile::with_id(
        FileId(7),
        "original.plumb",
        "def m := 1.000\nclaim witness_value : m == 1e0 := by exact_rational",
    );
    let canonical = format(&parse_valid(&file).module, &file);
    let equivalent = SourceFile::with_id(
        FileId(99),
        "other.plumb",
        format!("-- Comments and file IDs are absent from IR.\n{canonical}"),
    );
    let edit = SourceFile::new("edit.plumb", canonical.replace("def m := 1", "def m := 2"));
    let store = MemoryStore::default();
    let base = check(&[file], &store).ir_sha256;
    assert_eq!(base.len(), 64);
    assert!(
        base.bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    );
    assert_eq!(base, check(&[equivalent], &store).ir_sha256);
    let edited = check(&[edit], &store);
    assert!(edited.diagnostics.is_empty());
    assert_eq!(edited.ir_sha256.len(), 64);
    assert_ne!(base, edited.ir_sha256);
}
