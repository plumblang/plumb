use plumb::check::{MemoryStore, check};
use plumb::syntax::ast::*;
use plumb::syntax::diag::{Code, Severity};
use plumb::syntax::parser::{Parse, dump, dump_expr, format, parse};
use plumb::syntax::span::{FileId, SourceFile, Spanned};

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
 from "data/sample.table.json"
 axes data_axis
 rows 02
 includes stat.gaussian, calibration.instrument
artifact data_axis : Axes from "data/sample.axes.json"
table points (radius,sample)
  | first ⇒ 1 kpc,  2.0 km/s -- row note
  | second => 3 kpc, 4 km/s
nuisance offset : mag ~ gaussian(sigma = 0.02 mag)
 assuming calibration.instrument
role astro.flux : mag "Calibrated \"flux\"" -- role note
role astro.bias:Dimensionless
measurement flux : astro.flux as mag {
  -- Stage preamble.
  value data["flux"] -- raw column
  transform x ⇒ x - 0.012 mag
  shared offset along ones
  bounded dust: abs(delta) ≤ 0.02 mag along data["dust"]
  noise gaussian(cov = data_cov) assuming stat.gaussian
  select mask covariate R ≥ 2 kpc
  select censor x > floor
  select truncate observed x < limit
  select truncate latent x < bound
  conditioned on template requires ontology.background
    valid when abs(ratio - 1) ≤ 0.1
  derived from data, template
  assuming calibration.instrument
}
inference refined : astro.flux as mag {
  conditioned on model requires stat.gaussian
  supersedes  flux when not ontology.background,stat.gaussian
}
prediction baseline : astro.flux {
  derived from template
}
def one = 1e0
def velocity(x : km, t : s) : km/s = x / t
theory physics {
  param v:km/s in [1 km/s,  9 km/s]
  assume regime.newtonian
  def travel(t : s) = v*t
  predict response assuming regime.newtonian,  stat.gaussian { -- bridge header
    astro.flux(x, t) = travel(t)
    astro.bias = 0
  }
  predict astro.bias = 0 -- shorthand
}
theory fast_physics extends physics { -- child note
  param boost : Dimensionless
  override def travel(t : s) = boost*v*t
}
rule bias_of_flux : ( astro.flux ) -> astro.bias
  grants stat.gaussian
  = flux / (1 mag)
rule both : (astro.flux, astro.bias) → astro.flux, astro.bias
  {
    astro.flux(x) = flux(x) + bias
    astro.bias = bias
  }
condition bounded_flux(T : Theory) =
  ∀ r ∈ (0, ∞], ∃ s in family.stable, 0 ≤ T.flux(r) ≤ s
condition recovery = as x → ∞, model(x) → 1
condition scaling = invariant physics.response under (x, t) → (s*x, s*t)
claim supports_flux : physics(v = 5 km/s) supports bounded_flux(physics)
 at v = 5 km/s, t = 1 s
 witness x = 2 km
 accept score ≤ 1
 assuming regime.newtonian
 expect blocked missing_asset from flux.select, flux.noise
 by exact_rational
claim failure : physics conflicts bounded_flux(physics) by witness_check "external note"
compare compare_flux : flux, refined ~ physics.response at v = 5 km/s by gaussian_ldlt
scope scopes.first {
  check supports_flux
  check compare_flux after supports_flux, failure
  open unknown_case "Open question"
}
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
        role,
        bare_role,
        measurement,
        inference,
        prediction,
        def,
        typed_def,
        theory,
        bridge,
        shorthand,
        child,
        reduction,
        mapping,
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
            .map(|import| import.path.dotted())
            .collect::<Vec<_>>(),
        ["std.cosmology", "std.second"]
    );
    assert!(
        matches!(&assumption.kind, ItemKind::Assumption { statement: Some(s), .. } if s.value == "Gaussian \"errors\"")
    );
    assert!(matches!(&artifact.kind, ItemKind::Artifact { pins, .. } if
        matches!(&pins[0].node, Pin::From(s) if s.value == "data/sample.table.json") &&
        matches!(&pins[1].node, Pin::Axes(p) if p.len()==1 && p[0].dotted() == "data_axis") &&
        pins[2].node == Pin::Rows(2) &&
        matches!(&pins[3].node, Pin::Includes(p) if p.len() == 2)
    ));
    assert!(matches!(&axes.kind, ItemKind::Artifact { pins, .. } if
        matches!(&pins[0].node, Pin::From(s) if s.value == "data/sample.axes.json")));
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
        matches!(&stages[0].node, Stage::Conditioned { valid_when: None, .. })
        && matches!(&stages[1].node, Stage::Supersedes { target, unless } if target.dotted() == "flux" && unless.len() == 2))
    );
    assert!(
        matches!(&prediction.kind, ItemKind::Observable { layer: Layer::Prediction, stages, .. } if
        matches!(&stages[0].node, Stage::DerivedFrom(_)))
    );
    assert!(matches!(&def.kind, ItemKind::Def(def) if def.params.is_empty() && def.ty.is_none()));
    assert!(
        matches!(&typed_def.kind, ItemKind::Def(def) if def.params.len() == 2 && def.ty.is_some())
    );
    assert!(
        matches!(&role.kind, ItemKind::Role { name, ty: Type::Unit(_), doc: Some(doc), .. } if
        name.dotted() == "astro.flux" && doc.value == "Calibrated \"flux\"")
    );
    assert!(
        matches!(&bare_role.kind, ItemKind::Role { ty: Type::Named { name, .. }, doc: None, .. } if
        name.text == "Dimensionless")
    );
    assert!(
        matches!(&prediction.kind, ItemKind::Observable { ty: Type::Named { args, .. }, .. } if
        matches!(&args[..], [TypeArg::Name(role)] if role.dotted() == "astro.flux"))
    );
    assert!(
        matches!(&theory.kind, ItemKind::Theory { extends: None, members, .. } if
        matches!(&members[0].node, Member::Param { param: Param { bounds: Some((lo, hi)), .. }, .. }
            if dump_expr(lo) == "(qty 1 km/s)" && dump_expr(hi) == "(qty 9 km/s)") &&
        matches!(members[1].node, Member::Assume(_)) &&
        matches!(members[2].node, Member::Def { .. }))
    );
    assert!(
        matches!(&child.kind, ItemKind::Theory { extends: Some(parent), members, .. } if
        parent.dotted() == "physics" &&
        matches!(&members[0].node, Member::Param { param: Param { bounds: None, .. }, .. }) &&
        matches!(members[1].node, Member::Def { .. }))
    );
    assert!(
        matches!(&bridge.kind, ItemKind::Predict { targets, grants: Some(grants), arms, .. } if
        targets.len() == 2 && targets[1].dotted() == "astro.bias" && grants.node.len() == 2 &&
        arms[0].label.dotted() == "astro.flux" && arms[0].binders.len() == 2 &&
        arms[1].label.dotted() == "astro.bias" && arms[1].leaf() == "bias" && arms[1].binders.is_empty())
    );
    // `=> body` is the single arm of the sole target role, with no binders.
    assert!(
        matches!(&shorthand.kind, ItemKind::Predict { targets, grants: None, arms, .. } if
        matches!(&arms[..], [arm] if arm.label.dotted() == targets[0].dotted() && arm.binders.is_empty()))
    );
    assert!(
        matches!(&reduction.kind, ItemKind::Rule { inputs, targets, grants: Some(_), arms, .. } if
        inputs.len() == 1 && inputs[0].dotted() == "astro.flux" && targets.len() == 1 &&
        matches!(&arms[..], [arm] if arm.label.dotted() == "astro.bias" && arm.binders.is_empty()))
    );
    assert!(
        matches!(&mapping.kind, ItemKind::Rule { inputs, targets, grants: None, arms, .. } if
        inputs.len() == 2 && targets.len() == 2 && arms[0].binders.len() == 1 && arms[1].leaf() == "bias")
    );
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
        matches!(&claim.kind, ItemKind::Claim { goal: Some(Goal::Relation { verb: Verb::Supports, .. }), judges, method: Some(method), .. } if
        judges.len() == 5 && method.arg.is_none())
    );
    assert!(
        matches!(&conflict.kind, ItemKind::Claim { goal: Some(Goal::Relation { verb: Verb::Conflicts, .. }), method: Some(method), .. } if
        matches!(&method.arg, Some(MethodArg::Str(s)) if s.value == "external note"))
    );
    assert!(
        matches!(&compare.kind, ItemKind::Compare { observed, method: Some(method), .. } if observed.len() == 2 && method.arg.is_none())
    );
    assert!(matches!(&scope.kind, ItemKind::Scope { entries, .. } if entries.len() == 3));

    let canonical = format(&parsed.module, &file);
    assert!(canonical.contains("import std.cosmology -- import note\n"));
    assert!(canonical.contains("artifact data: Vector[data.axes, km/s] -- artifact header\n"));
    assert!(canonical.contains("  | first => 1 kpc, 2 km/s -- row note\n"));
    assert!(canonical.contains(
        "role astro.flux: mag \"Calibrated \\\"flux\\\"\" -- role note\n\nrole astro.bias\n"
    ));
    assert!(canonical.contains("prediction baseline: astro.flux {\n  derived from template\n}\n"));
    assert!(
        canonical.contains("  supersedes flux when not ontology.background, stat.gaussian\n}\n")
    );
    assert!(canonical.contains(
        "theory physics {\n  param v in [1, 9] km/s\n  assume regime.newtonian\n  def travel"
    ));
    assert!(canonical.contains(
        "theory fast_physics extends physics { -- child note\n  param boost\n  override def travel"
    ));
    assert!(canonical.contains(
        "  predict response assuming regime.newtonian, stat.gaussian { -- bridge header\n    astro.flux(x, t) = travel(t)\n    astro.bias = 0\n  }\n"
    ));
    assert!(canonical.contains("  predict astro.bias = 0 -- shorthand\n"));
    assert!(canonical.contains(
        "rule bias_of_flux: (astro.flux) -> astro.bias\n  grants stat.gaussian\n  = flux / 1 mag\n"
    ));
    assert!(canonical.contains(
        "rule both: (astro.flux, astro.bias) -> astro.flux, astro.bias\n  {\n    astro.flux(x) = flux(x) + bias\n    astro.bias = bias\n  }\n"
    ));
    assert!(canonical.contains("  -- Stage preamble.\n  value data[\"flux\"] -- raw column\n"));
    assert!(canonical.contains("forall r in (0, inf], exists s in family.stable"));
    assert!(canonical.contains("  by exact_rational\n"));
    assert!(canonical.ends_with("-- Final note.\n"));

    let canonical_file = SourceFile::new("canonical.plumb", &canonical);
    let reparsed = parse_valid(&canonical_file);
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert_eq!(format(&reparsed.module, &canonical_file), canonical);
}

const LADDER: &str = r#"
import std.statistics
import   std.cosmology.flrw ( E_flat,I_flat  as comoving_integral ) -- selective
assumption calibration.gaia_dr3_zp : CalibrationAndInstrument
convention c_si : m/s = 299792458 m/s "SI 2019 exact definition"
convention parsec_ratio : Dimensionless = 1
role cepheid.mag_w : mag
measurement mag_w : cepheid.mag_w as mag {
  value 10 mag
  bounded local : abs(delta) <= 0.01 mag along ones
  shared gaia_zp along ones
}
bounded gaia_zp : abs(delta) ≤ 0.015 mag
  assuming calibration.gaia_dr3_zp
bounded free_ruler : abs(delta) <= inf
compare ladder : mag_w ~ mag_w
  at H0 in [60 km/s/Mpc, 80 km/s/Mpc], Omega_m = 0.3
  by gaussian_ldlt
"#;

#[test]
fn conventions_top_level_bounds_selective_imports_and_interval_boxes_round_trip() {
    let file = SourceFile::new("ladder.plumb", LADDER);
    let parsed = parse_valid(&file);
    let [plain, selective] = &parsed.module.imports[..] else {
        panic!("expected two imports: {}", dump(&parsed.module));
    };
    assert!(plain.items.is_empty());
    assert_eq!(selective.path.dotted(), "std.cosmology.flrw");
    assert_eq!(
        selective
            .items
            .iter()
            .map(|item| (item.name.text.as_str(), item.local_name().text.as_str()))
            .collect::<Vec<_>>(),
        [("E_flat", "E_flat"), ("I_flat", "comoving_integral")]
    );
    let [
        _,
        convention,
        dimensionless,
        _,
        measurement,
        gaia,
        free,
        compare,
    ] = &parsed.module.items[..]
    else {
        panic!("unexpected declarations: {}", dump(&parsed.module));
    };
    assert!(
        matches!(&convention.kind, ItemKind::Convention { name, value, authority: Some(a), .. }
            if name.text == "c_si" && dump_expr(value) == "(qty 299792458 m/s)" && a.value == "SI 2019 exact definition")
    );
    assert!(matches!(
        &dimensionless.kind,
        ItemKind::Convention {
            authority: None,
            ..
        }
    ));
    assert!(
        matches!(&measurement.kind, ItemKind::Observable { stages, .. } if matches!(&stages[..],
            [_, Spanned { node: Stage::Bounded { .. }, .. }, Spanned { node: Stage::Shared { nuisance, .. }, .. }]
            if nuisance.dotted() == "gaia_zp"))
    );
    assert!(
        matches!(&gaia.kind, ItemKind::Bounded { name, bound, assuming }
            if name.text == "gaia_zp"
                && dump_expr(bound) == "(chain (call abs delta) <= (qty 0.015 mag))"
                && assuming[0].dotted() == "calibration.gaia_dr3_zp")
    );
    assert!(matches!(&free.kind, ItemKind::Bounded { assuming, .. } if assuming.is_empty()));
    let ItemKind::Compare { judges, .. } = &compare.kind else {
        panic!("expected compare");
    };
    let Judge::At(bindings) = &judges[0].node else {
        panic!("expected at");
    };
    assert!(matches!(&bindings[..], [
        Binding { value: BindingValue::Interval { lo, hi }, .. },
        Binding { value: BindingValue::Exact(_), .. },
    ] if dump_expr(lo) == "(qty 60 km/s/Mpc)" && dump_expr(hi) == "(qty 80 km/s/Mpc)"));

    let dumped = dump(&parsed.module);
    assert!(
        dumped.contains("(import std.cosmology.flrw (items E_flat (as I_flat comoving_integral)))")
    );
    assert!(dumped.contains("(in H0 (qty 60 km/s/Mpc) (qty 80 km/s/Mpc)) (= Omega_m 0.3)"));

    let canonical = format(&parsed.module, &file);
    assert!(canonical.contains(
        "import std.cosmology.flrw (E_flat, I_flat as comoving_integral) -- selective
"
    ));
    assert!(
        canonical.contains("convention c_si: m/s = 299792458 m/s \"SI 2019 exact definition\"\n")
    );
    assert!(
        canonical.contains(
            "bounded gaia_zp: abs(delta) <= 0.015 mag assuming calibration.gaia_dr3_zp\n"
        )
    );
    assert!(canonical.contains("  at H0 in [60, 80] km/s/Mpc, Omega_m = 0.3\n"));
    let canonical_file = SourceFile::new("canonical.plumb", &canonical);
    let reparsed = parse_valid(&canonical_file);
    assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    assert_eq!(format(&reparsed.module, &canonical_file), canonical);

    let report = check(&[file], &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.ir_sha256.len(), 64);
}

#[test]
fn top_level_bounded_systematics_stay_out_of_covariances() {
    let typed = |source: &str| {
        let file = SourceFile::new("bounded.plumb", source);
        check(&[file], &MemoryStore::default())
            .diagnostics
            .into_iter()
            .map(|diagnostic| diagnostic.code)
            .collect::<Vec<_>>()
    };
    let header = "bounded zp : abs(delta) <= 0.02 mag\nrole r : mag\nmeasurement m : r as mag {\n  value 1 mag\n";
    assert!(typed(&format!("{header}  shared zp along ones\n}}")).is_empty());
    assert_eq!(
        typed(&format!("{header}  noise gaussian(sigma = zp)\n}}")),
        [Code::BoundedInCovariance]
    );
    assert_eq!(
        typed(&format!(
            "{header}  shared zp along ones\n  shared zp along ones\n}}"
        )),
        [Code::NuisanceDoubleCounted]
    );
    assert_eq!(
        typed(&format!("{header}  shared absent along ones\n}}")),
        [Code::UnresolvedName]
    );
    assert_eq!(
        typed("convention v : km/s = 3 s\n"),
        [Code::DimensionMismatch]
    );
}

#[test]
fn witness_bindings_reject_interval_boxes() {
    let file = SourceFile::new(
        "witness.plumb",
        "claim c : 1 == 1\n  witness x in [0, 1]\n  by exact_witness\n",
    );
    let parsed = parse(&file);
    assert_eq!(parsed.diagnostics[0].code, Code::UnexpectedToken);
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
        "  -- head\n\ndef f = (\n  1 + -- inside\n  2) -- trailing\n-- end",
    );
    let parsed = parse_valid(&file);
    let canonical = format(&parsed.module, &file);
    assert_eq!(
        canonical,
        "-- head\ndef f =\n    1 -- inside\n        + 2 -- trailing\n-- end\n"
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
        "measurement m: Scalar {\n  noise gaussian(sigma = 1) -- note\n  assuming stat.gaussian\n}\n",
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
        "claim theorem: 1 + 1 == 2 by exact_rational",
    );
    let two = SourceFile::with_id(
        FileId(2),
        "two.plumb",
        "claim other: 2 * 2 == 4 by exact_rational",
    );
    let report = check(&[one, two], &store);
    assert!(report.diagnostics.is_empty());
    assert_eq!(report.coverage.total_obligations, 2);
    assert_eq!(report.findings["other"].obligation_id, "other");
    assert_eq!(report.findings["theorem"].obligation_id, "theorem");
}

#[test]
fn checker_rejects_duplicate_claim_and_compare_names() {
    let claim = "claim repeated: 1 == 1 by exact_rational";
    let compare = "compare repeated: obs ~ model by gaussian_ldlt";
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
    let valid = SourceFile::with_id(FileId(10), "valid.plumb", "claim kept: a == b by method");
    let bad = SourceFile::with_id(
        FileId(11),
        "bad.plumb",
        "claim invalid: 3 unknown == 2 by method",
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
fn unit_hash_preserves_summed_powers_and_exact_cancellation() {
    let digest = |unit: &str| {
        let file = SourceFile::new("role.plumb", format!("role spec.x : {unit}"));
        let report = check(&[file], &MemoryStore::default());
        assert!(report.diagnostics.is_empty());
        assert_eq!(report.ir_sha256.len(), 64);
        report.ir_sha256
    };
    assert_ne!(digest("m^127*m"), digest("m^127"));
    assert_eq!(digest("m^127*m/m"), digest("m^127"));
    assert_ne!(digest("m^-128/m"), digest("m^-128"));
    assert_eq!(digest("m^-128/m*m"), digest("m^-128"));
}

#[test]
fn checker_digest_is_stable_for_layout_and_changes_for_semantics() {
    let file = SourceFile::with_id(
        FileId(7),
        "original.plumb",
        "def m = 1.000\nclaim witness_value : m == 1e0 by exact_rational",
    );
    let canonical = format(&parse_valid(&file).module, &file);
    let equivalent = SourceFile::with_id(
        FileId(99),
        "other.plumb",
        format!("-- Comments and file IDs are absent from IR.\n{canonical}"),
    );
    let edit = SourceFile::new("edit.plumb", canonical.replace("def m = 1", "def m = 2"));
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

#[test]
fn grouped_declarations_predictions_and_scalar_readings_round_trip() {
    let source = r#"roles lab {
  length : m "Measured length"
  ratio
}
assumptions RegimeApproximation { regime.linear "Linear response" }
theory T {
  param H in [60, 80] km/s/Mpc
  param omega in [0.1, 0.5]
  param scale
  def square(x) = x^2
  predict assuming regime.linear {
    lab.length(z) = 2 m * z
    lab.ratio(z) = length(z) / (2 m)
  }
}
def outside = 1e-5
measurement obs : lab.length = 1 + 2 +- 1/2 m
"#;
    let file = SourceFile::new("groups.plumb", source);
    let module = parse_valid(&file).module;
    let formatted = format(&module, &file);
    for part in [
        "roles lab {",
        "assumptions RegimeApproximation {",
        "predict assuming regime.linear {",
        "lab.length(z)",
        "square(x) = x^2",
        "def outside = 1e-5",
        "1 + 2 +- 1 / 2 m",
    ] {
        assert!(formatted.contains(part), "{formatted}");
    }
    let round_trip = SourceFile::new("canonical.plumb", &formatted);
    let again = parse_valid(&round_trip).module;
    assert_eq!(format(&again, &round_trip), formatted);
    assert_eq!(dump(&module), dump(&again));
    let expanded = source
        .replace("H in [60, 80] km/s/Mpc", "H : km/s/Mpc in [60, 80]")
        .replace(
            "= 1 + 2 +- 1/2 m",
            "{ value (1 + 2) * (1 m) noise gaussian(sigma = (1/2) * (1 m)) }",
        );
    let explicit = parse_valid(&SourceFile::new("expanded.plumb", expanded));
    assert_eq!(dump(&module), dump(&explicit.module));
}

#[test]
fn retired_declaration_and_proof_spellings_are_rejected() {
    for source in [
        "def f := 1",
        "def f(x : m)(y : m) = x + y",
        "claim c : 1 == 1 := by exact_rational",
        "claim c : 1 == 1 expect blocked missing_asset by obs by exact_rational",
        "bridge old : T -> lab.mass => x",
        "reduction old : (lab.a) -> lab.b => a",
        "theory T\n  param x : m",
        "theory T { grants regime.linear }",
        "theory T { x }",
        "theory T { x : m }",
        "theory T { x in [1, 2] m }",
        "theory T { x from class.drag_horizon(1) }",
        "theory T { param x y in [0, 1] }",
        "mixin M { x in [0, 1] }",
        "variant T of Base { free x in [0, 1] }",
        "theory T extends Base without regime.linear {}",
        "theory T extends Base { free x in [0, 1] }",
        "theory T extends Base { swap def x = 1 }",
        "theory T extends Base { swap predict lab.x = 1 }",
        "theory T extends Base { override assume regime.linear }",
        "theory T extends Base { override relax regime.linear }",
        "theory T extends Base { override include component }",
        "mixin M { override param x }",
        "mixin M { override def x = 1 }",
        "mixin M { override predict lab.x = 1 }",
        "mixin M { relax regime.linear }",
        "measurement old : Scalar[lab.mass] { value 1 }",
        "measurement old : lab.mass\n  value 1",
        "scope s { obligation c }",
        "scope s\n  check c",
        "assumption math.p : MathematicalPremise\n  states 1 == 1\n  discharged by c",
        "claim c discharges math.p, math.q by exact_rational",
        "claim c by exact_rational",
    ] {
        let parsed = parse(&SourceFile::new("old.plumb", source));
        assert!(!parsed.diagnostics.is_empty(), "{source}");
    }
}

#[test]
fn replacement_budget_round_trips_and_requires_a_fixed_chi2_cut() {
    let source = "scope frozen { check probe: summary accept chi2 <= 4 when raw_a, raw_b accept chi2 < 9 after upstream }";
    let file = SourceFile::new("scope.plumb", source);
    let parsed = parse_valid(&file);
    let formatted = SourceFile::new("formatted.plumb", format(&parsed.module, &file));
    assert_eq!(dump(&parse_valid(&formatted).module), dump(&parsed.module));
    for cut in [
        "p_value > 0.05",
        "chi2 <= 3 m",
        "chi2 <= -1",
        "other.chi2 <= 9",
    ] {
        let invalid = SourceFile::new("scope.plumb", source.replace("chi2 < 9", cut));
        assert!(
            parse(&invalid)
                .diagnostics
                .iter()
                .any(|d| d.code == Code::InvalidSupersession),
            "{cut}"
        );
    }
}

#[test]
fn point_binding_and_scope_permission_survive_formatting() {
    let file = SourceFile::new(
        "point.plumb",
        r#"
theory example {
  param r: Mpc from class.drag_horizon(0.67, 0.022, 0.12, 2.03, 1, 0.01 Mpc)
}
scope diagnostic { backend class
 backend class_ede }
"#,
    );
    let canonical = format(&parse_valid(&file).module, &file);
    assert!(canonical.contains("from class.drag_horizon("));
    assert!(canonical.contains("backend class"));
    let formatted = SourceFile::new("point.plumb", canonical.clone());
    assert_eq!(
        format(&parse_valid(&formatted).module, &formatted),
        canonical
    );
}

#[test]
fn compare_at_trailing_unit_boxes_round_trip_and_reject_duplicate_units() {
    let trailing = r#"
role sn.mag : mag
measurement m_b : sn.mag = -19.3 +- 0.1 mag
theory lamp {
  param M_B in [-19.6, -19.1] mag
  predict sn.mag = M_B
}
compare check_trailing : m_b ~ lamp
  at M_B in [-19.6, -19.1] mag
  accept chi2 <= 4
  by consistency_graph
"#;
    let per_endpoint = trailing.replace(
        "at M_B in [-19.6, -19.1] mag",
        "at M_B in [-19.6 mag, -19.1 mag]",
    );
    let f1 = SourceFile::new("trailing.plumb", trailing);
    let f2 = SourceFile::new("per_endpoint.plumb", &per_endpoint);
    let p1 = parse_valid(&f1);
    let p2 = parse_valid(&f2);
    assert_eq!(dump(&p1.module), dump(&p2.module));
    let fmt1 = format(&p1.module, &f1);
    let fmt2 = format(&p2.module, &f2);
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("  at M_B in [-19.6, -19.1] mag\n"));
    let reparsed = parse_valid(&SourceFile::new("fmt.plumb", &fmt1));
    assert_eq!(dump(&p1.module), dump(&reparsed.module));

    for bad in [
        "at M_B in [-19.6 mag, -19.1 mag] mag",
        "at M_B in [-19.6 mag, -19.1] mag",
        "at M_B in [-19.6, -19.1 mag] mag",
    ] {
        let src = trailing.replace("at M_B in [-19.6, -19.1] mag", bad);
        let parsed = parse(&SourceFile::new("dup.plumb", &src));
        assert!(
            parsed
                .diagnostics
                .iter()
                .any(|d| d.code == Code::UnexpectedToken),
            "expected duplicate-unit diagnostic for `{bad}`, got {:?}",
            parsed.diagnostics
        );
    }
}

#[test]
fn a_claim_without_a_proposition_round_trips() {
    let file = SourceFile::new(
        "restate.plumb",
        "claim c   discharges  math.p\n expect conditional_result\n  by exact_rational\nclaim d: 1 == 1 discharges math.q, math.r by exact_rational\n",
    );
    let parsed = parse_valid(&file);
    let canonical = format(&parsed.module, &file);
    assert!(
        canonical.contains(
            "claim c discharges math.p\n  expect conditional_result\n  by exact_rational\n"
        ),
        "{canonical}"
    );
    assert!(
        canonical.contains("claim d: 1 == 1\n  discharges math.q, math.r\n  by exact_rational"),
        "{canonical}"
    );
    let formatted = SourceFile::new("restate.plumb", canonical.clone());
    let reparsed = parse_valid(&formatted);
    assert_eq!(dump(&reparsed.module), dump(&parsed.module));
    assert_eq!(format(&reparsed.module, &formatted), canonical);
}

#[test]
fn formatter_keeps_comments_on_each_discharging_claim_clause() {
    for source in [
        "-- before\nclaim c: 1 == 1 -- goal\n  -- above assuming\n  assuming math.r -- on assuming\n  -- above discharges\n  discharges math.p, math.q -- on discharges\n  -- above expect\n  expect conditional_result -- on expect\n  by exact_rational -- on by\n",
        "claim c: 1 == 1 -- goal\n  -- above discharges\n  discharges math.p -- on discharges\n  -- above assuming\n  assuming math.r -- on assuming\n  by exact_rational -- on by\n",
    ] {
        let file = SourceFile::new("comments.plumb", source);
        let formatted = format(&parse_valid(&file).module, &file);
        assert_eq!(formatted, source);
    }
}

#[test]
fn discharges_may_follow_any_claim_clause_and_keeps_its_place() {
    for (source, canonical) in [
        (
            "claim c: 1 == 1 assuming math.r discharges math.p, math.q expect conditional_result by exact_rational",
            "claim c: 1 == 1\n  assuming math.r\n  discharges math.p, math.q\n  expect conditional_result\n  by exact_rational\n",
        ),
        (
            "claim c: 1 == 1\n  assuming math.r\n  expect conditional_result discharges math.p, math.q\n  by exact_rational",
            "claim c: 1 == 1\n  assuming math.r\n  expect conditional_result\n  discharges math.p, math.q\n  by exact_rational\n",
        ),
        (
            "claim c: 1 == 1 discharges math.p, math.q assuming math.r expect conditional_result by exact_rational",
            "claim c: 1 == 1\n  discharges math.p, math.q\n  assuming math.r\n  expect conditional_result\n  by exact_rational\n",
        ),
    ] {
        let file = SourceFile::new("order.plumb", source);
        let parsed = parse_valid(&file);
        let ItemKind::Claim {
            discharges, judges, ..
        } = &parsed.module.items[0].kind
        else {
            panic!("{source}");
        };
        assert_eq!(discharges.len(), 2, "{source}");
        assert!(
            judges
                .iter()
                .any(|j| matches!(&j.node, Judge::Expect { detail: None, .. })),
            "{source}"
        );
        let formatted = format(&parsed.module, &file);
        assert_eq!(formatted, canonical, "{source}");
        let again = SourceFile::new("order.plumb", formatted.clone());
        assert_eq!(format(&parse_valid(&again).module, &again), formatted);
    }
    for (source, message) in [
        (
            "claim c: 1 == 1 discharges math.p assuming math.r discharges math.q by exact_rational",
            "duplicate `discharges` clause",
        ),
        (
            "claim c discharges math.p assuming math.r discharges math.q by exact_rational",
            "exactly one premise",
        ),
        (
            "compare c: a ~ t discharges math.p by gaussian_ldlt",
            "only a claim discharges premises",
        ),
    ] {
        let diagnostics = parse(&SourceFile::new("bad.plumb", source)).diagnostics;
        assert!(
            diagnostics.iter().any(|d| d.message.contains(message)),
            "{source}: {diagnostics:?}"
        );
    }
}
