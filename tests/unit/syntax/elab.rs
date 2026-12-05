mod tests {
    use plumb::check::ArtifactStore;
    use plumb::check::MemoryStore;
    use plumb::syntax::ast::ExprKind;
    use plumb::syntax::ast::UnOp;
    use plumb::syntax::diag::Code;
    use plumb::syntax::diag::Diagnostic;
    use plumb::syntax::diag::Severity;
    use plumb::syntax::elab::*;
    use plumb::syntax::ir::Dim;
    use plumb::syntax::ir::DimRatVec;
    use plumb::syntax::ir::ElaboratedProgram;
    use plumb::syntax::ir::ExpectedDisposition;
    use plumb::syntax::ir::LoadedArtifact;
    use plumb::syntax::ir::ObservableShape;
    use plumb::syntax::parser::parse;
    use plumb::syntax::span::SourceFile;

    const DATA: &[(&str, &[u8])] = &[
        (
            "data/desi_bao.axes.json",
            include_bytes!("../../../examples/data/desi_bao.axes.json"),
        ),
        (
            "data/desi_bao.cov.json",
            include_bytes!("../../../examples/data/desi_bao.cov.json"),
        ),
        (
            "data/desi_bao.table.json",
            include_bytes!("../../../examples/data/desi_bao.table.json"),
        ),
        (
            "data/desi_bao.template.json",
            include_bytes!("../../../examples/data/desi_bao.template.json"),
        ),
        (
            "data/ngc3198.axes.json",
            include_bytes!("../../../examples/data/ngc3198.axes.json"),
        ),
        (
            "data/ngc3198.table.json",
            include_bytes!("../../../examples/data/ngc3198.table.json"),
        ),
        (
            "data/sn.axes.json",
            include_bytes!("../../../examples/data/sn.axes.json"),
        ),
        (
            "data/sn.cov_stat.json",
            include_bytes!("../../../examples/data/sn.cov_stat.json"),
        ),
        (
            "data/sn.table.json",
            include_bytes!("../../../examples/data/sn.table.json"),
        ),
    ];

    const EXAMPLES: &[(&str, &str)] = &[
        (
            "desi_bao",
            include_str!("../../../examples/cosmology/desi_bao.plumb"),
        ),
        (
            "joint_mean",
            include_str!("../../../examples/cosmology/joint_mean.plumb"),
        ),
        (
            "rotation_curve",
            include_str!("../../../examples/cosmology/rotation_curve.plumb"),
        ),
        (
            "sn_photometry",
            include_str!("../../../examples/cosmology/sn_photometry.plumb"),
        ),
        (
            "black_hole_entropy",
            include_str!("../../../examples/gravity/black_hole_entropy.plumb"),
        ),
        (
            "lorentz_violation",
            include_str!("../../../examples/gravity/lorentz_violation.plumb"),
        ),
        (
            "static_support",
            include_str!("../../../examples/gravity/static_support.plumb"),
        ),
        (
            "anomaly_cancellation",
            include_str!("../../../examples/particle/anomaly_cancellation.plumb"),
        ),
        (
            "muon_g2",
            include_str!("../../../examples/particle/muon_g2.plumb"),
        ),
        (
            "two_higgs_doublet",
            include_str!("../../../examples/particle/two_higgs_doublet.plumb"),
        ),
        (
            "bell_chsh",
            include_str!("../../../examples/quantum/bell_chsh.plumb"),
        ),
        (
            "lamb_shift",
            include_str!("../../../examples/quantum/lamb_shift.plumb"),
        ),
    ];

    const UI_FIXTURES: &[&str] = &[
        include_str!("../../../tests/ui/typed/p0207_method_goal_mismatch.plumb"),
        include_str!("../../../tests/ui/typed/p0301_dimension_mismatch.plumb"),
        include_str!("../../../tests/ui/typed/p0312_bounded_in_covariance.plumb"),
        include_str!("../../../tests/ui/typed/p0315_nuisance_double_counted.plumb"),
        include_str!("../../../tests/ui/typed/p0321_prediction_without_lineage.plumb"),
        include_str!("../../../tests/ui/typed/p0322_ontology_in_measurement.plumb"),
        include_str!("../../../tests/ui/typed/p0323_invalid_supersession.plumb"),
    ];

    fn example(name: &str) -> &'static str {
        EXAMPLES
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, text)| *text)
            .expect("unknown example")
    }

    fn store() -> MemoryStore {
        let mut store = MemoryStore::default();
        for (path, bytes) in DATA {
            store.insert_path(*path, sha256_hex(bytes), bytes.to_vec());
        }
        store
    }

    fn pinned_without_bytes_store() -> MemoryStore {
        let mut store = MemoryStore::default();
        for (path, bytes) in DATA {
            store.pin_path(*path, sha256_hex(bytes));
        }
        store
    }

    struct Run {
        text: String,
        program: ElaboratedProgram,
        diags: Vec<Diagnostic>,
    }

    impl Run {
        fn errors(&self) -> Vec<&Diagnostic> {
            self.diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .collect()
        }

        fn assert_clean(&self) {
            assert!(
                self.diags.is_empty(),
                "unexpected diagnostics: {:#?}",
                self.diags
            );
        }

        fn code_at(&self, code: Code, anchor: &str) -> &Diagnostic {
            self.diags
                .iter()
                .find(|d| {
                    d.code == code
                        && &self.text[d.primary.span.start as usize..d.primary.span.end as usize]
                            == anchor
                })
                .unwrap_or_else(|| panic!("no {code:?} on `{anchor}` in {:#?}", self.diags))
        }

        fn has(&self, code: Code) -> bool {
            self.diags.iter().any(|d| d.code == code)
        }
    }

    fn run_with(text: &str, store: &MemoryStore) -> Run {
        let file = SourceFile::new("test.plumb", text.to_string());
        let parsed = parse(&file);
        assert!(
            parsed.diagnostics.is_empty(),
            "parse diagnostics: {:#?}",
            parsed.diagnostics
        );
        let (resolved, resolve_diags) = plumb::syntax::resolve::resolve_modules(&[parsed.module]);
        assert!(
            resolve_diags.is_empty(),
            "resolve diagnostics: {resolve_diags:#?}"
        );
        let (program, diags) = elaborate(resolved, &[file], store);
        Run {
            text: text.to_string(),
            program,
            diags,
        }
    }

    fn run(text: &str) -> Run {
        run_with(text, &store())
    }

    #[test]
    fn artifact_fold_columns_keep_their_declared_dimensions() {
        let source = |body: &str| {
            format!(
                "artifact axes_data : Axes\n  from \"data/desi_bao.axes.json\"\n\nartifact data : Table[m]\n  from \"data/desi_bao.table.json\"\n  axes axes_data\n\nclaim c : {body}\n  by exact_rational\n"
            )
        };
        for body in [
            "sum(r in data, r[\"value\"]) == 1 m",
            "prod(r in data, r[\"value\"] / (1 m)) == 1",
            "sum(r in data, sum(s in data, r[\"value\"] + s[\"value\"])) == 1 m",
        ] {
            run(&source(body)).assert_clean();
        }
        for body in [
            "sum(r in data, r[\"value\"]) == 1 s",
            "sum(r in data, r[\"value\"] + 1 s) == 1 m",
            "prod(r in data, r[\"value\"]) == 1",
            "sum(r in data, r[\"missing\"]) == 1",
        ] {
            let result = run(&source(body));
            assert!(
                result.has(Code::DimensionMismatch),
                "{body}\n{:#?}",
                result.diags
            );
        }
        let bare = source("sum(r in data, r[\"value\"]) == 1").replace("Table[m]", "Table");
        assert!(run(&bare).has(Code::DimensionMismatch));
        let unknown = source("sum(r in data, prod(s in literal, 1 m)) == 1 s")
            .replace("claim c", "table literal(v)\n  | one => 1\n\nclaim c");
        assert!(run(&unknown).has(Code::DimensionMismatch));
    }

    fn replace(text: &str, from: &str, to: &str) -> String {
        assert!(text.contains(from), "`{from}` not in source");
        text.replacen(from, to, 1)
    }

    const RULE_VALIDITY: &str = "role demo.elapsed: s
role demo.result: Dimensionless
rule response: (demo.elapsed) -> demo.result
  valid when elapsed >= -1 s
  valid when 2 s > elapsed
  = elapsed / 1 s
";

    #[test]
    fn rule_validity_checks_input_bounds_and_units() {
        run(RULE_VALIDITY).assert_clean();
        for bound in ["elapsed > 0", "elapsed > 0 m"] {
            assert!(
                run(&RULE_VALIDITY.replace("elapsed >= -1 s", bound)).has(Code::DimensionMismatch)
            );
        }
        for predicate in [
            "elapsed",
            "elapsed / 1 s > 0",
            "0 s < elapsed < 2 s",
            "abs(elapsed) > 0 s",
            "mod(elapsed, 1) == 0",
            "mod(elapsed, elapsed) == 0",
        ] {
            assert!(
                run(&RULE_VALIDITY.replace("elapsed >= -1 s", predicate)).has(Code::RoleMismatch)
            );
        }
        let constant = format!(
            "convention offset: s = 0 s\n{}",
            RULE_VALIDITY.replace("elapsed >= -1 s", "offset > 0 s")
        );
        assert!(run(&constant).has(Code::RoleMismatch));
    }

    #[test]
    fn rule_validity_normalizes_comparison_direction() {
        use plumb::syntax::ast::CmpOp;
        for (spelling, direct, reversed) in [
            ("==", CmpOp::Eq, CmpOp::Eq),
            ("!=", CmpOp::Ne, CmpOp::Ne),
            ("<", CmpOp::Lt, CmpOp::Gt),
            ("<=", CmpOp::Le, CmpOp::Ge),
            (">", CmpOp::Gt, CmpOp::Lt),
            (">=", CmpOp::Ge, CmpOp::Le),
        ] {
            for (predicate, expected) in [
                (format!("elapsed {spelling} -1 s"), direct),
                (format!("-1 s {spelling} elapsed"), reversed),
            ] {
                let result = run(&RULE_VALIDITY.replace("elapsed >= -1 s", &predicate));
                result.assert_clean();
                let expr = &result.program.resolved.reductions["response"].valid_when[0];
                let bound = expr.rule_input_bound().unwrap();
                assert_eq!(bound.role, "demo.elapsed");
                assert_eq!(bound.op, expected);
                assert!(matches!(
                    bound.limit.kind,
                    ExprKind::Unary { op: UnOp::Neg, .. }
                ));
            }
        }
    }

    #[test]
    fn rule_validity_enters_canonical_ir_hash() {
        let base = run(RULE_VALIDITY);
        let changed = run(&RULE_VALIDITY.replace("-1 s", "-2 s"));
        assert_ne!(base.program.ir_sha256, changed.program.ir_sha256);
        assert!(base.program.canonical_items["reduction:response"].contains("valid_when"));
    }

    #[test]
    fn every_example_elaborates_cleanly() {
        for (name, text) in EXAMPLES {
            let r = run(text);
            assert!(r.diags.is_empty(), "{name}: {:#?}", r.diags);
            assert_eq!(r.program.ir_sha256.len(), 64, "{name}");
            for loaded in r.program.artifacts.values() {
                assert!(
                    matches!(
                        loaded,
                        LoadedArtifact::Axes(..)
                            | LoadedArtifact::Table(..)
                            | LoadedArtifact::Matrix(..)
                    ),
                    "{name}: {loaded:?}"
                );
            }
        }
    }

    #[test]
    fn ui_fixtures_report_their_code_on_their_anchor() {
        for text in UI_FIXTURES {
            let header = text.lines().next().unwrap();
            let spec = header.strip_prefix("-- expect: ").unwrap();
            let (code, anchor) = spec.split_once(' ').unwrap();
            let (anchor, nth) = match anchor.split_once('#') {
                Some((a, n)) => (a, n.parse::<usize>().unwrap()),
                None => (anchor, 1),
            };
            let body = &text[header.len()..];
            let start = header.len()
                + body
                    .match_indices(anchor)
                    .nth(nth - 1)
                    .map(|(i, _)| i)
                    .unwrap();
            let end = start + anchor.len();
            let r = run(text);
            assert!(
                r.diags.iter().any(|d| d.code.as_str() == code
                    && (d.primary.span.start as usize) < end
                    && start < d.primary.span.end as usize),
                "expected {code} on `{anchor}`: {:#?}",
                r.diags
            );
        }
    }

    #[test]
    fn supersession_names_a_conditioned_observation_and_its_requirement() {
        let base = r#"
assumption ontology.early : PhysicalOntology
role sound : Dimensionless
role deep : Dimensionless
inference summary : sound = 1 +- 1 {
  conditioned on early_fit requires ontology.early
}
measurement raw : deep = 1 +- 1 {}
measurement vector : deep = 1 +- 1 {
  supersedes_for summary when not ontology.early
}
"#;
        assert!(
            !run(base).has(Code::InvalidSupersession),
            "{:#?}",
            run(base).diags
        );
        // Superseding itself, and naming a requirement the replaced observation does not carry.
        for target in ["vector", "raw"] {
            let r = run(&base.replace(
                "supersedes_for summary",
                &format!("supersedes_for {target}"),
            ));
            assert!(r.has(Code::InvalidSupersession), "{target}: {:#?}", r.diags);
        }
        let r = run(&base
            .replace("measurement vector", "prediction vector")
            .replace("  supersedes_for", "  derived from raw\n  supersedes_for"));
        r.code_at(
            Code::InvalidSupersession,
            "supersedes_for summary when not ontology.early",
        );
    }

    #[test]
    fn served_bytes_must_hash_to_their_pin() {
        let text = example("desi_bao");
        let mut store = store();
        let pin = store
            .sha256_for_path("data/desi_bao.table.json")
            .unwrap()
            .to_string();
        store.insert(pin.clone(), b"{\"tampered\": true}".to_vec());
        let r = run_with(text, &store);
        r.code_at(Code::ArtifactHashMismatch, "\"data/desi_bao.table.json\"");
        assert!(matches!(
            r.program.artifacts.get("desi_values"),
            Some(LoadedArtifact::HashMismatch { expected, .. }) if expected == &pin
        ));
    }

    #[test]
    fn missing_bytes_are_recorded_without_a_diagnostic() {
        let r = run_with(example("desi_bao"), &pinned_without_bytes_store());
        r.assert_clean();
        assert!(matches!(
            r.program.artifacts.get("desi_cov"),
            Some(LoadedArtifact::MissingBytes { .. })
        ));
    }

    #[test]
    fn unlocked_artifact_is_a_hash_hole_warning_on_its_path() {
        let mut s = store();
        s.remove_path("data/ngc3198.table.json");
        let r = run_with(example("rotation_curve"), &s);
        let diag = r.code_at(Code::HashHole, "\"data/ngc3198.table.json\"");
        assert_eq!(diag.severity, Severity::Warning);
        assert!(r.errors().is_empty());
        assert_eq!(
            r.program.artifacts.get("ngc3198"),
            Some(&LoadedArtifact::HashHole)
        );
    }

    #[test]
    fn rows_pin_must_match_the_artifact() {
        let r = run(&replace(
            example("desi_bao"),
            "axes desi_axes\n  rows 13\n\nartifact desi_cov",
            "axes desi_axes\n  rows 12\n\nartifact desi_cov",
        ));
        assert!(r.has(Code::RowCountMismatch), "{:#?}", r.diags);
    }

    #[test]
    fn bounded_systematic_in_covariance_is_rejected_at_its_name() {
        let r = run(&replace(
            example("sn_photometry"),
            "cov = sn_cov_stat)",
            "cov = sn_cov_stat + host_dust)",
        ));
        let diag = r.code_at(Code::BoundedInCovariance, "host_dust");
        assert!(diag.help.iter().any(|h| h.contains("bounded")));
        assert_eq!(r.errors().len(), 1, "{:#?}", r.diags);
    }

    #[test]
    fn shared_nuisance_inside_covariance_is_double_counted() {
        let r = run(&replace(
            example("sn_photometry"),
            "axes sn_axes\n\nnuisance",
            "axes sn_axes includes zp_cal\n\nnuisance",
        ));
        let diag = r.code_at(Code::NuisanceDoubleCounted, "zp_cal");
        assert!(r.text[..diag.primary.span.start as usize].ends_with("shared "));
        assert_eq!(diag.secondary.len(), 1);
    }

    #[test]
    fn prediction_without_derived_from_has_no_lineage() {
        let text = replace(
            example("muon_g2"),
            "  derived from benchmark.alpha_and_lepton_masses, benchmark.qed_wp20, benchmark.ew_wp20, benchmark.hlbl_wp20, benchmark.hvp_lo_dispersive_wp20\n",
            "",
        );
        run(&text).code_at(Code::PredictionWithoutLineage, "a_mu_sm_2020");
    }

    #[test]
    fn measurement_cannot_carry_ontology() {
        let r = run(&replace(
            example("desi_bao"),
            "inference desi_bao",
            "measurement desi_bao",
        ));
        r.code_at(Code::OntologyInMeasurement, "ontology.cold_dark_matter");
        assert_eq!(r.errors().len(), 1, "{:#?}", r.diags);
    }

    #[test]
    fn measurement_cannot_derive_from_an_ontology_inference() {
        let src = "assumption ontology.x : PhysicalOntology
assumption stat.g : StatisticalModel

role demo.a : Dimensionless
inference fiducial_fit : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fid requires ontology.x
}

inference relay : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from fiducial_fit
}

measurement m : demo.a as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.g
  derived from relay
}
";
        let r = run(src);
        r.code_at(Code::OntologyInMeasurement, "relay");
        assert_eq!(r.errors().len(), 1, "{:#?}", r.diags);
        let clean = run(&replace(
            src,
            "  conditioned on fid requires ontology.x\n",
            "",
        ));
        assert!(clean.errors().is_empty(), "{:#?}", clean.diags);
    }

    #[test]
    fn measurement_cannot_derive_from_ontology_through_any_declaration() {
        let src = "assumption ontology.x : PhysicalOntology
assumption stat.g : StatisticalModel

role demo.a : Dimensionless
inference fiducial_fit : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fid requires ontology.x
}

theory t {
  theta : Dimensionless
  def uses = 0 * fiducial_fit
}

theory plain {
  phi : Dimensionless
  predict demo.a = phi + 0 * fiducial_fit
}

claim cl : 0 * fiducial_fit == 0
  by exact_rational

compare k : fiducial_fit ~ plain.demo.a
  at phi = 1
  by gaussian_ldlt

role demo.m : Dimensionless
measurement m : demo.m as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.g
  derived from LINEAGE
}
";
        for lineage in ["t", "plain.demo.a", "cl", "k"] {
            let text = replace(src, "LINEAGE", lineage);
            let r = run(&text);
            r.code_at(Code::OntologyInMeasurement, lineage);
            assert_eq!(r.errors().len(), 1, "{lineage}: {:#?}", r.diags);
            let clean = run(&replace(
                &text,
                "  conditioned on fid requires ontology.x\n",
                "",
            ));
            assert!(clean.errors().is_empty(), "{lineage}: {:#?}", clean.diags);
        }
        let grants = replace(
            &replace(src, "LINEAGE", "plain"),
            "  phi : Dimensionless\n",
            "  phi : Dimensionless\n  assume ontology.x\n",
        );
        let grants = replace(&grants, "  conditioned on fid requires ontology.x\n", "");
        run(&grants).code_at(Code::OntologyInMeasurement, "plain");
        let assumed = replace(
            &replace(src, "LINEAGE", "cl"),
            "  by exact_rational",
            "  assuming ontology.x\n  by exact_rational",
        );
        let assumed = replace(&assumed, "  conditioned on fid requires ontology.x\n", "");
        run(&assumed).code_at(Code::OntologyInMeasurement, "cl");
    }

    #[test]
    fn accept_budgets_are_dimensionless() {
        let src = "assumption stat.g : StatisticalModel

role demo : km
measurement obs : demo as km {
  value 3 km
  noise gaussian(sigma = 1 km) assuming stat.g
}

theory model {
  theta : km
  predict demo = theta
}

compare agreement : obs ~ model.demo
  at     theta = 0 km
  accept chi2 <= 4
  by consistency_graph
";
        assert!(run(src).errors().is_empty());
        let r = run(&replace(src, "chi2 <= 4", "chi2 <= 1 km"));
        r.code_at(Code::DimensionMismatch, "1 km");
        assert_eq!(r.errors().len(), 1, "{:#?}", r.diags);
        assert!(run(&replace(src, "chi2 <= 4", "abs(pull) <= 2 s")).has(Code::DimensionMismatch));
    }

    #[test]
    fn transform_must_preserve_dimension() {
        let r = run(&replace(
            example("sn_photometry"),
            "x - 0.012 mag",
            "x - 0.012 s",
        ));
        r.code_at(Code::DimensionMismatch, "0.012 s");
        assert_eq!(r.errors().len(), 1, "{:#?}", r.diags);
    }

    #[test]
    fn bridge_arm_must_match_target_dimension() {
        let text = example("static_support").replace(
            "theory yukawa_point_mass {",
            "theory yukawa_point_mass {\n  predict gravity.yukawa_range_limit_unit_strength = lambda_rg"
        );
        let r = run(&text);
        let diag = r
            .diags
            .iter()
            .find(|d| d.code == Code::DimensionMismatch)
            .expect("P0301");
        assert_eq!(
            &r.text[diag.primary.span.start as usize..diag.primary.span.end as usize],
            "lambda_rg"
        );
        assert_eq!(
            diag.primary.span.start as usize,
            text.find("= lambda_rg").unwrap() + 2
        );
    }

    #[test]
    fn table_cells_must_be_numbers() {
        let r = run(&replace(
            example("anomaly_cancellation"),
            "| e_R_c => 1, 1, 0, 0, 0, 1",
            "| e_R_c => 1, 1, 0, 0, 0, \"one\"",
        ));
        r.code_at(Code::DimensionMismatch, "\"one\"");
    }

    #[test]
    fn comparing_different_roles_is_a_role_mismatch() {
        let r = run(&replace(
            example("muon_g2"),
            "prediction a_mu_sm_2025: lepton.a_mu_e11",
            "role lepton.a_e_e11\nprediction a_mu_sm_2025: lepton.a_e_e11",
        ));
        r.code_at(Code::RoleMismatch, "a_mu_sm_2025");
        assert_eq!(
            r.diags
                .iter()
                .filter(|d| d.code == Code::RoleMismatch)
                .count(),
            2,
            "{:#?}",
            r.diags
        );
    }

    #[test]
    fn statistical_method_on_invariance_goal_is_rejected() {
        let r = run(&replace(
            example("desi_bao"),
            "by exact_scaling",
            "by gaussian_ldlt",
        ));
        let diag = r.code_at(Code::MethodGoalMismatch, "gaussian_ldlt");
        assert!(diag.help.iter().any(|h| h.contains("exact_scaling")));
    }

    #[test]
    fn claim_method_on_compare_is_rejected() {
        let r = run(&replace(
            example("joint_mean"),
            "expect conflict declared_budget_exceeded\n  by gaussian_ldlt",
            "expect conflict declared_budget_exceeded\n  by exact_rational",
        ));
        r.code_at(Code::MethodGoalMismatch, "exact_rational");
    }

    #[test]
    fn claim_and_compare_reject_unused_arguments() {
        run("claim a: 1 == 1 by exact_rational").assert_clean();
        run(r#"claim a: 1 == 1 by exact_rational "ignored""#)
            .code_at(Code::MethodGoalMismatch, "exact_rational");
        run(&replace(
            example("joint_mean"),
            "by gaussian_ldlt",
            r#"by gaussian_ldlt "ignored""#,
        ))
        .code_at(Code::MethodGoalMismatch, "gaussian_ldlt");
    }

    #[test]
    fn lean_requires_a_boolean_proposition() {
        for goal in [
            "1",
            "forall x in (0, 2), x",
            "as x -> 0, x -> 0",
            "exists x in (0, 2), as y -> 0, y -> x",
            "invariant identity under (x) -> (x)",
            "identity(1) supports 1",
        ] {
            let source = format!(
                r#"def identity(x: Dimensionless) = x
claim proof: {goal} by lean "proof.lean""#
            );
            run(&source).code_at(Code::MethodGoalMismatch, "lean");
        }
        for goal in [
            "0 < 1 <= 2",
            "forall x in (0, 2), x == x",
            "exists x in [0, 2], not (x < 0) and (x == 0 or x == 1)",
        ] {
            run(&format!(r#"claim proof: {goal} by lean "proof.lean""#)).assert_clean();
        }
        for method in [
            "lean",
            r#"lean "proof.txt""#,
            r#"lean theorem Demo.proof from lake "../formal" module Demo"#,
        ] {
            run(&format!("claim proof: 1 == 1 by {method}"))
                .code_at(Code::MethodGoalMismatch, "lean");
        }
    }

    #[test]
    fn lean_refutations_cannot_discharge_mathematical_premises() {
        for arg in [
            r#""proof.lean""#,
            r#"theorem Demo.proof from lake "formal" module Demo"#,
        ] {
            let source = format!(
                "claim proof : 1 == 1 by lean {arg}\n\
                 assumption math.p : MathematicalPremise\n  states 1 == 1\n  discharged by proof"
            );
            run(&source).assert_clean();
            let result = run(&source.replace("by lean ", "by lean refute "));
            let diag = result.code_at(Code::MethodGoalMismatch, "proof");
            assert!(
                diag.message
                    .contains("cannot discharge a MathematicalPremise")
            );
        }
    }

    #[test]
    fn invalid_expectations_are_static_errors() {
        for (expect, code) in [
            ("typo", Code::UnknownWord),
            ("blocked typo", Code::UnknownWord),
            ("unresolved missing_bridge", Code::UnknownWord),
            ("conflict timeout", Code::UnknownWord),
            ("compared exact_witness", Code::UnknownWord),
            ("compared from obs", Code::UnexpectedToken),
            ("compared\n  expect conflict", Code::DuplicateClause),
        ] {
            let result = run(&format!(
                "claim a: 1 == 1 expect {expect} by exact_rational"
            ));
            assert!(result.has(code), "{:?}", result.diags);
        }
        for expect in [
            "out_of_scope regime_not_applicable",
            "unresolved timeout",
            "conflict",
            "unassessed open_obligation",
        ] {
            run(&format!(
                "claim a: 1 == 1 expect {expect} by exact_rational"
            ))
            .assert_clean();
        }
        let result = run(&replace(
            example("joint_mean"),
            "expect compared",
            "expect compared\n  expect unresolved",
        ));
        assert!(result.has(Code::DuplicateClause));
    }

    #[test]
    fn expectations_are_extracted() {
        let r = run(example("muon_g2"));
        let spec = &r.program.expectations["muon_vs_dispersive_2020"];
        assert_eq!(
            spec.disposition,
            ExpectedDisposition::Conflict(Some(
                plumb::domain::ConflictKind::DeclaredBudgetExceeded
            ))
        );
        let r = run(example("sn_photometry"));
        assert_eq!(
            r.program.expectations["sn_vs_lcdm"].by,
            vec!["sn_mag.select"]
        );
    }

    fn move_item_to_end(text: &str, header: &str) -> String {
        let start = text.find(header).unwrap();
        let end = text[start..]
            .find("\n\n")
            .map_or(text.len(), |i| start + i + 2);
        let item = text[start..end].trim_end().to_string();
        format!("{}{}\n\n{item}\n", &text[..start], text[end..].trim_end())
    }

    #[test]
    fn ir_hash_ignores_item_order_and_expectations() {
        let base = example("anomaly_cancellation");
        let moved = move_item_to_end(base, "claim grav_u1");
        assert_ne!(base, moved);
        assert_eq!(run(base).program.ir_sha256, run(&moved).program.ir_sha256);

        let theory = example("static_support");
        let moved = move_item_to_end(theory, "theory schwarzschild_gr {");
        assert_eq!(run(theory).program.ir_sha256, run(&moved).program.ir_sha256);

        let muon = example("muon_g2");
        let stripped: String = muon
            .lines()
            .filter(|line| !line.trim_start().starts_with("expect "))
            .map(|line| format!("{line}\n"))
            .collect();
        let (a, b) = (run(muon), run(&stripped));
        assert_eq!(a.program.ir_sha256, b.program.ir_sha256);
        assert!(!a.program.resolved.entry_obligations.is_empty());
        for name in &a.program.resolved.entry_obligations {
            assert!(a.program.expectations.contains_key(name));
            assert!(!b.program.expectations.contains_key(name));
        }
    }

    #[test]
    fn ir_hash_tracks_stage_order_and_literals() {
        let base = example("sn_photometry");
        let h = run(base).program.ir_sha256;
        let literal = replace(base, "0.012 mag", "0.013 mag");
        assert_ne!(run(&literal).program.ir_sha256, h);
        let swapped = replace(
            base,
            "  transform x => x - 0.012 mag\n  shared zp_cal along ones\n",
            "  shared zp_cal along ones\n  transform x => x - 0.012 mag\n",
        );
        assert_ne!(run(&swapped).program.ir_sha256, h);
        assert!(r_keys(base).contains(&"observable:sn_mag".to_string()));
    }

    fn r_keys(text: &str) -> Vec<String> {
        run(text).program.canonical_items.into_keys().collect()
    }

    #[test]
    fn dimension_algebra_handles_logs_and_symbolic_powers() {
        let r = run(example("lorentz_violation"));
        r.assert_clean();
        assert_eq!(
            r.program.observable_shapes["grb_synthetic_lag"],
            ObservableShape::Scalar {
                role: "grb.lag_high_minus_low".into(),
                dim: Dim::from_vec(DimRatVec::TIME),
            }
        );
        let bad = replace(
            example("lorentz_violation"),
            " = delay_prop(30 GeV, 0.1 GeV, z_burst)",
            " = delay_prop(30 GeV, 0.1 GeV, z_burst) * H0",
        );
        assert!(run(&bad).has(Code::DimensionMismatch));
        let bad_log = replace(example("sn_photometry"), "/ (H0 * 10 pc))", "/ H0)");
        assert!(run(&bad_log).has(Code::DimensionMismatch));
        let dim_pow = r#"
role demo.x: Dimensionless
theory t {
  n: Dimensionless
  predict demo.x = (2 m)^(n * 1)
}
"#;
        assert!(run(dim_pow).has(Code::DimensionMismatch));
        let dimensionless_pow = dim_pow.replace("(2 m)^(n * 1)", "2^(n * 1)");
        run(&dimensionless_pow).assert_clean();
    }
}
