mod audit;
mod derived_units;
mod module_cache;
mod points;

mod tests {
    use plumb::check::*;
    use plumb::domain::Disposition;
    use plumb::domain::RefusalReason;
    use plumb::evaluate::compare::ComparisonMemo;
    use plumb::evaluate::graph::check_cycles;
    use plumb::evaluate::lean::LeanEvidence;
    use plumb::evaluate::linalg::CertificateSession;
    use plumb::syntax::diag::Code;
    use plumb::syntax::parser::parse;
    use plumb::syntax::resolve::std_modules;
    use plumb::syntax::span::{FileId, SourceFile};
    use std::collections::BTreeMap;

    fn run(text: &str) -> Report {
        check(
            &[SourceFile::with_id(FileId(0), "case.plumb", text)],
            &MemoryStore::default(),
        )
    }

    fn blocked_by(report: &Report, name: &str) -> (RefusalReason, Option<String>) {
        match &report.findings[name].disposition {
            Disposition::Blocked {
                reason, blocked_by, ..
            } => (*reason, blocked_by.clone()),
            other => panic!("`{name}` is not blocked: {other:?}"),
        }
    }

    const LINEAGE: &str = "import std.statistics

assumption stat.g          : StatisticalModel
assumption calib.anchor    : CalibrationAndInstrument
assumption ontology.unseen : PhysicalOntology

role demo.a : Dimensionless
measurement anchor : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  assuming calib.anchor
}

theory level {
  param theta : Dimensionless
  predict demo.a = theta
  predict demo.b = theta
}

compare upstream_check : anchor ~ level.demo.a
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

role demo.b : Dimensionless
measurement downstream : demo.b as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.g
  derived from upstream_check
}

compare downstream_check : downstream ~ level.demo.b
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt
";

    #[test]
    fn standalone_check_parses_only_reachable_modules() {
        let library = BTreeMap::from([
            ("unused".into(), SourceFile::new("unused.plumb", "!")),
            (
                "helper".into(),
                SourceFile::new("helper.plumb", "import unused"),
            ),
        ]);
        let run = |text: &str| {
            check_with_modules(
                &[SourceFile::new("entry.plumb", text)],
                &library,
                &MemoryStore::default(),
            )
        };
        assert!(run("def x = 1").diagnostics.is_empty());
        assert!(has_errors(&run("import helper").diagnostics));
    }

    #[test]
    fn derived_from_gates_on_upstream_blocks_and_conflicts() {
        let pass = run(LINEAGE);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        for name in ["upstream_check", "downstream_check"] {
            assert_eq!(pass.findings[name].disposition.class_key(), "compared");
        }
        assert!(
            pass.findings["downstream_check"]
                .assumptions
                .contains("calib.anchor")
        );

        let conflict = run(&LINEAGE.replace("  at     theta = 1\n", "  at     theta = 5\n"));
        assert_eq!(
            conflict.findings["upstream_check"].disposition.class_key(),
            "conflict"
        );
        assert_eq!(
            blocked_by(&conflict, "downstream_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("upstream_check".to_string())
            )
        );
        assert!(
            conflict.findings["downstream_check"]
                .assumptions
                .contains("calib.anchor")
        );

        let conditioned = LINEAGE.replace(
            "role demo.a : Dimensionless\nmeasurement anchor : demo.a as Dimensionless {\n  value 1\n",
            "role demo.a : Dimensionless\ninference anchor : demo.a as Dimensionless {\n  value 1\n  conditioned on fiducial requires ontology.unseen\n",
        );
        let laundered = run(&conditioned);
        assert_eq!(laundered.diagnostics[0].code, Code::OntologyInMeasurement);
        let refused = run(&conditioned.replace("measurement downstream", "inference downstream"));
        assert_eq!(
            blocked_by(&refused, "upstream_check").0,
            RefusalReason::IncompatibleConditioning
        );
        assert_eq!(
            blocked_by(&refused, "downstream_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("upstream_check".to_string())
            )
        );
        assert!(
            refused.findings["downstream_check"]
                .assumptions
                .contains("ontology.unseen")
        );
    }

    #[test]
    fn derived_from_must_name_a_declaration_or_a_benchmark_tag() {
        let typo = LINEAGE.replace("derived from upstream_check", "derived from upstrem_check");
        let report = run(&typo);
        let [diag] = report.diagnostics.as_slice() else {
            panic!("{:?}", report.diagnostics);
        };
        assert_eq!(diag.code, Code::UnresolvedName);
        let start = typo.find("upstrem_check").unwrap() as u32;
        assert_eq!(
            (diag.primary.span.start, diag.primary.span.end),
            (start, start + "upstrem_check".len() as u32)
        );
        assert!(report.findings.is_empty());

        let bare = run(&LINEAGE.replace("derived from upstream_check", "derived from benchmark"));
        assert_eq!(bare.diagnostics[0].code, Code::UnresolvedName);

        for lineage in ["benchmark.toy_model", "anchor", "level", "level.demo.a"] {
            let ok = run(&LINEAGE.replace(
                "derived from upstream_check",
                &format!("derived from {lineage}"),
            ));
            assert!(ok.diagnostics.is_empty(), "{lineage}: {:?}", ok.diagnostics);
        }
    }

    #[test]
    fn cycles_stop_the_check_before_elaboration() {
        let report = run("def f = 1 + f\nclaim trivial : f == 1\n  by exact_rational\n");
        assert_eq!(report.diagnostics.len(), 1);
        assert_eq!(report.diagnostics[0].code, Code::DependencyCycle);
        assert!(report.findings.is_empty() && report.ir_sha256.is_empty());

        let lineage = run(&LINEAGE.replace(
            "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor",
            "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  derived from downstream_check",
        ));
        assert_eq!(lineage.diagnostics[0].code, Code::DependencyCycle);
    }

    #[test]
    fn upstreams_without_a_finding_block_their_dependents() {
        let src = LINEAGE.replace("import std.statistics\n", "").replace(
            "  assuming calib.anchor",
            "  assuming calib.anchor\n  derived from downstream_check",
        );
        let file = SourceFile::with_id(FileId(0), "case.plumb", src);
        let (resolved, diags) = plumb::syntax::resolve::resolve_modules(&[parse(&file).module]);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(check_cycles(&resolved)[0].code, Code::DependencyCycle);
        let (elaborated, diags) = plumb::check::elaborate(
            resolved,
            std::slice::from_ref(&file),
            &MemoryStore::default(),
        );
        assert!(!has_errors(&diags), "{diags:?}");
        let findings = evaluate_obligations(
            &elaborated,
            &LeanEvidence::new(),
            &obligation_plan(&elaborated),
            &ComparisonMemo::new(&CertificateSession::default()),
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            &Default::default(),
            None,
        );
        for (name, upstream) in [
            ("downstream_check", "upstream_check"),
            ("upstream_check", "downstream_check"),
        ] {
            match &findings[name].disposition {
                Disposition::Blocked {
                    reason, blocked_by, ..
                } => {
                    assert_eq!(*reason, RefusalReason::BlockedByUpstream);
                    assert_eq!(blocked_by.as_deref(), Some(upstream), "{name}");
                }
                other => panic!("`{name}` ran without its upstream: {other:?}"),
            }
        }
    }

    #[test]
    fn imported_aliases_pool_with_the_symbol_they_rename() {
        let calib = SourceFile::with_id(
            FileId(1),
            "calib.plumb",
            "assumption calib.tie : CalibrationAndInstrument\n\nnuisance zp : mag ~ gaussian(sigma = 0.3 mag)\n  assuming calib.tie\n\nbounded sys : abs(delta) <= 0.2 mag\n  assuming calib.tie\n",
        );
        let entry = SourceFile::with_id(
            FileId(0),
            "ladder.plumb",
            "import std.statistics
import calib
import calib (zp as local_zp, sys as local_sys)

assumption stat.g : StatisticalModel

role demo.m : mag
measurement obs_a : demo.m as mag {
  value 10 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.3 mag) assuming stat.g
}

measurement obs_b : demo.m as mag {
  value 9.5 mag
  shared local_zp along ones
  shared local_sys along ones
  noise gaussian(sigma = 0.4 mag) assuming stat.g
}

role demo.d : mag
measurement stacked : demo.d as mag {
  value obs_a - obs_b
}

theory offset {
  param mu : mag
  predict demo.d = mu
}

compare stacked_check : stacked ~ offset.demo.d
  at     mu = 0.25 mag
  by bounded_gaussian

compare pair : obs_a ~ obs_b
  by bounded_gaussian
",
        );
        let mut library = std_modules();
        library.insert("calib".to_string(), calib);
        let report = check_with_modules(&[entry], &library, &MemoryStore::default());
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for (name, chi2) in [("stacked_check", "1/4"), ("pair", "1")] {
            let finding = &report.findings[name];
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            assert_eq!(
                finding.measures.get("chi2").and_then(|v| v.as_str()),
                Some(chi2)
            );
            assert!(finding.assumptions.contains("calib.tie"));
        }
    }

    fn with_library(entry: &str, modules: &[(&str, &str)]) -> Report {
        let mut library = std_modules();
        for (i, (name, text)) in modules.iter().enumerate() {
            library.insert(
                name.to_string(),
                SourceFile::with_id(FileId(1 + i as u32), format!("{name}.plumb"), *text),
            );
        }
        check_with_modules(
            &[SourceFile::with_id(FileId(0), "entry.plumb", entry)],
            &library,
            &MemoryStore::default(),
        )
    }

    const UPSTREAM_LIB: &str = "import std.statistics

assumption stat.u   : StatisticalModel
assumption calib.up : CalibrationAndInstrument

role demo.u : Dimensionless
measurement up_obs : demo.u as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.u
  assuming calib.up
}

theory up_level {
  param theta : Dimensionless
  predict demo.u = theta
}

compare up_check : up_obs ~ up_level.demo.u
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
";

    const DOWNSTREAM: &str = "import std.statistics
import lib.up

assumption stat.d : StatisticalModel

role demo.d : Dimensionless
measurement down_obs : demo.d as Dimensionless {
  value 2
  noise gaussian(sigma = 1) assuming stat.d
  derived from up_check
}

theory down_level {
  param phi : Dimensionless
  predict demo.d = phi
}

compare down_check : down_obs ~ down_level.demo.d
  at     phi = 2
  accept chi2 <= 4
  by gaussian_ldlt
";

    const RUNGS: &str = "import std.statistics

assumption stat.rung  : StatisticalModel
assumption calib.rung : CalibrationAndInstrument

convention zero_point : Dimensionless = 2

def calibrated(x : Dimensionless) = x + zero_point

role demo.cal : Dimensionless
measurement cal_a : demo.cal as Dimensionless {
  value calibrated(1)
  noise gaussian(sigma = 1) assuming stat.rung
  assuming calib.rung
}

measurement cal_b : demo.cal as Dimensionless {
  value 7
  noise gaussian(sigma = 1) assuming stat.rung
}
";

    const RUNG_FIT: &str = "import rungs (cal_a, demo.cal)

convention zero_point : Dimensionless = 100

theory level {
  param theta : Dimensionless
  predict demo.cal = theta
}

compare agreement : cal_a ~ level.demo.cal
  at     theta = 3
  accept chi2 <= 1
  by gaussian_ldlt
";

    fn codes(report: &Report) -> Vec<Code> {
        report.diagnostics.iter().map(|d| d.code).collect()
    }

    #[test]
    fn selectively_imported_item_brings_its_module_dependencies() {
        // `cal_a` is 1 + the module's `zero_point`, whatever the entry calls `zero_point`.
        let pass = with_library(RUNG_FIT, &[("rungs", RUNGS)]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        let fit = &pass.findings["agreement"];
        assert_eq!(fit.disposition.class_key(), "compared");
        assert_eq!(fit.measures["chi2"], "0");
        for assumption in ["stat.rung", "calib.rung"] {
            assert!(fit.assumptions.contains(assumption), "{assumption}");
        }

        let conflict = with_library(
            &RUNG_FIT.replace("theta = 3", "theta = 101"),
            &[("rungs", RUNGS)],
        );
        assert!(conflict.diagnostics.is_empty());
        assert_eq!(
            conflict.findings["agreement"].disposition.class_key(),
            "conflict"
        );

        // Only the selection and what it refers to are in scope.
        let unselected = with_library(
            &RUNG_FIT.replace("agreement : cal_a ~", "agreement : cal_b ~"),
            &[("rungs", RUNGS)],
        );
        assert_eq!(codes(&unselected), [Code::UnresolvedName]);
        assert!(unselected.findings.is_empty());
        let missing = with_library(
            &RUNG_FIT.replace(
                "import rungs (cal_a, demo.cal)",
                "import rungs (cal_a, demo.cal, cal_z)",
            ),
            &[("rungs", RUNGS)],
        );
        assert_eq!(codes(&missing), [Code::UnresolvedName]);
    }

    const LIGHT: &str = "import std.statistics
import std.cosmology.recombination

assumption stat.g : StatisticalModel

role demo.c : m/s
measurement speed : demo.c as m/s {
  value 299792458 m/s
  noise gaussian(sigma = 1 m/s) assuming stat.g
}

theory light {
  param v : m/s
  predict demo.c = v
}

compare c : speed ~ light.demo.c
  at     v = std.core.c
  accept chi2 <= 1
  by gaussian_ldlt

claim light_second : std.core.c * 1 s == 299792458 m
  by exact_rational
";

    const SOUND_HORIZON: &str = "
claim sound_horizon : 146 Mpc < r_d_comoving(1 / 1060.94, 0.02237, 0.1430, 0.000041837, 0.000024728, 0.6736)
  assuming ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, regime.flat_lcdm_background
  by certified_quadrature
";

    #[test]
    fn entry_obligation_may_take_a_prelude_name() {
        // The imported sound horizon reads `std.core`'s `c`, not the entry's comparison of that name.
        let pass = with_library(&format!("{LIGHT}{SOUND_HORIZON}"), &[]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(pass.findings["c"].disposition.class_key(), "compared");
        assert_eq!(pass.findings["c"].measures["chi2"], "0");
        for claim in ["light_second", "sound_horizon"] {
            assert_eq!(
                pass.findings[claim].disposition.class_key(),
                "conditional_result",
                "{claim}"
            );
        }
        let plain = with_library(&LIGHT.replace("compare c :", "compare light_check :"), &[]);
        assert!(plain.diagnostics.is_empty(), "{:?}", plain.diagnostics);
        assert_eq!(plain.findings["light_check"].measures["chi2"], "0");

        let conflict = with_library(&LIGHT.replace("v = std.core.c", "v = 3e8 m/s"), &[]);
        assert!(conflict.diagnostics.is_empty());
        assert_eq!(conflict.findings["c"].disposition.class_key(), "conflict");

        // Unqualified, `c` is now the entry's comparison, which is not a value.
        let bare = with_library(&LIGHT.replace("v = std.core.c", "v = c"), &[]);
        assert_eq!(codes(&bare), [Code::UnresolvedName]);
        // Two entry declarations of one name are still duplicates.
        let twice = with_library(&format!("{LIGHT}\ndef c = 1\n"), &[]);
        assert_eq!(codes(&twice), [Code::DuplicateDefinition]);
        let selected = with_library(&format!("import std.core (c)\n{LIGHT}"), &[]);
        assert_eq!(codes(&selected), [Code::DuplicateDefinition]);
    }

    #[test]
    fn imported_upstream_obligations_gate_entry_obligations() {
        let pass = with_library(DOWNSTREAM, &[("lib.up", UPSTREAM_LIB)]);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        assert_eq!(
            pass.findings.keys().collect::<Vec<_>>(),
            vec!["down_check"],
            "only entry obligations are reported"
        );
        assert_eq!(
            pass.findings["down_check"].disposition.class_key(),
            "compared"
        );
        assert!(pass.findings["down_check"].assumptions.contains("calib.up"));

        let conflict = with_library(
            DOWNSTREAM,
            &[("lib.up", &UPSTREAM_LIB.replace("theta = 1", "theta = 9"))],
        );
        assert_eq!(
            blocked_by(&conflict, "down_check"),
            (
                RefusalReason::BlockedByUpstream,
                Some("up_check".to_string())
            )
        );
        assert!(!conflict.findings.contains_key("up_check"));
    }

    #[test]
    fn every_non_passing_upstream_blocks_its_dependents() {
        let limited = LINEAGE.replace(
            "  assuming calib.anchor\n",
            "  assuming calib.anchor\n  bounded drift : abs(delta) <= 10 along ones\n",
        );
        let cases = [
            (limited.replace("theta = 1\n  accept", "theta = 5\n  accept"), "systematics_limited"),
            (
                limited
                    .replace("<= 10 along", "<= inf along")
                    .replace("theta = 1\n  accept", "theta = 5\n  accept"),
                "non_identifiable",
            ),
            (
                LINEAGE.replace(
                    "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor",
                    "  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.anchor\n  select mask covariate 0 > 1",
                ),
                "unassessed",
            ),
        ];
        for (src, class) in cases {
            let report = run(&src);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["upstream_check"].disposition.class_key(),
                class,
                "{:?}",
                report.findings["upstream_check"]
            );
            assert_eq!(
                blocked_by(&report, "downstream_check"),
                (
                    RefusalReason::BlockedByUpstream,
                    Some("upstream_check".to_string())
                ),
                "{class}"
            );
        }
    }

    #[test]
    fn lineage_through_bridges_and_defs_reaches_upstream_obligations() {
        let relayed = LINEAGE.replace(
            "theory level {\n",
            "role demo.r : Dimensionless\nprediction relayed : demo.r as Dimensionless {\n  value 0\n  derived from upstream_check\n}\n\ndef relay = 0 * relayed\n\ntheory level {\n",
        );
        let through_bridge = relayed.replace(
            "  predict demo.b",
            "  predict demo.r = theta + relay\n  predict demo.b",
        );
        for lineage in ["relay", "level.demo.r"] {
            let src = through_bridge.replace(
                "  derived from upstream_check\n}\n\ncompare downstream_check",
                &format!("  derived from {lineage}\n}}\n\ncompare downstream_check"),
            );
            let report = run(&src);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["downstream_check"].disposition.class_key(),
                "compared",
                "{lineage}"
            );
            let conflict = run(&src.replace("  at     theta = 1\n", "  at     theta = 5\n"));
            assert_eq!(
                blocked_by(&conflict, "downstream_check"),
                (
                    RefusalReason::BlockedByUpstream,
                    Some("upstream_check".to_string())
                ),
                "{lineage}"
            );
        }
    }

    #[test]
    fn derived_from_inherits_upstream_conditioning() {
        let src = "import std.statistics

assumption stat.g          : StatisticalModel
assumption ontology.unseen : PhysicalOntology

role demo.a : Dimensionless
inference conditioned_fit : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fiducial requires ontology.unseen
}

role demo.b : Dimensionless
inference relayed : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from conditioned_fit
}

theory level {
  param theta : Dimensionless
  predict demo.b = theta
}

compare relayed_check : relayed ~ level.demo.b
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
";
        let report = run(src);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            blocked_by(&report, "relayed_check"),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            )
        );
        let granted = run(&src.replace(
            "  param theta : Dimensionless\n",
            "  param theta : Dimensionless\n  assume ontology.unseen\n",
        ));
        assert_eq!(
            granted.findings["relayed_check"].disposition.class_key(),
            "compared"
        );
    }

    #[test]
    fn derived_from_an_obligation_inherits_its_ontology() {
        let conditioned = LINEAGE
            .replace(
                "role demo.a : Dimensionless\nmeasurement anchor : demo.a as Dimensionless {\n  value 1\n",
                "role demo.a : Dimensionless\ninference anchor : demo.a as Dimensionless {\n  value 1\n  conditioned on fiducial requires ontology.unseen\n",
            )
            .replace(
                "  predict demo.a = theta",
                "}\ntheory granting extends level {\n  assume ontology.unseen\n  predict demo.a = theta\n}\ntheory downstream_level extends level {",
            )
            .replace("~ level.demo.a", "~ granting.demo.a")
            .replace("~ level.demo.b", "~ downstream_level.demo.b")
            .replace("measurement downstream", "inference downstream");
        let report = run(&conditioned);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["upstream_check"].disposition.class_key(),
            "compared"
        );
        assert_eq!(
            blocked_by(&report, "downstream_check"),
            (
                RefusalReason::IncompatibleConditioning,
                Some("ontology.unseen".to_string())
            )
        );
        let granted = run(&conditioned.replace(
            "theory level {\n  param theta : Dimensionless\n",
            "theory level {\n  param theta : Dimensionless\n  assume ontology.unseen\n",
        ));
        assert_eq!(
            granted.findings["downstream_check"].disposition.class_key(),
            "compared"
        );
        for lineage in ["granting", "granting.demo.a"] {
            let through = run(&conditioned
                .replace("  conditioned on fiducial requires ontology.unseen\n", "")
                .replace(
                    "derived from upstream_check",
                    &format!("derived from {lineage}"),
                ));
            assert_eq!(
                blocked_by(&through, "downstream_check"),
                (
                    RefusalReason::IncompatibleConditioning,
                    Some("ontology.unseen".to_string())
                ),
                "{lineage}"
            );
        }
    }

    #[test]
    fn imported_theory_aliases_keep_their_bridges() {
        let lib = "import std.statistics

assumption stat.m    : StatisticalModel
assumption calib.aux : CalibrationAndInstrument

role demo.aux : Dimensionless
measurement aux : demo.aux as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.m
  assuming calib.aux
}

role demo.rec : Dimensionless
measurement obs : demo.rec as Dimensionless {
  value 3
  noise gaussian(sigma = 1) assuming stat.m
}

theory th {
  param theta : Dimensionless
  predict demo.rec = theta + 0 * aux
}

theory echo {
  param theta : Dimensionless
  predict demo.rec = 0 * theta + obs
}

";
        let entry = "import mlib
import mlib (th as th2, echo as echo2)

compare agreement : obs ~ th2
  at     theta = 3
  accept chi2 <= 1
  by consistency_graph

compare circular : obs ~ echo2
  at     theta = 0
  accept chi2 <= 1
  by consistency_graph
";
        let report = with_library(entry, &[("mlib", lib)]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(
            report.findings["agreement"]
                .assumptions
                .contains("calib.aux")
        );
        assert_eq!(
            blocked_by(&report, "circular").0,
            RefusalReason::CircularCalibration
        );
    }
}
