mod tests {
    use plumb::syntax::ast::Expr;
    use plumb::syntax::ast::ExprKind;
    use plumb::syntax::ast::Module;
    use plumb::syntax::ast::Stage;
    use plumb::syntax::ast::Type;
    use plumb::syntax::ast::TypeArg;
    use plumb::syntax::diag::Code;
    use plumb::syntax::diag::Severity;
    use plumb::syntax::ir::ResolvedProgram;
    use plumb::syntax::parser::parse;
    use plumb::syntax::resolve::std_modules;
    use plumb::syntax::resolve::*;
    use plumb::syntax::span::{FileId, SourceFile};
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;

    fn parse_module(source: &SourceFile) -> Module {
        let parsed = parse(source);
        assert!(
            parsed.diagnostics.is_empty(),
            "{}: {:?}",
            source.name,
            parsed.diagnostics
        );
        parsed.module
    }

    #[test]
    fn artifact_folds_resolve_in_scalar_contexts_and_reject_shadowed_tables() {
        let fold = "sum(r in data, r[\"v\"])";
        let exact = format!("claim c : {fold} == 3\n  by exact_rational\n");
        let resolve = |body: &str| {
            let file = SourceFile::new(
                "fold.plumb",
                format!("artifact data : Table[Dimensionless]\n\n{body}"),
            );
            resolve_modules(&[parse_module(&file)]).1
        };
        assert!(resolve(&exact).is_empty());
        for body in [
            format!("def d = {fold}\n"),
            format!("condition c(x : Dimensionless) = {fold} == x\n"),
            exact.replace("exact_rational", "certified_quadrature"),
            format!("claim c : 3 == 3\n  accept {fold} == 3\n  by exact_rational\n"),
        ] {
            assert!(resolve(&body).is_empty(), "{body}");
        }
        for (body, code) in [
            (
                "claim c : data[\"v\"] == 3\n  by exact_rational\n",
                Code::MethodGoalMismatch,
            ),
            (
                "claim c : (let data = 3 in sum(r in data, r[\"v\"])) == 3\n  by exact_rational\n",
                Code::MethodGoalMismatch,
            ),
            (
                "claim c : (let r = 3 in sum(r in data, r)) == 3\n  by exact_rational\n",
                Code::UnexpectedToken,
            ),
            (
                "claim c : sum(r in data, r(1)) == 3\n  by exact_rational\n",
                Code::UnresolvedName,
            ),
            (
                "claim c : sum(r in data, r.v) == 3\n  by exact_rational\n",
                Code::UnexpectedToken,
            ),
        ] {
            let diagnostics = resolve(body);
            assert!(
                diagnostics.iter().any(|d| d.code == code),
                "{body}\n{diagnostics:#?}"
            );
        }
        let file = SourceFile::new(
            "matrix.plumb",
            format!("artifact data : Matrix[m]\n\n{exact}"),
        );
        let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == Code::MethodGoalMismatch)
        );
    }

    #[test]
    fn artifact_row_binders_cannot_be_shadowed() {
        for body in [
            "let r = 1 in r[\"v\"]",
            "integral(r in range(0, 1), r[\"v\"])",
            "sum(r in data, r[\"v\"])",
        ] {
            let file = SourceFile::new(
                "shadow.plumb",
                format!(
                    "artifact data : Table[Dimensionless]\n\nclaim c : sum(r in data, {body}) == 1\n  by exact_rational\n"
                ),
            );
            let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
            assert!(
                diagnostics
                    .iter()
                    .any(|d| d.code == Code::UnexpectedToken
                        && d.message.contains("cannot be shadowed")),
                "{body}\n{diagnostics:#?}"
            );
        }
    }

    #[test]
    fn duplicate_names_keep_the_first_declaration_across_modules() {
        let first = SourceFile::with_id(
            FileId(1),
            "first.plumb",
            "scope review.core {\n  check result after gap\n  open gap \"Unmeasured\"\n}\n",
        );
        let second = SourceFile::with_id(
            FileId(2),
            "second.plumb",
            "claim result : forward == 1\n  by exact_symbolic\ndef forward = 1\ndef gap = 2\n",
        );
        let (program, diagnostics) =
            resolve_modules(&[parse_module(&first), parse_module(&second)]);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(diagnostic.code, Code::DuplicateDefinition);
        assert_eq!(diagnostic.severity, Severity::Error);
        assert_eq!(diagnostic.primary.span.file, second.id);
        assert_eq!(second.slice(diagnostic.primary.span), "gap");
        let [label] = diagnostic.secondary.as_slice() else {
            panic!("{diagnostic:?}");
        };
        assert_eq!(label.span.file, first.id);
        assert_eq!(first.slice(label.span), "gap");
        assert_eq!(label.text, "first declared here");
        assert_eq!(program.open_obligations["gap"].scope, "review.core");
        assert!(!program.defs.contains_key("gap"));
    }

    #[test]
    fn invalid_imports_point_at_the_paths() {
        let file = SourceFile::new(
            "imports.plumb",
            "import std.gravity\nimport std.gravity\nimport std.unknown\n",
        );
        let (program, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(diagnostic.code, Code::UnknownImport);
        assert_eq!(file.slice(diagnostic.primary.span), "std.unknown");
        assert!(program.imports.iter().eq(["std.gravity"]));
    }

    #[test]
    fn bounded_covariance_reference_reaches_elaboration() {
        let file = SourceFile::new(
            "p0312_bounded_in_covariance.plumb",
            include_str!("../../../tests/ui/typed/p0312_bounded_in_covariance.plumb"),
        );
        let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn references_check_the_required_kind_and_qualification() {
        let file = SourceFile::new(
            "references.plumb",
            r#"
assumption math.rule : MathematicalPremise
artifact dataset : Table
  from "data/dataset.table.json"
  rows 1
  axes missing_axes
  includes math.rule

measurement measured : Vector[dataset, Dimensionless] {
  value dataset["v"]
  select mask covariate place > 0 and missing_table["v"] > 0
}

theory concrete {
  param scale : Dimensionless
}
condition abstract_member(T : Theory) =
  forall row in dataset, T.value(row["v"]) == concrete.absent

compare failed : anchor_3 ~ concrete
  by gaussian_ldlt
"#,
        );
        let (program, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let mut anchors: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| {
                assert_eq!(diagnostic.code, Code::UnresolvedName);
                file.slice(diagnostic.primary.span)
            })
            .collect();
        anchors.sort_unstable();
        assert_eq!(
            anchors,
            [
                "anchor_3",
                "concrete.absent",
                "dataset",
                "dataset",
                "math.rule",
                "missing_axes",
                "missing_table",
            ]
        );
        let dataset = &program.artifacts["dataset"];
        let (path_lit, pin_span) = dataset.from.as_ref().expect("from pin");
        assert_eq!(path_lit.value, "data/dataset.table.json");
        assert_eq!(file.slice(*pin_span), "from \"data/dataset.table.json\"");
        assert_eq!(dataset.rows.map(|(count, _)| count), Some(1));
        assert_eq!(dataset.axes[0].dotted(), "missing_axes");
        assert_eq!(dataset.includes[0].dotted(), "math.rule");
    }

    fn resolve_with(entry: &str, modules: &[(&str, &str)]) -> (ResolvedProgram, Vec<String>) {
        let mut library: BTreeMap<String, Module> = std_modules()
            .iter()
            .map(|(name, source)| (name.clone(), parse_module(source)))
            .collect();
        let mut sources = vec![SourceFile::with_id(FileId(0), "entry.plumb", entry)];
        for (index, (name, text)) in modules.iter().enumerate() {
            let source =
                SourceFile::with_id(FileId(1 + index as u32), format!("{name}.plumb"), *text);
            library.insert((*name).to_string(), parse_module(&source));
            sources.push(source);
        }
        let (program, diagnostics) =
            resolve_program(&[parse_module(&sources[0])], &library, &BTreeSet::new());
        let rendered = diagnostics
            .iter()
            .map(|diagnostic| {
                let span = diagnostic.primary.span;
                let text = sources
                    .iter()
                    .find(|source| source.id == span.file)
                    .map_or("<std>", |source| source.slice(span));
                format!("{} {text}", diagnostic.code.as_str())
            })
            .collect();
        (program, rendered)
    }

    #[test]
    fn std_core_declares_each_built_in_unit_scale_once() {
        use plumb::syntax::ir::BASE_UNITS;

        let core = std_modules()["std.core"].text.clone();
        let (program, diagnostics) = resolve_with("", &[("std.core", &core)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        for &(symbol, name, dimension) in BASE_UNITS {
            let unit = &program.units[symbol];
            assert_eq!(unit.name, name);
            assert_eq!(unit.dimension, dimension);
            assert!(unit.scale.is_none());
        }
        let km = "  km \"kilometre\": m = 1e3 m \"SI prefix kilo.\"\n";
        let pc = "  pc \"parsec\": m = 648000 / pi * 1 AU \"IAU 2015 Resolution B2 exact definition.\"\n";
        for (from, to, expected) in [
            (km, "", "P0125 m \"SI 2019 base unit of length.\""),
            (
                km,
                "  km \"kilometre\": m = 1e3 m \"a\"\n  km \"kilometre\": m = 1e3 m \"b\"\n",
                "P0121 km",
            ),
            (
                km,
                "  km \"kilometre\": m = 1e3 m \"a\"\n  furlong = 201.168 m \"b\"\n",
                "P0124 furlong",
            ),
            (km, "  km \"kilometre\": m = 1e3 s \"a\"\n", "P0301 1e3 s"),
            (km, "  km \"kilometre\": m = -1e3 m \"a\"\n", "P0125 -1e3 m"),
            (
                km,
                "  km \"kilometre\": m = 1e3 m + 1 m \"a\"\n",
                "P0125 1e3 m + 1 m",
            ),
            (
                km,
                "  km \"kilometre\": m = sqrt(1e6) * 1 m \"a\"\n",
                "P0125 sqrt(1e6)",
            ),
            (km, "  km \"a\"\n", "P0125 km"),
            (
                "  kg \"SI 2019 base unit of mass.\"\n",
                "  kg = 1e3 g \"a\"\n",
                "P0125 kg",
            ),
            (pc, "  pc \"parsec\": m = 1e-3 kpc \"a\"\n", "P0330 pc"),
        ] {
            assert!(core.contains(from), "{from}");
            let edited = core.replacen(from, to, 1);
            let (_, diagnostics) = resolve_with("", &[("std.core", &edited)]);
            assert!(
                diagnostics.iter().any(|d| d == expected),
                "{to}: {diagnostics:?}"
            );
        }
        let inexact = core.replacen(
            "convention e_charge: C = 1.602176634e-19 C",
            "convention e_charge: C = sqrt(2) * 1.602176634e-19 C",
            1,
        );
        let library: BTreeMap<String, Module> = [("std.core".to_string(), {
            let source = SourceFile::with_id(FileId(1), "std.core.plumb", inexact.as_str());
            parse_module(&source)
        })]
        .into_iter()
        .collect();
        let entry = SourceFile::with_id(FileId(0), "entry.plumb", "");
        let (_, diagnostics) = resolve_program(&[parse_module(&entry)], &library, &BTreeSet::new());
        assert!(
            diagnostics.iter().any(|d| d.code.as_str() == "P0125"
                && d.message
                    .starts_with("convention `e_charge` used in a unit scale")),
            "{diagnostics:?}"
        );
        let (_, diagnostics) = resolve_with("unit km = 1e3 m \"a\"\n", &[]);
        assert_eq!(diagnostics, ["P0125 km"]);
        let (_, diagnostics) =
            resolve_with("import helper\n", &[("helper", "unit km = 1e3 m \"a\"\n")]);
        assert_eq!(diagnostics, ["P0125 km"]);
    }

    /// The unit declarations of std.core and the conventions they read, for fixtures standing in for it.
    fn core_unit_declarations() -> String {
        let core = &std_modules()["std.core"].text;
        let mut out = String::new();
        let mut inside = false;
        for line in core.lines() {
            inside |= line.starts_with("units {");
            if inside
                || [
                    "convention e_charge:",
                    "convention GM_sun:",
                    "convention G:",
                ]
                .iter()
                .any(|prefix| line.starts_with(prefix))
            {
                out.push_str(line);
                out.push('\n');
            }
            inside &= line != "}";
        }
        out
    }

    fn written(expr: &Expr) -> Vec<String> {
        let mut names = Vec::new();
        let mut expr = expr.clone();
        Paths {
            key: "",
            f: &mut |_: &str, path: &mut plumb::syntax::ast::Path| names.push(path.dotted()),
        }
        .expr(&mut expr);
        names
    }

    const RUNGS: &str = "import std.statistics

assumption stat.rung  : StatisticalModel
assumption calib.rung : CalibrationAndInstrument

role demo.cal   : Dimensionless
role demo.other : Dimensionless

convention zero_point : Dimensionless = 2

def calibrated(x : Dimensionless) = x + zero_point

measurement cal_a : demo.cal as Dimensionless {
  value calibrated(1)
  noise gaussian(sigma = 1) assuming stat.rung
  assuming calib.rung
}

measurement unrelated : demo.other as Dimensionless {
  value 7
  noise gaussian(sigma = 1) assuming stat.rung
}

scope rungs.audit {
  open rung_gap \"Unmeasured\"
}
";

    #[test]
    fn selected_theory_alias_names_its_prediction_groups() {
        let model = "role demo.a\ntheory T { predict g { demo.a = 1 } }";
        let entry = "import models (T as U, demo.a)\nmeasurement o : demo.a = 1 +- 1\ncompare c : o ~ U.g by gaussian_ldlt";
        let (program, diagnostics) = resolve_with(entry, &[("models", model)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(written(&program.compares["c"].model), ["T.g"]);
    }

    #[test]
    fn selective_import_loads_the_same_module_items_the_selection_refers_to() {
        let (program, diagnostics) = resolve_with("import rungs (cal_a)\n", &[("rungs", RUNGS)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.observables.contains_key("cal_a"));
        assert!(program.defs.contains_key("calibrated"));
        assert!(program.conventions.contains_key("zero_point"));
        for assumption in ["stat.rung", "calib.rung"] {
            assert!(program.assumptions.contains_key(assumption));
        }
        assert_eq!(
            program.symbol_origins["zero_point"],
            ("rungs".to_string(), "zero_point".to_string())
        );
        // The role the selection records comes along; nothing it does not refer to does.
        assert!(program.roles.contains_key("demo.cal"));
        assert!(!program.roles.contains_key("demo.other"));
        assert!(!program.observables.contains_key("unrelated"));
        assert!(program.scopes.is_empty() && program.open_obligations.is_empty());

        let (_, diagnostics) = resolve_with(
            "import rungs (cal_a)\ndef twice = 2 * unrelated\n",
            &[("rungs", RUNGS)],
        );
        assert_eq!(diagnostics, ["P0120 unrelated"]);
        let (_, diagnostics) = resolve_with("import rungs (cal_b)\n", &[("rungs", RUNGS)]);
        assert_eq!(diagnostics, ["P0120 cal_b"]);
    }

    #[test]
    fn selective_import_ignores_module_items_shadowed_by_local_binders() {
        for (selected, declarations) in [
            ("f", "def f(x : Dimensionless) = x + 1"),
            ("f", "def f = let x = 2 in x + 1"),
            (
                "f",
                "table samples (v)\n  | first => 1\ndef f = sum(x in samples, x[\"v\"])",
            ),
            (
                "f",
                "table samples (v)\n  | first => 1\ndef f = prod(x in samples, x[\"v\"])",
            ),
            ("f", "def f = integral(x in range(0, 1), x + 1)"),
            (
                "c",
                "claim c : forall x in [0, 1], x >= 0 by interval_enclosure",
            ),
            (
                "c",
                "claim c : exists x in [0, 1], x >= 0 by interval_enclosure",
            ),
            (
                "T",
                "role demo.r : Dimensionless\ntheory T { predict demo.r(x) = x }",
            ),
            (
                "T",
                "role demo.r : Dimensionless\ntheory T { param x : Dimensionless\n def shifted = x + 1\n predict demo.r = shifted }\ndef shifted = missing_shifted",
            ),
            (
                "T",
                "role demo.r : Dimensionless\ntheory Parent { param x : Dimensionless }\ntheory T extends Parent { predict demo.r = x }",
            ),
            (
                "r",
                "role demo.input : Dimensionless\nrole demo.output : Dimensionless\nrule r : (demo.input) -> demo.output { demo.output(x) = x }",
            ),
            (
                "obs",
                "role demo.r : Dimensionless\nmeasurement obs : demo.r { value 2\n transform x => x + 1 }",
            ),
        ] {
            let module = format!("def x = missing_x\n{declarations}\n");
            let (program, diagnostics) =
                resolve_with(&format!("import m ({selected})\n"), &[("m", &module)]);
            assert!(diagnostics.is_empty(), "{declarations}\n{diagnostics:?}");
            assert!(!program.defs.contains_key("x"), "{declarations}");
            assert!(!program.defs.contains_key("shifted"), "{declarations}");
        }

        let module = "role demo.r : Dimensionless
measurement x : demo.r { value missing_x }
def f(x : Dimensionless) = x + 1";
        let (program, diagnostics) = resolve_with("import m (f)", &[("m", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let loaded: Vec<_> = program
            .symbol_origins
            .values()
            .filter(|(module, _)| module == "m")
            .map(|(_, name)| name.as_str())
            .collect();
        assert_eq!(loaded, ["f"]);
    }

    #[test]
    fn selective_import_distinguishes_module_qualification_from_item_members() {
        let module = "import other_mod
def other_mod = missing_local
theory T { def member = 2 }
def helper = 4
def f = T.member + other_mod.offset + m.helper";
        let (program, diagnostics) = resolve_with(
            "import m (f)",
            &[("m", module), ("other_mod", "def offset = 3")],
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.theories.contains_key("T"));
        assert!(!program.defs.contains_key("other_mod"));
        assert_eq!(
            written(&program.defs["f"].def.body),
            ["T.member", "offset", "helper"]
        );
    }

    #[test]
    fn selective_import_keeps_transitive_dependencies_that_determine_a_conflict() {
        use plumb::check::{MemoryStore, check_with_modules};
        use plumb::domain::{ConflictKind, Disposition, Outcome};

        let source = SourceFile::new(
            "entry.plumb",
            "import m (f)
claim c : f == 3 by exact_rational",
        );
        let module = SourceFile::new(
            "m.plumb",
            "def x = 4
def g = let x = x in x + 1
def f = g",
        );
        let report = check_with_modules(
            &[source],
            &BTreeMap::from([("m".to_string(), module)]),
            &MemoryStore::default(),
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(matches!(
            report.findings["c"].disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::ExactWitness,
                    ..
                },
            }
        ));
    }

    #[test]
    fn selective_import_keeps_inputs_named_only_in_lineage() {
        let module = "role demo.r : Dimensionless
convention calibration : Dimensionless = 1
measurement raw : demo.r = 4 +- 1
prediction adjusted : demo.r {
  value 3
  derived from raw, calibration
}";
        let (program, diagnostics) = resolve_with("import m (adjusted)", &[("m", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.observables.contains_key("raw"));
        assert!(program.conventions.contains_key("calibration"));
    }

    #[test]
    fn selective_import_brings_the_roles_an_item_or_its_axis_manifest_names() {
        let module = "role spectrum.flux  : mag
role spectrum.width : Dimensionless
role flux : mag
artifact bins : Axes from \"bins.json\" rows 2
measurement binned : Vector[bins, mag] {
  value 1 mag
}
measurement total : spectrum.flux {
  value 1 mag
}
";
        // A scalar names its role; nothing else of the module is needed.
        let (program, diagnostics) =
            resolve_with("import spectra (total)\n", &[("spectra", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.roles.contains_key("spectrum.flux"));
        assert!(!program.roles.contains_key("spectrum.width"));
        // A vector's rows name their roles inside the manifest's bytes, so every role travels with it.
        let (program, diagnostics) =
            resolve_with("import spectra (binned)\n", &[("spectra", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        for role in ["spectrum.flux", "spectrum.width"] {
            assert!(program.roles.contains_key(role), "{role}");
            assert_eq!(program.canonical_role(role), Some(role));
        }
        assert_eq!(program.axes_role("spectrum.flux"), Ok("spectrum.flux"));
        assert_eq!(program.axes_role("width"), Ok("spectrum.width"));
        assert_eq!(program.axes_role("flux"), Ok("flux"));
        for misspelled in ["WIDTH", "spectrum.WIDTH"] {
            assert_eq!(
                program.axes_role(misspelled),
                Err(plumb::syntax::ir::AxesRoleError::CaseMismatch(
                    BTreeSet::from(["spectrum.width".to_owned()])
                ))
            );
        }
        assert_eq!(
            program.axes_role("other.flux"),
            Err(plumb::syntax::ir::AxesRoleError::Undeclared)
        );
    }

    #[test]
    fn dotted_selections_load_only_selected_exports_and_their_dependencies() {
        let module = r#"role cosmo.drag_horizon : Mpc
role cosmo.hubble_constant : km/s/Mpc
assumption regime.drag : RegimeApproximation
scope cosmo.survey {
  open foreground "foreground"
}
artifact unused : Axes from "unused.json" rows 1
"#;
        let entry = "import cosmos (cosmo.drag_horizon as rd, cosmo.hubble_constant, regime.drag as drag, cosmo.survey)\n";
        let file = SourceFile::new("entry", entry);
        assert_eq!(
            plumb::syntax::parser::format(&parse_module(&file), &file),
            entry
        );
        let (p, diagnostics) = resolve_with(entry, &[("cosmos", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(p.symbol_origins["rd"].1, "cosmo.drag_horizon");
        assert!(p.roles.contains_key("cosmo.hubble_constant"));
        assert!(p.assumptions.contains_key("drag"));
        assert!(p.scopes.contains_key("cosmo.survey"));
        assert!(p.artifacts.is_empty());
        for (selection, expected) in [
            ("cosmo.unknown", "P0120 cosmo.unknown"),
            (
                "cosmo.drag_horizon as rd, cosmo.hubble_constant as rd",
                "P0121 rd",
            ),
        ] {
            let (_, diagnostics) = resolve_with(
                &format!("import cosmos ({selection})"),
                &[("cosmos", module)],
            );
            assert_eq!(diagnostics, [expected]);
        }
    }

    #[test]
    fn dotted_imports_in_library_modules_keep_aliases_local_and_artifacts_unloaded() {
        let cosmos = r#"role cosmo.horizon : Mpc
artifact unrelated : Axes from "unrelated.json" rows 3"#;
        let survey =
            "import cosmos (cosmo.horizon as rd)\nmeasurement ruler : rd {\n  value 1 Mpc\n}";
        let library = [("cosmos", cosmos), ("survey", survey)];
        for entry in ["import survey", "import survey (ruler)"] {
            let (p, diagnostics) = resolve_with(&format!("{entry}\nrole rd : mag"), &library);
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
            assert!(p.artifacts.is_empty());
            let Type::Named { args, .. } = &p.observables["ruler"].ty else {
                panic!("scalar observable")
            };
            assert!(
                matches!(args.first(), Some(TypeArg::Name(role)) if role.dotted() == "cosmo.horizon")
            );
        }
    }

    #[test]
    fn an_import_alias_of_a_role_denotes_the_role_itself() {
        let module = "role reach : Mpc
measurement far : reach {
  value 1 Mpc
}
theory ruler {
  param d : Mpc
  predict reach = d
}
";
        let entry = "import lengths (far, reach as span, ruler)
measurement near : span {
  value 2 Mpc
}
theory rod {
  param d : Mpc
  predict span = d
}
";
        // Selected under an alias, the role is keyed by the alias, in the entry and in the library.
        let (program, diagnostics) = resolve_with(entry, &[("lengths", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.roles.keys().any(|key| key == "span"));
        assert!(!program.roles.contains_key("reach"));
        assert_eq!(
            program.symbol_origins["span"],
            ("lengths".to_string(), "reach".to_string())
        );
        let targets = |program: &ResolvedProgram, role: &str| {
            for observable in ["far", "near"] {
                let Type::Named { args, .. } = &program.observables[observable].ty else {
                    panic!("scalar type");
                };
                let [TypeArg::Name(written), TypeArg::Unit(_)] = args.as_slice() else {
                    panic!("role and inferred unit: {args:?}");
                };
                assert_eq!(written.dotted(), role, "{observable}");
            }
            // The selected theory brought its bridge, and both bridges target the one role.
            for bridge in ["ruler.reach", "rod.span"] {
                assert_eq!(program.bridges[bridge].targets[0].dotted(), role);
                assert_eq!(program.bridges[bridge].arms[0].label.dotted(), role);
            }
        };
        targets(&program, "span");

        // Loaded under its own name as well, the alias denotes the role by its own key.
        let both = format!(
            "import lengths\n{}",
            entry.replace("far, reach as span, ruler", "reach as span")
        );
        let (program, diagnostics) = resolve_with(&both, &[("lengths", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(
            program.symbol_origins["span"],
            program.symbol_origins["reach"]
        );
        assert_eq!(program.canonical_role("span"), Some("reach"));
        assert_eq!(program.canonical_role("reach"), Some("reach"));
        targets(&program, "reach");
    }

    #[test]
    fn rule_validity_resolves_input_aliases_and_rejects_ambiguous_leaves() {
        let module = "role demo.elapsed: s
role demo.result: Dimensionless
rule response: (demo.elapsed) -> demo.result
  valid when elapsed >= 0 s
  = elapsed / 1 s
";
        for entry in [
            "import clock (response)",
            "import clock (response, demo.elapsed as duration)",
        ] {
            let (program, diagnostics) = resolve_with(entry, &[("clock", module)]);
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
            let rule = &program.reductions["response"];
            let ExprKind::Chain { first, .. } = &rule.valid_when[0].kind else {
                panic!("comparison predicate");
            };
            let ExprKind::Name(path) = &first.kind else {
                panic!("input role");
            };
            assert_eq!(path.role_ref(), Some(rule.inputs[0].dotted().as_str()));
        }
        let collision = "role demo.elapsed: s
role demo.duration: s
role demo.result: Dimensionless
rule response: (demo.elapsed, demo.duration) -> demo.result
  valid when elapsed >= 0 s
  valid when duration >= 1 s
  = elapsed / duration
";
        let (program, diagnostics) = resolve_with(
            "import clock (response, demo.elapsed as duration)",
            &[("clock", collision)],
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let rule = &program.reductions["response"];
        for (predicate, input) in rule.valid_when.iter().zip(&rule.inputs) {
            assert_eq!(predicate.rule_input_bound().unwrap().role, input.dotted());
        }
        let (_, diagnostics) = resolve_with(
            "import clock (response, demo.elapsed as duration)",
            &[(
                "clock",
                &module.replace("valid when elapsed", "valid when duration"),
            )],
        );
        assert_eq!(diagnostics, ["P0120 duration"]);
        let ambiguous = "role a.elapsed: s
role b.elapsed: s
role demo.result: Dimensionless
rule response: (a.elapsed, b.elapsed) -> demo.result
  valid when elapsed >= 0 s
  = a.elapsed / 1 s
";
        let (_, diagnostics) = resolve_with(ambiguous, &[]);
        assert_eq!(diagnostics, ["P0120 elapsed"]);
        let (_, diagnostics) = resolve_with(
            &ambiguous.replace("valid when elapsed", "valid when b.elapsed"),
            &[],
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn selective_import_brings_the_fiducial_template_of_a_conditioned_observable() {
        let module = "assumption regime.fit : RegimeApproximation
role demo.x : Dimensionless
prediction template : demo.x as Dimensionless {
  value 10
  derived from benchmark.template
  conditioned on shared_fit requires regime.fit
}
inference fitted : demo.x as Dimensionless {
  value 10
  conditioned on shared_fit requires regime.fit
    valid when abs(predicted / fiducial - 1) <= 0.1
}
prediction other_template : demo.x as Dimensionless {
  value 1000
  derived from benchmark.other
  conditioned on other_fit requires regime.fit
}
";
        let (program, diagnostics) = resolve_with("import fits (fitted)\n", &[("fits", module)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let from_fits: Vec<&String> = program
            .observables
            .keys()
            .filter(|key| program.symbol_origins[*key].0 == "fits")
            .collect();
        assert_eq!(from_fits, ["fitted", "template"]);
    }

    #[test]
    fn selected_item_keeps_its_module_dependencies_behind_entry_names_and_aliases() {
        // The entry owns `zero_point` and `calibrated`; the selection still reads the module's own.
        let (program, diagnostics) = resolve_with(
            "import rungs (cal_a as anchor, calibrated as shift)
convention zero_point : Dimensionless = 100
def calibrated(x : Dimensionless) = x
",
            &[("rungs", RUNGS)],
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let Stage::Value(value) = &program.observables["anchor"].stages[0].node else {
            panic!("value stage");
        };
        assert_eq!(written(value), ["shift"]);
        assert_eq!(
            written(&program.defs["shift"].def.body),
            ["x", "rungs::zero_point"]
        );
        assert_eq!(written(&program.defs["calibrated"].def.body), ["x"]);
        assert_eq!(
            program.symbol_origins["rungs::zero_point"],
            ("rungs".to_string(), "zero_point".to_string())
        );
        assert_eq!(
            program.symbol_origins["zero_point"].0, ENTRY,
            "{:?}",
            program.symbol_origins
        );
        assert!(!program.defs.contains_key("rungs::calibrated"));
    }

    #[test]
    fn min_and_max_are_binary_functions_only() {
        for op in ["min", "max"] {
            let (_, diagnostics) = resolve_with(&format!("def f = {op}(1, 2)"), &[]);
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
            let (_, diagnostics) = resolve_with(&format!("def f = {op}(i in range(3), i)"), &[]);
            assert!(
                diagnostics.contains(&format!("P0120 {op}")),
                "{diagnostics:?}"
            );
        }
    }

    const EVERYWHERE: &str = "assumption a.one : StatisticalModel
role ro.v : Dimensionless
artifact ax : Axes from \"ax.json\" rows 1
artifact cov : Matrix from \"cov.json\" axes ax includes nu
table tab (v)
  | r => k
nuisance nu : Dimensionless ~ gaussian(sigma = k)
  assuming a.one
convention k : Dimensionless = 2
bounded bd : abs(delta) <= k
  assuming a.one
measurement obs : Vector[ax, Dimensionless] {
  value tab[\"v\"] * k
  shared nu along ones
  shared bd along ones
  noise gaussian(sigma = k + bd) assuming a.one
  select mask covariate tab[\"v\"] > 0
}
inference inf : Vector[ax, Dimensionless] {
  value obs * g(k)
  conditioned on fiducial requires a.one
  derived from obs, cl
}
def g(x : Dimensionless) = k * x + tab.r
def local_binder(k : Dimensionless) = k + 1
theory th {
  param p : Dimensionless
  assume a.one
  def f(x : Dimensionless) = x * k + g(p)
  predict ro.v = p * k + f(k) + th.p
    assuming a.one
}
condition cond(T : Theory) = forall row in tab, T.f(row[\"v\"]) >= k
claim cl : forall x in (0, k), invariant th.ro.v under (p) -> (p * k)
  by exact_scaling
claim certified : g(1) == k
  by lean \"proof.lean\"
compare cmp : obs, inf ~ th.ro.v
  at p = k
  assuming a.one
  by gaussian_ldlt
scope sc.one {
  check cl after cmp, gap
  open gap \"Unmeasured\"
}
";

    #[test]
    fn library_references_keep_their_meaning_when_the_entry_declares_every_name() {
        let hidden = [
            "a.one",
            "ro.v",
            "ax",
            "cov",
            "tab",
            "nu",
            "k",
            "bd",
            "obs",
            "inf",
            "th",
            "g",
            "th.ro.v",
            "cond",
            "cl",
            "certified",
            "cmp",
            "sc.one",
            "gap",
        ];
        let mut entry =
            String::from("assumption a.one : MathematicalPremise\nrole ro.v : Dimensionless\n");
        for name in hidden {
            if name == "th" {
                entry.push_str("theory th { predict ro.v = 1 }\n");
            } else if !name.contains('.') && name != "gap" {
                entry.push_str(&format!("def {name} = 1\n"));
            }
        }
        entry.push_str("scope sc.one {\n  open gap \"Entry gap\"\n}\n");
        // The fixture stands in for the prelude, the one module whose every name yields to the entry.
        let prelude = format!("{EVERYWHERE}{}", core_unit_declarations());
        let (mut program, diagnostics) = resolve_with(&entry, &[(PRELUDE, &prelude)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");

        for name in hidden {
            let key = format!("std::core::{name}");
            assert!(
                program.symbol_origins.get(&key) == Some(&(PRELUDE.to_string(), name.to_string()))
                    || program.open_obligations.contains_key(&key),
                "{name}"
            );
        }
        let origins = program.symbol_origins.clone();
        let mut library_paths = 0;
        for_each_path(&mut program, &mut |key, path| {
            let entry_item = origins.get(key).is_none_or(|(module, _)| module == ENTRY);
            let first = path.segments[0].text.as_str();
            if entry_item {
                assert!(!first.starts_with("std::"), "`{key}` reads `{first}`");
            } else if key != "local_binder" {
                library_paths += 1;
                assert!(
                    !hidden.contains(&first) && !hidden.contains(&path.dotted().as_str()),
                    "`{key}` still reads the entry's `{}`",
                    path.dotted()
                );
            }
        });
        assert!(library_paths > 40, "{library_paths}");

        assert_eq!(
            program.bridges["std::core::th.ro.v"].theory,
            "std::core::th"
        );
        let bridge = &program.bridges["std::core::th.ro.v"];
        assert_eq!(bridge.targets[0].dotted(), "std::core::ro.v");
        assert_eq!(bridge.arms[0].label.dotted(), "std::core::ro.v");
        assert_eq!(bridge.grants[0].dotted(), "std::core::a.one");
        assert_eq!(
            written(&program.bridges["std::core::th.ro.v"].arms[0].body),
            ["p", "std::core::k", "f", "std::core::k", "std::core::th.p"]
        );
        assert_eq!(
            written(&program.defs["std::core::g"].def.body),
            ["std::core::k", "x", "std::core::tab.r"]
        );
        // A parameter that shares a hidden name is still the parameter.
        assert_eq!(written(&program.defs["local_binder"].def.body), ["k"]);
        assert_eq!(
            program.open_obligations["std::core::gap"].scope,
            "std::core::sc.one"
        );
        assert_eq!(program.open_obligations["gap"].scope, "sc.one");
        assert!(program.entry_obligations.contains("gap"));
        assert!(!program.entry_obligations.contains("std::core::gap"));
    }

    #[test]
    fn qualified_names_reach_library_symbols_under_either_key() {
        let source = "import lib
role demo.c : m/s
measurement measured : demo.c as m/s {
  value 1 m/s
}
compare c : measured ~ model
  by gaussian_ldlt
def h = 5
def light_metres = std.core.c * 1 s
def planck = std.core.h
def boltzmann = std.core.k_B
def shifted = lib.g(1) + lib.th.p + lib.tab.r
theory model {
  param v : m/s
  assume lib.a.one
}
";
        let (program, diagnostics) = resolve_with(source, &[("lib", EVERYWHERE)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(program.conventions.contains_key("std::core::c"));
        assert!(!program.conventions.contains_key("c"));
        assert!(program.compares.contains_key("c"));
        assert_eq!(
            written(&program.defs["light_metres"].def.body),
            ["std::core::c"]
        );
        assert_eq!(written(&program.defs["planck"].def.body), ["std::core::h"]);
        assert_eq!(written(&program.defs["boltzmann"].def.body), ["k_B"]);
        assert_eq!(
            written(&program.defs["shifted"].def.body),
            ["g", "th.p", "tab.r"]
        );
        assert_eq!(program.theories["model"].grants[0].dotted(), "a.one");
        // `std.core` reads its own `h` wherever the entry's definition sits.
        assert_eq!(
            written(&program.conventions["hbar"].value),
            ["std::core::h", "@builtin:pi"]
        );

        for (reference, anchor) in [
            ("c", "c"),
            ("std.core.missing", "std.core.missing"),
            ("nowhere.c", "nowhere.c"),
            ("std.core.c.member", "std.core.c.member"),
        ] {
            let source = format!(
                "compare c : speed ~ light\n  by gaussian_ldlt\ndef broken = 2 * {reference}\n"
            );
            let (_, diagnostics) = resolve_with(&source, &[]);
            assert!(
                diagnostics.contains(&format!("P0120 {anchor}")),
                "{reference}: {diagnostics:?}"
            );
            assert!(!diagnostics.iter().any(|d| d.starts_with("P0121")));
        }
    }

    #[test]
    fn duplicates_within_one_scope_stay_duplicates() {
        let twice = "def k = 1\n";
        // The entry declares what it also selects, under the selection's local name.
        for (import, anchor) in [("import lib (k)", "k"), ("import lib (g as k)", "k")] {
            let (_, diagnostics) =
                resolve_with(&format!("{import}\n{twice}"), &[("lib", EVERYWHERE)]);
            assert_eq!(diagnostics, [format!("P0121 {anchor}")]);
        }
        let (_, diagnostics) = resolve_with("import lib (k, g as k)\n", &[("lib", EVERYWHERE)]);
        assert_eq!(diagnostics, ["P0121 k"]);
        let other = "convention k : Dimensionless = 3\n";
        for entry in [
            "import lib\ndef k = 1\n",
            "import lib\nimport other (k)\n",
            "import lib\nimport other\n",
            "import lib\nimport other\ndef k = 1\n",
        ] {
            let (_, diagnostics) = resolve_with(entry, &[("lib", EVERYWHERE), ("other", other)]);
            assert!(diagnostics.is_empty(), "{entry}: {diagnostics:?}");
        }

        // The prelude yields to a selection's local name as it does to a declaration.
        let (program, diagnostics) = resolve_with("import other (k as c)\n", &[("other", other)]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(program.symbol_origins["c"].0, "other");
        assert_eq!(program.symbol_origins["std::core::c"].0, PRELUDE);
    }

    #[test]
    fn nested_duplicates_point_at_the_first_name_in_their_own_namespace() {
        let file = SourceFile::new(
            "duplicates.plumb",
            r#"
table samples (a, a)
  | row => 0, 0
  | row => 1, 1
theory candidate {
  param term : Dimensionless
  def term = 0
  def other(u : Dimensionless, u : Dimensionless) = u
}
def global(p : Dimensionless, p : Dimensionless) = p
condition bound(x : Dimensionless, x : Dimensionless) = x >= 0
"#,
        );
        let (_, diagnostics) = resolve_modules(&[parse_module(&file)]);
        let names: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| {
                assert_eq!(diagnostic.code, Code::DuplicateDefinition);
                let name = file.slice(diagnostic.primary.span);
                let [first] = diagnostic.secondary.as_slice() else {
                    panic!("{diagnostic:?}");
                };
                assert_eq!(file.slice(first.span), name);
                assert!(first.span.start < diagnostic.primary.span.start);
                name
            })
            .collect();
        assert_eq!(names, ["a", "row", "term", "u", "p", "x"]);
    }
}
