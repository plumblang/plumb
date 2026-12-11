mod folds;

mod tests {
    use plumb::evaluate::graph::*;
    use plumb::syntax::diag::Code;
    use plumb::syntax::diag::Diagnostic;
    use plumb::syntax::parser::parse;
    use plumb::syntax::resolve::{resolve_modules, resolve_program};
    use plumb::syntax::span::{FileId, SourceFile};
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;

    fn cycles(text: &str) -> (SourceFile, Vec<Diagnostic>) {
        let file = SourceFile::with_id(FileId(0), "cycle.plumb", text);
        let parsed = parse(&file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (program, diags) = resolve_modules(&[parsed.module]);
        assert!(diags.is_empty(), "{diags:?}");
        (file.clone(), check_cycles(&program))
    }

    fn one_cycle(text: &str, anchor: &str, members: &[&str]) {
        let (file, diags) = cycles(text);
        let [diag] = diags.as_slice() else {
            panic!("expected one cycle: {diags:?}");
        };
        assert_eq!(diag.code, Code::DependencyCycle);
        assert_eq!(diag.code.as_str(), "P0330");
        assert_eq!(file.slice(diag.primary.span), anchor, "{}", diag.message);
        for m in members {
            assert!(diag.message.contains(m), "{} lacks {m}", diag.message);
        }
    }

    #[test]
    fn acyclic_examples_have_no_cycles() {
        for text in [
            include_str!("../../../../examples/cosmology/desi_bao.plumb"),
            include_str!("../../../../examples/cosmology/rotation_curve.plumb"),
            include_str!("../../../../examples/cosmology/sn_photometry.plumb"),
            include_str!("../../../../examples/particle/muon_g2.plumb"),
        ] {
            assert!(cycles(text).1.is_empty());
        }
    }

    #[test]
    fn def_recursion_is_a_cycle() {
        one_cycle("def f = 1 + f\n", "f", &["def `f` -> def `f`"]);
        one_cycle(
            "def ping(x : Dimensionless) = pong(x)\ndef pong(x : Dimensionless) = 2 * ping(x)\n",
            "pong",
            &["def `ping` -> def `pong` -> def `ping`"],
        );
    }

    #[test]
    fn shadowing_parameters_are_not_references() {
        assert!(
            cycles("def f(f : Dimensionless) = f + 1\ndef g = sum(g in range(0, 3), g)\n")
                .1
                .is_empty()
        );
    }

    #[test]
    fn theory_and_bridge_arm_recursion_are_cycles() {
        one_cycle(
            "theory t {\n  param a : Dimensionless\n  def p = q + a\n  def q = t.p\n}\n",
            "q",
            &["def `t.p`", "def `t.q`"],
        );
    }

    #[test]
    fn value_and_lineage_cycles_are_reported() {
        let base = "assumption stat.g : StatisticalModel\n";
        one_cycle(
            &format!(
                "{base}role demo.a : Dimensionless\nmeasurement a : demo.a as Dimensionless {{\n  value b + 1\n  noise gaussian(sigma = 1) assuming stat.g\n}}\nmeasurement b : demo.a as Dimensionless {{\n  value a - 1\n  noise gaussian(sigma = 1) assuming stat.g\n}}\n"
            ),
            "b",
            &["observable `a`", "observable `b`"],
        );
        one_cycle(
            &format!(
                "{base}role demo.a : Dimensionless\nprediction a : demo.a as Dimensionless {{\n  value 1\n  derived from b\n}}\nprediction b : demo.a as Dimensionless {{\n  value 2\n  derived from a\n}}\n"
            ),
            "b",
            &["observable `a` -> observable `b` -> observable `a`"],
        );
    }

    const CROSSED: &str = "assumption stat.g : StatisticalModel
role demo.xa : Dimensionless
measurement xa : demo.xa as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.g
  derived from cmp_b
}
role demo.xb : Dimensionless
measurement xb : demo.xb as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.g
  derived from cmp_a
}
theory tx {
  param a : Dimensionless
  def uses = 0 * xa
  predict demo.oa = a
}
theory ty {
  param b : Dimensionless
  def uses = 0 * xb
  predict demo.ob = b
}
role demo.oa : Dimensionless
measurement oa : demo.oa as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from tx
}
role demo.ob : Dimensionless
measurement ob : demo.ob as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from ty
}
compare cmp_a : oa ~ tx.demo.oa
  at a = 1
  by gaussian_ldlt
compare cmp_b : ob ~ ty.demo.ob
  at b = 1
  by gaussian_ldlt
";

    #[test]
    fn lineage_cycles_through_theories_are_reported() {
        one_cycle(
            CROSSED,
            "xa",
            &[
                "theory `tx`",
                "def `tx.uses`",
                "theory `ty`",
                "observable `xa`",
            ],
        );
        let acyclic = CROSSED.replace("  derived from cmp_a\n", "");
        assert!(cycles(&acyclic).1.is_empty());
    }

    #[test]
    fn lineage_cycles_through_bridges_are_reported() {
        let routed = CROSSED
            .replace("  def uses = 0 * xa\n", "")
            .replace("  def uses = 0 * xb\n", "")
            .replace("derived from tx", "derived from tx.demo.oa")
            .replace("derived from ty", "derived from ty.demo.ob")
            .replace(
                "  predict demo.oa = a\n",
                "  predict demo.oa = a + 0 * xa\n",
            )
            .replace(
                "  predict demo.ob = b\n",
                "  predict demo.ob = b + 0 * xb\n",
            );
        one_cycle(
            &routed,
            "xa",
            &[
                "prediction `tx.demo.oa`",
                "prediction arm `tx.demo.oa.demo.oa`",
                "observable `xb`",
            ],
        );
        let model_only = routed
            .replace("  derived from tx.demo.oa\n", "")
            .replace("  derived from ty.demo.ob\n", "");
        one_cycle(
            &model_only,
            "xa",
            &["obligation `cmp_a` -> prediction `tx.demo.oa`"],
        );
        let acyclic = routed.replace(
            "  predict demo.ob = b + 0 * xb\n",
            "  predict demo.ob = b\n",
        );
        assert!(cycles(&acyclic).1.is_empty());
    }

    #[test]
    fn scope_after_cycles_are_reported() {
        let src = "assumption stat.g : StatisticalModel\nrole demo.a : Dimensionless\nmeasurement a : demo.a as Dimensionless {\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n}\ntheory t {\n  param m : Dimensionless\n  predict tb {\n    demo.a = m\n  }\n}\ncompare c1 : a ~ t.tb\n  at m = 1\n  by gaussian_ldlt\ncompare c2 : a ~ t.tb\n  at m = 1\n  by gaussian_ldlt\nscope s {\n  check c1 after c2\n  check c2 after c1\n}\n";
        one_cycle(
            src,
            "c2",
            &["obligation `c1` -> obligation `c2` -> obligation `c1`"],
        );
        let selfloop = src.replace("after c2\n  check c2 after c1", "after c1");
        one_cycle(&selfloop, "c1", &["obligation `c1` -> obligation `c1`"]);
    }

    fn import_cycles(modules: &[(&str, &str)]) -> Vec<Diagnostic> {
        let entry = SourceFile::with_id(FileId(0), "main.plumb", "import m.a\n");
        let library: BTreeMap<String, plumb::syntax::ast::Module> = modules
            .iter()
            .enumerate()
            .map(|(i, (name, text))| {
                let file = SourceFile::with_id(FileId(1 + i as u32), *name, *text);
                (name.to_string(), parse(&file).module)
            })
            .collect();
        let (program, diags) = resolve_program(&[parse(&entry).module], &library, &BTreeSet::new());
        assert!(diags.is_empty(), "{diags:?}");
        check_cycles(&program)
    }

    #[test]
    fn import_cycles_of_two_and_three_modules() {
        let two = import_cycles(&[("m.a", "import m.b\n"), ("m.b", "import m.a\n")]);
        let [diag] = two.as_slice() else {
            panic!("{two:?}");
        };
        assert_eq!(diag.code, Code::DependencyCycle);
        assert!(
            diag.message
                .contains("module `m.a` -> module `m.b` -> module `m.a`")
        );
        let three = import_cycles(&[
            ("m.a", "import m.b\n"),
            ("m.b", "import m.c\n"),
            ("m.c", "import m.a\n"),
        ]);
        let [diag] = three.as_slice() else {
            panic!("{three:?}");
        };
        assert!(
            diag.message
                .contains("module `m.a` -> module `m.b` -> module `m.c` -> module `m.a`"),
            "{}",
            diag.message
        );
        assert!(import_cycles(&[("m.a", "import m.b\n"), ("m.b", "")]).is_empty());
    }

    #[test]
    fn deep_chains_do_not_exhaust_the_stack() {
        let mut src = String::from("def d0 = d4999\n");
        for k in 1..5000 {
            src.push_str(&format!("def d{k} = d{}\n", k - 1));
        }
        let file = SourceFile::with_id(FileId(0), "deep.plumb", src);
        let (program, _) = resolve_modules(&[parse(&file).module]);
        let diags = std::thread::Builder::new()
            .stack_size(256 << 10)
            .spawn(move || check_cycles(&program))
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].secondary.len(), 4999);
    }

    #[test]
    fn tarjan_finds_components_iteratively() {
        let adj = vec![vec![1], vec![2], vec![0, 3], vec![3], vec![]];
        let mut sccs = tarjan(&adj);
        sccs.sort();
        assert_eq!(sccs, vec![vec![0, 1, 2], vec![3], vec![4]]);
    }

    #[test]
    fn leaf_overlap_covers_whole_tables() {
        let col = DataLeaf::TableColumn {
            artifact_sha256: "s".into(),
            column: "v".into(),
        };
        let whole = DataLeaf::TableWhole {
            artifact_sha256: "s".into(),
        };
        let other = DataLeaf::TableColumn {
            artifact_sha256: "s".into(),
            column: "w".into(),
        };
        assert!(col.overlaps(&whole) && whole.overlaps(&other) && !col.overlaps(&other));
    }

    #[test]
    fn invariant_claim_target_participates_in_cycles() {
        let cyclic = r#"
theory th {
  param a : Dimensionless
  param b : Dimensionless
  def uses = x
  predict demo.x = a * b
}

role demo.x : Dimensionless
measurement x : demo.x as Dimensionless {
  value 1
  derived from scaling
}

claim scaling : forall s in (0, inf), invariant th.demo.x under (a, b) -> (s * a, b / s)
  by exact_scaling
"#;
        let file = SourceFile::with_id(FileId(0), "inv_cycle.plumb", cyclic);
        let (program, _) = resolve_modules(&[parse(&file).module]);
        let diags = check_cycles(&program);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, Code::DependencyCycle);

        let acyclic = cyclic.replace("  derived from scaling\n", "");
        let file = SourceFile::with_id(FileId(0), "inv_acyclic.plumb", acyclic);
        let (program, _) = resolve_modules(&[parse(&file).module]);
        assert!(check_cycles(&program).is_empty());
    }
}
