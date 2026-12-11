mod tests {
    use num_bigint::BigUint;
    use plumb::check::{MemoryStore, prepare};
    use plumb::evaluate::lean::*;
    use plumb::syntax::ast::*;
    use plumb::syntax::ir::Dim;
    use plumb::syntax::ir::ElaboratedProgram;
    use plumb::syntax::span::SourceFile;
    use std::collections::BTreeMap;

    fn program(source: &str) -> ElaboratedProgram {
        prepare(
            &[SourceFile::new("lean.plumb", source)],
            &BTreeMap::new(),
            &MemoryStore::default(),
            None,
        )
        .unwrap_or_else(|errors| panic!("{source}\n{errors:?}"))
        .program
    }

    fn goal(declarations: &str, prop: &str) -> Result<LeanGoal, String> {
        let source = format!("{declarations}\nclaim demo : {prop} by lean \"proof.lean\"\n");
        let program = program(&source);
        lower(&program, &program.resolved.claims["demo"]).map_err(|err| err.to_string())
    }

    #[test]
    fn lowering_certifies_rational_guards_and_hashes_their_dependencies() {
        let declarations = "def cutoff = 1\ndef allowed(x) when x > cutoff = x";
        let inside = goal(declarations, "allowed(3) == 3").unwrap();
        let changed = goal(
            &declarations.replace("cutoff = 1", "cutoff = 2"),
            "allowed(3) == 3",
        )
        .unwrap();
        assert_eq!(inside.proposition, changed.proposition);
        assert_ne!(
            inside.dependency_closure_sha256,
            changed.dependency_closure_sha256
        );
        assert!(
            goal(declarations, "allowed(1) == 1")
                .unwrap_err()
                .contains("domain guard failed")
        );
        assert!(
            goal("def supported(x) when x < pi = x", "supported(1) == 1")
                .unwrap_err()
                .contains("domain guard could not be certified")
        );
        assert!(
            goal(
                declarations,
                "(if 1 > 0 then allowed(3) else allowed(1)) == 3"
            )
            .is_ok()
        );
        assert!(
            goal(
                declarations,
                "forall x in [0, 1], (if x > 0 then allowed(3) else allowed(1)) == 3"
            )
            .unwrap_err()
            .contains("domain guard could not be certified")
        );
    }

    #[test]
    fn ordered_field_refutation_negates_only_the_body() {
        let proposition = "exists x in [1, 2], x * x == 2";
        let proof = goal("", proposition).unwrap();
        let program = program(&format!(
            "claim proof : {proposition} by lean refute \"proof.lean\""
        ));
        let refutation = lower(&program, &program.resolved.claims["proof"]).unwrap();
        let body = proof
            .proposition
            .strip_prefix(ORDERED_FIELD)
            .unwrap()
            .trim();
        assert_eq!(
            refutation.proposition,
            ordered_field_body(&format!("¬ {body}"))
        );
        assert_ne!(proof.statement_sha256, refutation.statement_sha256);
    }

    #[test]
    fn ordered_field_quantifiers_keep_endpoint_order_and_units() {
        let hundred = field_natural(&BigUint::from(100u32));
        for (source, expected) in [
            (
                "forall x in [0, 1], x == x",
                "∀ (x : PlumbR), (PlumbLe PlumbZero x) → (PlumbLe x PlumbOne) → (x = x)".into(),
            ),
            (
                "exists x in (0, 1), x == x",
                "∃ (x : PlumbR), (PlumbLt PlumbZero x) ∧ (PlumbLt x PlumbOne) ∧ (x = x)".into(),
            ),
            (
                "forall x in (-inf, 1], x == x",
                "∀ (x : PlumbR), (PlumbLe x PlumbOne) → (x = x)".into(),
            ),
            (
                "exists x in [0, inf), x == x",
                "∃ (x : PlumbR), (PlumbLe PlumbZero x) ∧ (x = x)".into(),
            ),
            (
                "exists x in (-inf, inf), x == x",
                "∃ (x : PlumbR), (x = x)".into(),
            ),
            (
                "forall d in (0 m, 0.1 km], d <= 100 m",
                format!(
                    "∀ (d : PlumbR), (PlumbLt PlumbZero d) → (PlumbLe d {hundred}) → (PlumbLe d {hundred})"
                ),
            ),
            (
                "forall d in (0 m, inf), d > 0 m",
                "∀ (d : PlumbR), (PlumbLt PlumbZero d) → (PlumbLt PlumbZero d)".into(),
            ),
        ] {
            let lowered = goal("", source).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::OrderedField);
            assert_eq!(lowered.imports, ["Std"]);
            assert_eq!(lowered.proposition, ordered_field_body(&expected));
        }
    }

    #[test]
    fn quantifiers_cannot_specialize_to_rationals_or_capture_binders() {
        let non_square = goal("", "forall x in [1, 2], x * x != 2").unwrap();
        assert_eq!(non_square.carrier, LeanCarrier::OrderedField);
        assert!(non_square.proposition.starts_with("∀ (PlumbR : Type)"));
        assert!(
            non_square
                .proposition
                .contains("(PlumbMul x x) ≠ (PlumbAdd PlumbOne PlumbOne)")
        );
        assert!(!non_square.proposition.contains("Rat"));

        let shadowed = goal("", "forall x in [0, 1], exists x in [x, x], x == x").unwrap();
        assert!(shadowed.proposition.ends_with(
            "→ ((PlumbLe x x) ∧ ∃ («plumb_1» : PlumbR), (PlumbLe x «plumb_1») ∧ (PlumbLe «plumb_1» x) ∧ («plumb_1» = «plumb_1»)))"
        ));
        let collision = goal(
            "",
            "forall PlumbR in [0, 1], forall plumb_0 in [0, 1], PlumbR == plumb_0",
        )
        .unwrap();
        assert!(collision.proposition.contains("(«plumb_0» = «plumb_1»)"));
        let keyword = goal("", "forall match in [0, 1], match == match").unwrap();
        assert!(keyword.proposition.contains("(«match» : PlumbR)"));
    }

    #[test]
    fn interval_nonemptiness_is_checked_before_quantifying() {
        for prop in [
            "forall x in [1, 0], 1 == 2",
            "forall x in (1, 1), 1 == 2",
            "exists x in [1, 1), 1 == 1",
        ] {
            assert_eq!(goal("", prop).unwrap_err(), "quantifier interval is empty");
        }
        for (interval, relation) in [("[a, 0]", "PlumbLe"), ("[a, 0)", "PlumbLt")] {
            let prop = format!("forall a in [0, 2], forall x in {interval}, 1 == 2");
            let goal = goal("", &prop).unwrap();
            assert!(
                goal.proposition
                    .contains(&format!("→ (({relation} a PlumbZero) ∧ ∀ (x : PlumbR)")),
                "{}",
                goal.proposition
            );
        }
        let theory = "theory T {\n  param p : 1 in [2, 1]\n}";
        assert_eq!(
            goal(theory, "T.p == T.p").unwrap_err(),
            "theory parameter interval is empty"
        );
        let theory = "theory T {\n  param p : 1 in [pi, 2]\n}";
        let symbolic = goal(theory, "T.p == T.p").unwrap();
        assert_eq!(symbolic.carrier, LeanCarrier::Real);
        assert!(
            symbolic
                .proposition
                .starts_with("((Real.pi ≤ ((2 : Rat) : Real)) ∧ ∀ ")
        );
        let theory =
            "theory A {\n  param p : 1 in [0, B.q]\n}\ntheory B {\n  param q : 1 in [1, 2]\n}";
        let symbolic = goal(theory, "A.p == A.p").unwrap();
        assert!(
            symbolic
                .proposition
                .contains("→ ((PlumbLe PlumbZero «p_B_q») ∧ ∀ («p_A_p» : PlumbR)"),
            "{}",
            symbolic.proposition
        );
    }

    #[test]
    fn user_values_named_inf_remain_finite_endpoints() {
        for declarations in [
            "def inf = 1",
            r#"convention inf : 1 = 1 "finite test limit""#,
        ] {
            let bounded = goal(declarations, "forall x in [0, inf], x <= 1").unwrap();
            assert!(
                bounded
                    .proposition
                    .ends_with("→ (PlumbLe x PlumbOne) → (PlumbLe x PlumbOne))")
            );
        }
        let local = goal("", "forall inf in [0, 1], forall x in [0, inf], x <= inf").unwrap();
        assert!(
            local
                .proposition
                .ends_with("→ (PlumbLe x «inf») → (PlumbLe x «inf»)))")
        );
    }

    #[test]
    fn rational_folds_lower_inline_cells_and_scalar_builtins() {
        let table = "table samples (v)\n  | a => -2\n  | b => 3";
        let prop = r#"0 < sum(row in samples, abs(row["v"])) <= prod(row in samples, max(min(abs(row["v"]), 4), 1))"#;
        let lowered = goal(table, prop).unwrap();
        assert_eq!(lowered.imports, ["Std"]);
        assert!(lowered.proposition.contains("max (min"));
        assert!(lowered.proposition.contains(" ∧ "));
        assert_ne!(
            lowered.dependency_closure_sha256,
            goal(&table.replace("=> 3", "=> 4"), prop)
                .unwrap()
                .dependency_closure_sha256,
        );
    }

    #[test]
    fn theory_parameter_boxes_are_outer_and_digest_pinned() {
        let theory =
            "theory T {\n  param z : 1\n  param p : m in [2, 3]\n  def f(x : m) = p + x\n}";
        let prop = "forall x in [0 m, 1 m], T.f(x) >= T.p and T.z == T.z";
        let lowered = goal(theory, prop).unwrap();
        let changed = goal(&theory.replace("[2, 3]", "[1, 3]"), prop).unwrap();
        assert!(lowered.proposition.contains(
            "∀ («p_T_p» : PlumbR), (PlumbLe (PlumbAdd PlumbOne PlumbOne) «p_T_p») → (PlumbLe «p_T_p» (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne))) → ∀ («p_T_z» : PlumbR), "
        ));
        assert_ne!(
            lowered.dependency_closure_sha256,
            changed.dependency_closure_sha256
        );
        assert_ne!(lowered.statement_sha256, changed.statement_sha256);
    }

    #[test]
    fn theory_predicates_restrict_lean_proofs_and_refutations() {
        let theory = "theory T {\n  param p : 1 in [0, 1]\n  where p == 0\n}";
        let prop = "T.p == 0";
        let proof = goal(theory, prop).unwrap();
        let body = proof
            .proposition
            .strip_prefix(ORDERED_FIELD)
            .unwrap()
            .trim();
        assert!(
            body.ends_with("(«p_T_p» = PlumbZero) → («p_T_p» = PlumbZero))"),
            "{body}"
        );
        let program = program(&format!(
            "{theory}\nclaim demo : {prop} by lean refute \"counter.lean\""
        ));
        let refutation = lower(&program, &program.resolved.claims["demo"]).unwrap();
        assert_eq!(
            refutation.proposition,
            ordered_field_body(&format!("¬ {body}"))
        );
    }

    #[test]
    fn inherited_theory_predicates_can_introduce_parameters_and_must_lower() {
        let theory = r#"
theory Base {
  param p in [0, 1]
  param q in [0, 1]
  where p == q
}
theory T extends Base {
  where q == 0
}
"#;
        let proof = goal(theory, "T.p == 0").unwrap();
        let expected = "(«p_T_p» = «p_T_q») → («p_T_q» = PlumbZero) → («p_T_p» = PlumbZero))";
        assert!(
            proof.proposition.ends_with(expected),
            "{}",
            proof.proposition
        );
        let unsupported = theory.replace("p == q", "p == integral(x in range(0, 1), x) * q");
        let err = goal(&unsupported, "T.p == 0").unwrap_err();
        assert!(err.contains("cannot lower `where` clause"), "{err}");
    }

    #[test]
    fn qualified_definitions_in_where_use_the_active_theorys_coordinates() {
        let theory = r#"
theory Base {
  param p in [0, 2]
  param cap in [0, 1]
  def upper = cap
  where p <= Base.upper
}
theory T extends Base {
  override param cap in [0, 2]
}
"#;
        let proof = goal(theory, "T.p <= T.cap").unwrap();
        assert!(
            !proof.proposition.contains("p_Base_cap"),
            "{}",
            proof.proposition
        );
        let guard = "(PlumbLe «p_T_p» «p_T_cap»)";
        assert!(
            proof.proposition.ends_with(&format!("{guard} → {guard})")),
            "{}",
            proof.proposition
        );
    }

    #[test]
    fn rational_derivatives_expand_definitions_and_let_bindings() {
        let lowered = goal("", "forall x in [-1, 1], deriv(x, x^3 + 2*x) == 3*x^2 + 2").unwrap();
        assert_eq!(lowered.imports, ["Std"]);
        assert!(!lowered.proposition.contains("deriv"));
        assert!(lowered.proposition.contains("(PlumbMul x x)"));

        let declarations =
            "def cubic(y : m) = let z = y^3 in z\ndef slope(y : m) = deriv(y, cubic(y))";
        let lowered = goal(declarations, "slope(2 m) == 12 m^2").unwrap();
        assert_eq!(lowered.carrier, LeanCarrier::Rat);
        assert!(lowered.proposition.contains("((2 : Rat) ^ (2 : Nat))"));
        let alias = goal(
            "def partial(x : 1, y : 1) = deriv(x, x + y)",
            "forall x in [-1, 1], partial(x, x) == 1",
        )
        .unwrap();
        assert!(alias.proposition.ends_with("(PlumbOne = PlumbOne))"));

        let quotient = goal("", "forall x in [1, 2], deriv(x, 1 / x) == -1 / x^2").unwrap();
        assert!(quotient.proposition.contains("(x ≠ PlumbZero)"));
    }

    #[test]
    fn real_operations_pin_imports_and_use_exact_casts() {
        for (prop, function) in [
            ("sqrt(4 m^2) == 2 m", "Real.sqrt"),
            ("exp(0) == 1", "Real.exp"),
            ("ln(1) == 0", "Real.log"),
            ("log10(10) == 1 mag", "/ Real.log ((10 : Rat) : Real)"),
            ("sin(90 deg) == 1", "Real.sin (((324000 : Rat) : Real) / "),
            ("cos(0 rad) == 1", "Real.cos"),
            ("tan(0 deg) == 0", "Real.cos"),
            ("sinh(0) == 0", "Real.sinh"),
            ("cosh(0) == 1", "Real.cosh"),
            ("tanh(0) == 0", "Real.tanh"),
            ("asin(1) == 90 deg", "Real.arcsin"),
            ("acos(1) == 0 deg", "Real.arccos"),
            ("atan(1) == 45 deg", "Real.arctan"),
            ("pi > 3", "Real.pi"),
            (
                "1 Mpc == 1000000 pc",
                "((96939420213600000000000 : Rat) : Real) * (Real.pi ^ (-1 : Int))",
            ),
            ("4^(1/2) == 2", "Real.rpow"),
            ("forall x in [1, 2], 2^x > 0", "Real.rpow"),
            (
                "forall x in [0, 1], deriv(x, exp(x / 2)) == exp(x / 2) / 2",
                "deriv (fun x : Real =>",
            ),
        ] {
            let lowered = goal("", prop).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::Real, "{prop}");
            assert!(
                lowered.imports.iter().all(|m| m.starts_with("Mathlib.")),
                "{prop}"
            );
            assert!(lowered.imports.windows(2).all(|m| m[0] < m[1]), "{prop}");
            assert!(
                lowered.proposition.contains(function),
                "{}",
                lowered.proposition
            );
            assert!(lowered.proposition.contains(": Rat) : Real)"), "{prop}");
        }
        let rat = goal("", "1 == 1").unwrap();
        let real = goal("", "exp(0) == 1").unwrap();
        assert_eq!(
            rat.dependency_closure_sha256,
            real.dependency_closure_sha256
        );
        assert_ne!(rat.statement_sha256, real.statement_sha256);
    }

    #[test]
    fn real_guards_cover_partial_builtins() {
        for (source, guard) in [
            (
                "forall x in [0 deg, 100 deg], tan(x) == tan(x)",
                "(Real.cos (x / ",
            ),
            (
                "forall x in [-2, 2], asin(x) == asin(x)",
                "(((-1 : Rat) : Real) ≤ x) ∧ (x ≤ ((1 : Rat) : Real))",
            ),
            (
                "forall x in [-1, 1], sqrt(x) == sqrt(x)",
                "(((0 : Rat) : Real) ≤ x) ∧ (",
            ),
            (
                "forall x in [-1, 1], x^(1/2) == x^(1/2)",
                "(((0 : Rat) : Real) ≤ x) ∧ (",
            ),
            (
                "forall x in [-1, 1], x^(-1/2) == x^(-1/2)",
                "(((0 : Rat) : Real) < x) ∧ (",
            ),
            (
                "forall x in [-1, 1], forall y in [-1, 1], x^y == x^y",
                "((((0 : Rat) : Real) < x) ∨ ((x = ((0 : Rat) : Real)) ∧ (((0 : Rat) : Real) < y)))",
            ),
        ] {
            let lowered = goal("", source).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::Real);
            assert!(
                lowered.proposition.contains(guard),
                "{}",
                lowered.proposition
            );
            if source.contains("tan(") {
                assert!(lowered.proposition.contains("≠ ((0 : Rat) : Real)) ∧"));
            }
        }
    }

    #[test]
    fn guards_stay_inside_their_quantifier_and_branch() {
        let division = goal("", "forall x in [-1, 1], (1 / x) * 0 == 0").unwrap();
        assert!(
            division.proposition.contains("→ ((x ≠ PlumbZero) ∧"),
            "{}",
            division.proposition
        );
        let negation = goal("", "not (1 / 0 == 0)").unwrap_err();
        assert!(negation.contains("zero divisor"));
        let negative = goal("", "forall x in [-1, 1], x^-1 == x^-1").unwrap();
        assert!(negative.proposition.contains("(x ≠ PlumbZero)"));
        let choice = goal(
            "",
            "forall x in [-1, 1], (let y = x in (if y != 0 then 1 / y else 0)) * x == 1 or x == 0",
        )
        .unwrap();
        assert!(
            choice
                .proposition
                .contains("((x ≠ PlumbZero) → (x ≠ PlumbZero)) ∧")
        );
        assert!(choice.proposition.contains(" ∨ "));
        let endpoint = goal("", "forall x in [-1, 1], exists y in [1/x, 1/x], y == y").unwrap();
        assert!(
            endpoint.proposition.contains("→ ((PlumbLe (PlumbMul PlumbOne (PlumbInv x)) (PlumbMul PlumbOne (PlumbInv x))) ∧ (x ≠ PlumbZero) ∧ ∃"),
            "{}",
            endpoint.proposition
        );

        let derivative = goal("", "forall x in [0, 1], deriv(x, ln(x)) == 1/x").unwrap();
        assert!(derivative.proposition.contains("DifferentiableAt Real"));
        assert!(
            derivative
                .proposition
                .contains("Filter.Eventually (fun x : Real => (((0 : Rat) : Real) < x)) (nhds x)")
        );
        let by_argument = goal("def f(x : 1) = deriv(x, ln(x))", "f(2) == 1/2").unwrap();
        assert!(
            by_argument
                .proposition
                .contains("let «plumb_deriv» := ((2 : Rat) : Real);")
        );
    }

    #[test]
    fn unsupported_goals_and_lowering_limits_refuse() {
        for source in [
            "claim demo : as x -> 0, x -> 0 by asymptotic_ratio",
            "def identity(x : 1) = x\nclaim demo : invariant identity under (x) -> (x) by exact_scaling",
        ] {
            let program = program(source);
            let result = lower(&program, &program.resolved.claims["demo"]);
            assert!(result.is_err_and(|error| error.to_string().contains("limit or invariance")));
        }
        let family = goal(
            "table samples (v)\n  | a => 1",
            "forall row in samples, 1 == 1",
        )
        .unwrap_err();
        assert!(family.contains("family `samples`"));
        let dimensions = goal("", "forall x in [1, 2 m], x == x").unwrap_err();
        assert!(dimensions.contains("endpoint dimensions"));

        for judge in ["at x = 1", "witness x = 1", "accept 1 == 1"] {
            let prop = format!("forall x in [0, 1], x == x\n  {judge}\n ");
            assert!(goal("", &prop).unwrap_err().contains("cannot erase"));
        }

        let p = program("claim demo : forall x in [0, 1], x == x by lean \"proof.lean\"");
        let Goal::Prop(prop) = &p.resolved.claims["demo"].goal else {
            unreachable!()
        };
        let mut emitter = Emitter::new(&p, LeanCarrier::Rat);
        assert!(
            emitter
                .proposition(prop, &Env::default(), 1)
                .is_err_and(|error| error.to_string().contains("lowering depth"))
        );
        assert!(
            emitter
                .builtin("sqrt", &[], &Env::default(), LOWERING_DEPTH)
                .is_err_and(|error| error.to_string().contains("requires 1 positional"))
        );
        emitter.nodes = 1;
        assert!(
            emitter
                .claim(prop, &[], false)
                .unwrap_err()
                .to_string()
                .contains("lowering budget")
        );
    }

    #[test]
    fn algebra_tracking_caps_the_depth_of_shared_terms() {
        let p = program("claim demo : 1 == 1 by lean \"proof.lean\"");
        let mut emitter = Emitter::new(&p, LeanCarrier::OrderedField);
        let mut term = emitter.binder("x", Dim::dimensionless());
        for _ in 1..LOWERING_DEPTH {
            term = emitter.negate(term).unwrap();
        }
        assert_eq!(term.algebra.as_ref().unwrap().depth, LOWERING_DEPTH);
        let over = emitter.negate(term).unwrap();
        assert!(over.algebra.is_none());
        assert!(emitter.negate(over).unwrap().algebra.is_none());
    }
}
