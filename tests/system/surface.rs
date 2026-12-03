//! Pass, conflict and refusal fixtures for declared roles, role-targeted bridges, bridge-scoped grants,
//! reviewed reductions, theory inheritance and default parameter boxes.

use crate::support::fixtures::sha256_hex;
use crate::support::{Case, Rat, rat};
use plumb::domain::{ConflictKind, RefusalReason};
use plumb::syntax::diag::Code;

fn edited(src: &str, from: &str, to: &str) -> String {
    assert!(
        src.matches(from).count() == 1,
        "HARNESS: `{from}` must occur exactly once"
    );
    src.replacen(from, to, 1)
}

fn case(src: &str) -> Case {
    Case::inline("surface.plumb", src)
}

// -- declared roles ------------------------------------------------------------------------------

const RANGE: &str = r#"
assumption stat.g : StatisticalModel

role demo.range : Mpc "A distance."

measurement far : demo.range {
  value 2 Mpc
  noise gaussian(sigma = 1 Mpc) assuming stat.g
}

measurement far_in_kpc : demo.range as kpc {
  value 2000 kpc
  noise gaussian(sigma = 1000 kpc) assuming stat.g
}

theory ruler {
  d : Mpc
  predict demo.range = d
}

compare inferred_unit : far ~ ruler
  at     d = 3 Mpc
  accept chi2 <= 4
  by gaussian_ldlt

compare stated_unit : far_in_kpc ~ ruler
  at     d = 3 Mpc
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn scalar_takes_its_unit_from_the_declared_role_or_checks_the_stated_one() {
    // Pass: the unit is inferred from the role, or stated in another unit of the same dimension.
    let pass = case(RANGE).check();
    pass.assert_clean();
    for name in ["inferred_unit", "stated_unit"] {
        pass.assert_class(name, "compared");
        pass.assert_measure(name, "chi2", Rat::ONE);
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("ruler.demo.range")
        );
    }

    // Conflict: the same bridge, two parsecs further out.
    let conflict = case(&RANGE.replace("d = 3 Mpc", "d = 5 Mpc")).check();
    for name in ["inferred_unit", "stated_unit"] {
        conflict.assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
        conflict.assert_measure(name, "chi2", Rat::int(9));
    }

    // Refusal: a stated unit of another dimension is P0301 on the unit.
    let wrong = case(
        &edited(RANGE, "demo.range as kpc", "demo.range as kg")
            .replace("2000 kpc", "2000 kg")
            .replace("1000 kpc", "1000 kg"),
    )
    .check();
    wrong.assert_code_at(Code::DimensionMismatch, "kg");
    assert!(wrong.report.findings.is_empty());

    // Refusal: a role nobody declared is P0120 on the role, in an observable and in a bridge target.
    let undeclared = case(&edited(
        RANGE,
        "measurement far : demo.range",
        "measurement far : demo.reach",
    ))
    .check_expecting_diagnostics();
    undeclared.assert_code_at(Code::UnresolvedName, "demo.reach");
    assert!(undeclared.report.findings.is_empty());
    let untargeted = case(&edited(RANGE, "predict demo.range", "predict demo.reach"))
        .check_expecting_diagnostics();
    untargeted.assert_code_at(Code::UnresolvedName, "demo.reach");

    // Refusal: a role is a unit or `Dimensionless`, nothing else.
    let untyped = case(&edited(
        RANGE,
        "role demo.range : Mpc",
        "role demo.range : Axes",
    ))
    .check_expecting_diagnostics();
    untyped.assert_code_at(Code::UnresolvedName, "Axes");
}

#[test]
fn planck_length_uses_the_codata_g_uncertainty() {
    let checked = case(
        r#"
import std.core (hbar, G, G_codata2022, c)

role metrology.planck_length: m
assumption regime.planck_length_linearization: RegimeApproximation "First-order propagation of CODATA G uncertainty through the Planck length at its recommended central value."

-- CODATA 2022, doi:10.1103/RevModPhys.97.025002, Table XXXIII.
-- Scale the square root to order unity for the interval calculation.
def planck_length_at_g(g: m^3/kg/s^2): m = 1e-35 m * sqrt(hbar * g / (c^3 * (1e-35 m)^2))
def length_at_central_g: m = 1.616255024424e-35 m

claim central_value: abs(planck_length_at_g(G) - length_at_central_g) < 1e-47 m
  by interval_enclosure

-- d(length)/dG = length/(2 G). The affine value inherits the Gaussian width from G.
inference planck_length: metrology.planck_length {
  value length_at_central_g * (1 + (G_codata2022 - G) / (2 * G))
  assuming regime.planck_length_linearization
}

theory proposed_length {
  length: m
  predict metrology.planck_length = length
}

compare published: planck_length ~ proposed_length
  at length = 1.616255e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt

compare within_propagated_width: planck_length ~ proposed_length
  at length = 1.616270e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt

compare incompatible: planck_length ~ proposed_length
  at length = 1.616300e-35 m
  accept abs(pull) <= 1
  by gaussian_ldlt
"#,
    )
    .check();
    checked.assert_clean();
    checked.assert_class("central_value", "conditional_result");
    checked.assert_class("published", "compared");
    checked.assert_class("within_propagated_width", "compared");
    checked.assert_conflict("incompatible", ConflictKind::DeclaredBudgetExceeded);

    let refused = case("def length = 1 l_Pl").check_expecting_diagnostics();
    refused.assert_code_at(Code::UnknownUnit, "l_Pl");
}

const FLUX_AXES: &str = r#"{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "flux_2",
  "items": [
    {"id": "r1", "role": "demo.flux", "unit": "mag", "coordinate": "z=1"},
    {"id": "r2", "role": "FLUX", "unit": "mag", "coordinate": "z=2"}
  ]
}"#;

const FLUX: &str = r#"
assumption stat.g : StatisticalModel

role demo.flux : mag

artifact flux_axes  : Axes  from "data/flux.axes.json"  rows 2
artifact flux_table : Table from "data/flux.table.json" axes flux_axes rows 2

measurement fluxes : Vector[flux_axes, mag] {
  value flux_table["m"]
  noise gaussian(sigma = 1 mag) assuming stat.g
}

theory slope {
  k : mag
  predict demo.flux(z) = k * z
}

compare row_fit : fluxes ~ slope
  at     k = 1 mag
  accept chi2 <= 4
  by gaussian_ldlt
"#;

fn flux_case(src: &str, axes: &str) -> Case {
    let table = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"flux_values","axis_manifest_sha256":"{}","columns":["m"],"rows":[{{"label":"r1","values":{{"m":"1"}}}},{{"label":"r2","values":{{"m":"3"}}}}]}}"#,
        sha256_hex(axes.as_bytes())
    );
    case(src)
        .with_artifact("flux_axes", axes.as_bytes().to_vec())
        .with_artifact("flux_table", table.into_bytes())
}

#[test]
fn all_rows_of_one_vector_supply_its_conditioning_premises() {
    let source = FLUX.replace("role demo.flux", "assumption regime.first: RegimeApproximation\nassumption regime.second: RegimeApproximation\nassumption regime.third: RegimeApproximation\nrole demo.other: mag\nrole demo.flux")
        .replace("measurement fluxes", "inference fluxes")
        .replace("  value flux_table", "  conditioned on projection requires regime.first, regime.second, regime.third\n  value flux_table")
        .replace("predict demo.flux(z) = k * z", "predict demo.flux(z) = k * z assuming regime.first\n predict demo.other(z) = k * z assuming regime.second, regime.third");
    let axes = FLUX_AXES.replace("FLUX", "demo.other");
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let report = flux_case(&source.replace("gaussian_ldlt", method), &axes).check();
        report.assert_clean().assert_class("row_fit", "compared");
    }
}

#[test]
fn axis_rows_name_declared_roles_by_full_path_or_unique_leaf() {
    // Pass: one row names the role by its full dotted path, the other by its leaf in another case.
    let pass = flux_case(FLUX, FLUX_AXES).check();
    pass.assert_clean();
    pass.assert_class("row_fit", "compared");
    // Row 1 predicts 1 mag (exact), row 2 predicts 2 mag against 3 mag.
    pass.assert_measure("row_fit", "chi2", Rat::ONE);

    // Conflict: the slope doubles.
    let conflict = flux_case(&FLUX.replace("k = 1 mag", "k = 4 mag"), FLUX_AXES).check();
    conflict.assert_conflict("row_fit", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("row_fit", "chi2", Rat::int(9 + 25));

    // Refusal: the manifest names a role nobody declared.
    let undeclared = flux_case(&FLUX.replace("demo.flux", "demo.glow"), FLUX_AXES).check();
    undeclared.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert!(undeclared.report.findings.is_empty());

    // Refusal: a dotted path is a full path, so another namespace with the same leaf does not match.
    let namespaced = flux_case(FLUX, &FLUX_AXES.replace("demo.flux", "other.flux")).check();
    namespaced.assert_code_at(Code::RoleMismatch, "flux_axes");

    // Refusal: a bare leaf that two declared roles share is ambiguous.
    let twin = edited(
        FLUX,
        "role demo.flux : mag\n",
        "role demo.flux : mag\nrole other.flux : mag\n",
    );
    let ambiguous = flux_case(&twin, FLUX_AXES).check();
    let diagnostic = ambiguous.assert_code_at(Code::RoleMismatch, "flux_axes");
    assert!(diagnostic.message.contains("several declared roles match"));

    // Refusal: the observable's unit must have the dimension of every role its rows name.
    let dimension = flux_case(
        &FLUX
            .replace("Vector[flux_axes, mag]", "Vector[flux_axes, km]")
            .replace("flux_table[\"m\"]", "flux_table[\"m\"] * 1 km")
            .replace("sigma = 1 mag", "sigma = 1 km"),
        FLUX_AXES,
    )
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "km");
}

#[test]
fn a_reduction_arm_takes_the_row_coordinate_and_reads_its_sibling() {
    // The theory bridges only a slope; a reviewed reduction turns it into the flux of every row and
    // reads its own sibling role applied to the row's coordinate.
    let reduced = edited(
        FLUX,
        "  predict demo.flux(z) = k * z\n}",
        "  predict demo.slope = k\n}\nrole demo.slope : mag\nrole demo.line : mag\nrule flux_from_slope : (demo.slope) -> demo.line, demo.flux\n  {\n    demo.line(z) = demo.slope * z\n    demo.flux(z) = line(z) + 0 * slope\n  }\n",
    );
    // Pass: the same prediction as the direct bridge, one mag off on the second row.
    let pass = flux_case(&reduced, FLUX_AXES).check();
    pass.assert_clean();
    pass.assert_class("row_fit", "compared");
    pass.assert_measure("row_fit", "chi2", Rat::ONE);
    assert_eq!(
        pass.finding("row_fit").bridge_id.as_deref(),
        Some("flux_from_slope(slope.demo.slope)")
    );
    // Conflict: a steeper slope.
    let conflict = flux_case(&reduced.replace("k = 1 mag", "k = 4 mag"), FLUX_AXES).check();
    conflict.assert_conflict("row_fit", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("row_fit", "chi2", Rat::int(9 + 25));
    // Refusal: without the bridge onto the reduction's input no arm produces the rows' role.
    let headless = flux_case(
        &edited(&reduced, "  predict demo.slope = k\n", ""),
        FLUX_AXES,
    )
    .check();
    headless.assert_blocked("row_fit", RefusalReason::MissingBridge);
}

// -- role-targeted bridges -------------------------------------------------------------------------

const LEVELS: &str = r#"
assumption stat.g : StatisticalModel

role demo.level : Dimensionless

measurement first : demo.level {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
}

measurement second : demo.level {
  value 3
  noise gaussian(sigma = 1) assuming stat.g
}

theory flat {
  theta : Dimensionless
  predict demo.level = theta
}

theory bare {
  theta : Dimensionless
}

compare both : first, second ~ flat
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt

compare both_boxed : first, second ~ flat
  at     theta in [0, 4]
  accept chi2 <= 4
  by consistency_graph

compare named : first, second ~ flat.demo.level
  at     theta = 2
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn one_bridge_serves_every_observable_of_its_role() {
    // Pass: neither observable is named by the bridge; both record the role it targets.
    let pass = case(LEVELS).check();
    pass.assert_clean();
    for name in ["both", "named"] {
        pass.assert_class(name, "compared");
        pass.assert_measure(name, "chi2", Rat::int(2));
    }
    pass.assert_class("both_boxed", "compared");
    for name in ["both", "both_boxed", "named"] {
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("flat.demo.level")
        );
    }

    // Conflict: the two records disagree by more than the budget allows at any level.
    let tight = LEVELS.replace("accept chi2 <= 4", "accept chi2 <= 1");
    let conflict = case(&tight).check();
    conflict.assert_conflict("both", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("both_boxed", ConflictKind::CertifiedEnclosure);
    conflict.assert_conflict("named", ConflictKind::DeclaredBudgetExceeded);

    // Refusal: a theory with no bridge onto the role, under either kernel.
    let unbridged =
        case(&LEVELS.replace("first, second ~ flat\n", "first, second ~ bare\n")).check();
    unbridged.assert_clean();
    unbridged.assert_blocked("both", RefusalReason::MissingBridge);
    unbridged.assert_blocked("both_boxed", RefusalReason::MissingBridge);
    unbridged.assert_class("named", "compared");

    // Refusal: a named bridge that does not target the observed role.
    let elsewhere = edited(
        LEVELS,
        "  predict demo.level = theta\n}",
        "  predict demo.level = theta\n  predict demo.depth = theta\n}\nrole demo.depth",
    )
    .replace(
        "first, second ~ flat.demo.level",
        "first, second ~ flat.demo.depth",
    );
    let off_role = case(&elsewhere).check();
    off_role.assert_clean();
    off_role.assert_blocked("named", RefusalReason::MissingBridge);
    off_role.assert_class("both", "compared");
}

#[test]
fn two_bridges_onto_one_role_are_ambiguous_until_one_is_named() {
    let levels = LEVELS.replace(
        "theory flat {",
        "theory flat {\n  predict level_again { demo.level = theta + 0 }",
    );
    let twice = format!(
        "{levels}\ncompare expected : first ~ flat\n  at     theta = 1\n  accept chi2 <= 4\n  expect blocked ambiguous_bridge\n  by gaussian_ldlt\n"
    );
    let checked = case(&twice).check();
    checked.assert_clean();
    // Refusal: the theory has two bridges onto the role, so neither kernel picks one.
    for name in ["both", "both_boxed", "expected"] {
        let finding = checked.assert_blocked(name, RefusalReason::AmbiguousBridge);
        assert_eq!(finding.bridge_id, None);
    }
    checked.assert_expectation("expected", true);
    // Pass: naming one of them is not ambiguous.
    checked.assert_class("named", "compared");
    checked.assert_measure("named", "chi2", Rat::int(2));
}

#[test]
fn arms_must_produce_exactly_the_target_roles() {
    let two_roles = r#"
role demo.height : Dimensionless
role demo.width  : Dimensionless

role demo.input
rule box_shape : (demo.input) -> demo.height, demo.width {
    demo.height = input
    demo.width = 2 * height
}

"#;
    // Pass: arms are labelled by full path or leaf, and an arm reads a sibling by its leaf.
    case(two_roles).check().assert_clean();

    // Refusal: a declared role that is not a target, a target with no arm, a second arm for one role,
    // and `=>` for a bridge with two targets.
    let stray = case(&edited(
        two_roles,
        "    demo.width = 2 * height",
        "    demo.height = 2 * input",
    ))
    .check_expecting_diagnostics();
    stray.assert_code_at(Code::DuplicateDefinition, "demo.height");
    stray.assert_code_at(Code::RoleMismatch, "demo.width");
    let foreign = case(&format!(
        "role demo.depth : Dimensionless\n{}",
        edited(two_roles, "demo.width =", "demo.depth =")
    ))
    .check_expecting_diagnostics();
    foreign.assert_code_at(Code::RoleMismatch, "demo.depth");
    let unknown = case(&edited(two_roles, "demo.width =", "girth =")).check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "girth");
    let shorthand = case(&edited(
        two_roles,
        "    demo.height = input\n    demo.width = 2 * height\n",
        "  = input\n",
    ))
    .check_expecting_diagnostics();
    shorthand.assert_code(Code::UnexpectedToken);

    // Refusal: an arm must have the dimension of the role it produces.
    let dimension = case(&edited(
        two_roles,
        "    demo.height = input",
        "    demo.height = input * 1 m",
    ))
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "input * 1 m");
}

// -- bridge-scoped grants --------------------------------------------------------------------------

const GRANTS: &str = r#"
assumption stat.g      : StatisticalModel
assumption regime.near : RegimeApproximation "Valid close to the template."
assumption regime.far  : RegimeApproximation "Valid far from the template."
assumption calibration.near_bridge : CalibrationAndInstrument "Calibration the near bridge relies on."

role demo.near : Dimensionless
role demo.far  : Dimensionless

inference near_fit : demo.near {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on near_template requires regime.near
}

inference far_fit : demo.far {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on far_template requires regime.far
}

theory model {
  theta : Dimensionless
  predict demo.near = theta
    assuming regime.near, calibration.near_bridge
  predict demo.far = theta
    assuming regime.far
}

compare near_only : near_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare near_boxed : near_fit ~ model
  at     theta in [0, 2]
  accept chi2 <= 4
  by consistency_graph

compare far_only : far_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare near_and_far : near_fit, far_fit ~ model
  at     theta = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;

#[test]
fn a_bridge_grants_only_the_comparisons_that_use_it() {
    // Pass: each comparison carries the grants of the bridges it evaluates, and no others.
    let pass = case(GRANTS).check();
    pass.assert_clean();
    for name in ["near_only", "near_boxed"] {
        pass.assert_class(name, "compared");
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("model.demo.near")
        );
        let ledger = pass.assumptions(name);
        assert!(ledger.contains("regime.near"), "{name}: {ledger:?}");
        assert!(
            !ledger.contains("regime.far"),
            "`{name}` never evaluates `to_far`, yet its grant is on the ledger: {ledger:?}"
        );
    }
    pass.assert_assumptions(
        "near_only",
        &["calibration.near_bridge", "regime.near", "stat.g"],
    );
    // A grant nothing requires is still on the ledger, attributed to the bridge that makes it.
    let granted = &pass.finding("near_only").assumptions.assumptions["calibration.near_bridge"];
    assert_eq!(granted.introduced_by.as_deref(), Some("model.demo.near"));
    pass.assert_class("far_only", "compared");
    pass.assert_assumptions("far_only", &["regime.far", "stat.g"]);
    pass.assert_class("near_and_far", "compared");
    pass.assert_assumptions(
        "near_and_far",
        &[
            "calibration.near_bridge",
            "regime.far",
            "regime.near",
            "stat.g",
        ],
    );
    assert_eq!(
        pass.finding("near_and_far").bridge_id.as_deref(),
        Some("model.demo.near,model.demo.far")
    );

    // Conflict: granted and evaluated, the prediction misses.
    let conflict = case(&GRANTS.replace("theta = 1", "theta = 9")).check();
    conflict.assert_conflict("near_only", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("near_only", "chi2", Rat::int(64));

    // Refusal: the grant sits on a bridge the comparison does not use, so it does not leak across.
    let misplaced = edited(
        GRANTS,
        "  assuming regime.near, calibration.near_bridge\n",
        "",
    )
    .replace("assuming regime.far", "assuming regime.far, regime.near");
    let refused = case(&misplaced).check();
    refused.assert_clean();
    for name in ["near_only", "near_boxed"] {
        refused.assert_blocked_by(name, RefusalReason::IncompatibleConditioning, "regime.near");
        assert!(!refused.assumptions(name).contains("regime.far"));
    }
    refused.assert_blocked_by(
        "near_and_far",
        RefusalReason::IncompatibleConditioning,
        "regime.near",
    );

    // Refusal: a grant must name a declared assumption.
    let unknown = case(&edited(
        GRANTS,
        "assuming regime.near,",
        "assuming regime.nowhere,",
    ))
    .check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "regime.nowhere");
}

// -- reviewed reductions ---------------------------------------------------------------------------

const REDUCED: &str = r#"
assumption stat.g            : StatisticalModel
assumption ontology.recomb   : PhysicalOntology "Standard recombination history."
assumption regime.background : RegimeApproximation "Flat background expansion."

role particle.delta_neff : Dimensionless
role cosmo.drag          : Mpc
role cosmo.rate          : km/s/Mpc
role cosmo.product       : km/s

inference drag_fit : cosmo.drag {
  value 145.53 Mpc
  noise gaussian(sigma = 1 Mpc) assuming stat.g
  conditioned on recomb_fit requires ontology.recomb
}

inference product_fit : cosmo.product {
  value 10187.1 km/s
  noise gaussian(sigma = 10 km/s) assuming stat.g
  conditioned on background_fit requires ontology.recomb, regime.background
}

theory early {
  H0    : km/s/Mpc
  dneff : Dimensionless
  predict cosmo.rate = H0
  predict particle.delta_neff = dneff
}

rule rd_from_delta_neff : (particle.delta_neff) -> cosmo.drag
  grants ontology.recomb
  = 147 Mpc * (1 - delta_neff / 100)

rule product_from_background : (cosmo.rate, cosmo.drag) -> cosmo.product
  grants regime.background
  = rate * cosmo.drag

compare one_hop : drag_fit ~ early
  at     dneff = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare two_hops : product_fit ~ early
  at     H0 = 70 km/s/Mpc, dneff = 1
  accept chi2 <= 4
  by gaussian_ldlt

compare two_hops_boxed : product_fit ~ early
  at     H0 = 70 km/s/Mpc, dneff in [0, 2]
  accept chi2 <= 4
  by consistency_graph
"#;

#[test]
fn reductions_compose_from_the_theory_bridges_to_the_observed_role() {
    // Pass: no bridge of `early` targets `cosmo.drag` or `cosmo.product`; the reviewed reductions
    // reach them from the roles the theory does produce, and their grants join the ledger.
    let pass = case(REDUCED).check();
    pass.assert_clean();
    pass.assert_class("one_hop", "compared");
    pass.assert_measure("one_hop", "chi2", Rat::ZERO);
    assert_eq!(
        pass.finding("one_hop").bridge_id.as_deref(),
        Some("rd_from_delta_neff(early.particle.delta_neff)")
    );
    pass.assert_assumptions("one_hop", &["ontology.recomb", "stat.g"]);
    let recomb = &pass.finding("one_hop").assumptions.assumptions["ontology.recomb"];
    assert_eq!(recomb.introduced_by.as_deref(), Some("drag_fit"));

    pass.assert_class("two_hops", "compared");
    pass.assert_measure("two_hops", "chi2", Rat::ZERO);
    assert_eq!(
        pass.finding("two_hops").bridge_id.as_deref(),
        Some(
            "product_from_background(early.cosmo.rate,rd_from_delta_neff(early.particle.delta_neff))"
        )
    );
    pass.assert_assumptions(
        "two_hops",
        &["ontology.recomb", "regime.background", "stat.g"],
    );
    pass.assert_class("two_hops_boxed", "compared");
    assert_eq!(
        pass.finding("two_hops_boxed").bridge_id,
        pass.finding("two_hops").bridge_id
    );

    // Conflict: three extra species shorten the ruler by 4.41 Mpc and the product by 308.7 km/s.
    let conflict = case(
        &REDUCED
            .replace("dneff = 1", "dneff = 4")
            .replace("dneff in [0, 2]", "dneff in [3, 5]"),
    )
    .check();
    conflict.assert_conflict("one_hop", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("one_hop", "chi2", rat(441, 100).pow(2));
    conflict.assert_conflict("two_hops", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("two_hops_boxed", ConflictKind::CertifiedEnclosure);

    // Refusal: without the bridge onto the input role no chain starts.
    let headless = edited(REDUCED, "  predict particle.delta_neff = dneff\n", "");
    let missing = case(&headless).check();
    missing.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        missing.assert_blocked(name, RefusalReason::MissingBridge);
    }

    // Refusal: a reduction's grants satisfy conditioning only because the reduction is used.
    let ungranted = case(&edited(REDUCED, "  grants regime.background\n", "")).check();
    ungranted.assert_class("one_hop", "compared");
    ungranted.assert_blocked_by(
        "two_hops",
        RefusalReason::IncompatibleConditioning,
        "regime.background",
    );
}

#[test]
fn two_reductions_onto_one_role_are_ambiguous_and_a_direct_bridge_outranks_them() {
    // Refusal: a second reviewed route to the drag horizon leaves no single chain, for the role itself
    // and for everything composed on top of it.
    let forked = format!(
        "{REDUCED}\nrule rd_fixed : (particle.delta_neff) -> cosmo.drag\n  grants ontology.recomb\n  = 147 Mpc + 0 Mpc * delta_neff\n"
    );
    let ambiguous = case(&forked).check();
    ambiguous.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        ambiguous.assert_blocked(name, RefusalReason::AmbiguousBridge);
    }

    // Refusal: one clean route does not excuse a second route that runs through an ambiguous input.
    let reduced = REDUCED.replace("theory early {", "theory early {\n  predict sound_a { cosmo.sound = dneff }\n  predict sound_b { cosmo.sound = dneff + 0 }");
    let through_fork = format!(
        "{reduced}\nrole cosmo.sound\nrule rd_from_sound : (cosmo.sound) -> cosmo.drag\n  grants ontology.recomb\n  = 147 Mpc * (1 - sound / 100)\n"
    );
    let forked_input = case(&through_fork).check();
    forked_input.assert_clean();
    for name in ["one_hop", "two_hops", "two_hops_boxed"] {
        let finding = forked_input.assert_blocked(name, RefusalReason::AmbiguousBridge);
        let plumb::domain::Disposition::Blocked { detail, .. } = &finding.disposition else {
            unreachable!("asserted blocked");
        };
        assert!(
            detail.contains("`early.sound_a` and `early.sound_b`"),
            "{detail}"
        );
    }

    // Pass: a bridge of the theory itself outranks every reduction, so nothing is ambiguous.
    let direct = forked.replace(
        "theory early {", "theory early {\n  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n    assuming ontology.recomb"
    );
    let pass = case(&direct).check();
    pass.assert_clean();
    pass.assert_class("one_hop", "compared");
    assert_eq!(
        pass.finding("one_hop").bridge_id.as_deref(),
        Some("early.cosmo.drag")
    );
    assert_eq!(
        pass.finding("two_hops").bridge_id.as_deref(),
        Some("product_from_background(early.cosmo.rate,early.cosmo.drag)")
    );

    // Refusal: the direct bridge replaces the reduction and its grants with it.
    let bare = case(&direct.replace(
        "  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n    assuming ontology.recomb\n",
        "  predict cosmo.drag = 145.53 Mpc + 0 Mpc * dneff\n",
    ))
    .check();
    bare.assert_blocked_by(
        "one_hop",
        RefusalReason::IncompatibleConditioning,
        "ontology.recomb",
    );
}

#[test]
fn reduction_cycles_and_ill_typed_reductions_are_rejected_statically() {
    // Refusal: two reductions that produce each other's input are a dependency cycle.
    let cyclic = format!(
        "{REDUCED}\nrule neff_from_rd : (cosmo.drag) -> particle.delta_neff\n  = 100 * (1 - drag / (147 Mpc))\n"
    );
    let checked = case(&cyclic).check();
    let cycle = checked.assert_code(Code::DependencyCycle);
    for member in ["rule `rd_from_delta_neff`", "rule `neff_from_rd`"] {
        assert!(cycle.message.contains(member), "{}", cycle.message);
    }
    assert!(checked.report.findings.is_empty());

    // Refusal: a reduction that reads its own target.
    let own = case(&edited(
        REDUCED,
        "(particle.delta_neff) -> cosmo.drag",
        "(particle.delta_neff, cosmo.drag) -> cosmo.drag",
    ))
    .check();
    own.assert_code(Code::DependencyCycle);

    // Refusal: inputs and targets are declared roles, and an arm has its target's dimension.
    let unknown = case(&edited(
        REDUCED,
        "(particle.delta_neff) -> cosmo.drag",
        "(particle.delta_nu) -> cosmo.drag",
    ))
    .check_expecting_diagnostics();
    unknown.assert_code_at(Code::UnresolvedName, "particle.delta_nu");
    let dimension = case(&edited(REDUCED, "= rate * cosmo.drag", "= rate * rate")).check();
    dimension.assert_code_at(Code::DimensionMismatch, "rate * rate");
}

fn hop_chain(hops: usize) -> String {
    let mut src = String::from(
        "assumption stat.g : StatisticalModel\n\ntheory seed {\n  x : Dimensionless\n  predict hop.s0 = x\n}\n\nrole hop.s0 : Dimensionless\n\n",
    );
    for k in 1..=hops {
        src.push_str(&format!(
            "role hop.s{k} : Dimensionless\n\nrule step{k} : (hop.s{}) -> hop.s{k}\n  = s{} + 1\n\n",
            k - 1,
            k - 1
        ));
    }
    src.push_str(&format!(
        "measurement end : hop.s{hops} {{\n  value {hops}\n  noise gaussian(sigma = 1) assuming stat.g\n}}\n\ncompare chain : end ~ seed\n  at     x = 0\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
    ));
    src
}

#[test]
fn composition_stops_after_six_reductions() {
    // Pass: six hops compose, each adding one.
    let six = case(&hop_chain(6)).check();
    six.assert_clean();
    six.assert_class("chain", "compared");
    six.assert_measure("chain", "chi2", Rat::ZERO);
    assert_eq!(
        six.finding("chain").bridge_id.as_deref(),
        Some("step6(step5(step4(step3(step2(step1(seed.hop.s0))))))")
    );
    // Conflict: the same chain from another seed.
    let off = case(&hop_chain(6).replace("x = 0", "x = 3")).check();
    off.assert_conflict("chain", ConflictKind::DeclaredBudgetExceeded);
    off.assert_measure("chain", "chi2", Rat::int(9));
    // Refusal: a seventh hop is beyond the bounded search.
    let seven = case(&hop_chain(7)).check();
    seven.assert_clean();
    seven.assert_blocked("chain", RefusalReason::MissingBridge);
}

// -- theory inheritance and default boxes ----------------------------------------------------------

const FAMILY: &str = r#"
assumption stat.g             : StatisticalModel
assumption regime.standard    : RegimeApproximation "The standard response."
assumption regime.linear      : RegimeApproximation "Linear in the amplitude."
assumption ontology.candidate : PhysicalOntology "A candidate component."

role demo.signal : Dimensionless

inference signal_fit : demo.signal {
  value 6
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on standard_fit requires regime.standard
}

theory parent {
  amp : Dimensionless in [0, 10]
  assume regime.linear
  def gain = 2
  def spare = 7
  predict demo.signal = amp * gain
    assuming regime.standard
}

theory same extends parent {
}

theory tweaked extends parent {
  def spare = 8
}

theory narrowed extends parent {
  amp : Dimensionless in [5/2, 7/2]
}

theory swapped extends parent {
  assume ontology.candidate
  def gain = 3
}

theory pinned extends parent {
  def amp = 3
}

compare inherits : signal_fit ~ same
  at     amp = 3
  accept chi2 <= 1
  by gaussian_ldlt

compare unrelated_override : signal_fit ~ tweaked
  at     amp = 3
  accept chi2 <= 1
  by gaussian_ldlt

compare narrowed_box : signal_fit ~ narrowed
  accept chi2 <= 1
  by consistency_graph

compare swapped_def : signal_fit ~ swapped
  at     amp = 2
  accept chi2 <= 1
  by gaussian_ldlt

compare pinned_param : signal_fit ~ pinned
  accept chi2 <= 1
  by gaussian_ldlt
"#;

#[test]
fn inherited_group_grants_cover_the_reads_of_every_arm() {
    let base = FAMILY.replace("role demo.signal", "role demo.other : Dimensionless\nmeasurement other : demo.other = 7 +- 1\nrole demo.signal")
        .replace("predict demo.signal = amp * gain\n    assuming regime.standard", "predict pair assuming regime.standard {\n demo.signal = amp * gain\n demo.other = spare\n }");
    for (child, class) in [("narrowed", "compared"), ("tweaked", "blocked")] {
        let src = format!(
            "{base}\ncompare paired: signal_fit, other ~ {child}\n at amp = 3\n accept chi2 <= 1\n by gaussian_ldlt\ncompare single: signal_fit ~ {child}\n at amp = 3\n accept chi2 <= 1\n by gaussian_ldlt"
        );
        let report = case(&src).check();
        report.assert_clean();
        for name in ["paired", "single"] {
            if class == "blocked" {
                report.assert_blocked_by(
                    name,
                    RefusalReason::IncompatibleConditioning,
                    "regime.standard",
                );
            } else {
                report.assert_class(name, class);
                case(&src.replace("value 6", "value 12"))
                    .check()
                    .assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
            }
        }
    }
}

#[test]
fn a_child_theory_inherits_parameters_defs_grants_and_bridges() {
    // Pass: `same` declares nothing, `tweaked` replaces a def the bridge never reads, and `narrowed`
    // only narrows a parameter's box; each keeps the parent's bridge and that bridge's grant.
    let pass = case(FAMILY).check();
    pass.assert_clean();
    for name in ["inherits", "unrelated_override", "narrowed_box"] {
        pass.assert_class(name, "compared");
        assert_eq!(
            pass.finding(name).bridge_id.as_deref(),
            Some("parent.demo.signal")
        );
        let ledger = pass.assumptions(name);
        for inherited in ["regime.linear", "regime.standard"] {
            assert!(ledger.contains(inherited), "{name}: {ledger:?}");
        }
    }
    pass.assert_measure("inherits", "chi2", Rat::ZERO);
    pass.assert_assumptions("inherits", &["regime.linear", "regime.standard", "stat.g"]);

    // Conflict: the inherited bridge reads the child's inherited members at another amplitude.
    let conflict = case(&FAMILY.replace("at     amp = 3", "at     amp = 5")).check();
    for name in ["inherits", "unrelated_override"] {
        conflict.assert_conflict(name, ConflictKind::DeclaredBudgetExceeded);
        conflict.assert_measure(name, "chi2", Rat::int(16));
    }
}

#[test]
fn replacing_what_an_inherited_bridge_reads_drops_that_bridges_grants() {
    // Refusal: `swapped` replaces `gain`, which `parent_signal` reads, and `pinned` replaces the
    // parameter `amp` by a def; the bridge still predicts for them, but no longer vouches for the
    // parent's regime, so the conditioned record refuses them.
    let refused = case(FAMILY).check();
    for name in ["swapped_def", "pinned_param"] {
        refused.assert_blocked_by(
            name,
            RefusalReason::IncompatibleConditioning,
            "regime.standard",
        );
        let ledger = refused.assumptions(name);
        // What the theory itself grants is inherited; only the bridge's own grant is dropped.
        assert!(ledger.contains("regime.linear"), "{name}: {ledger:?}");
    }
    assert!(
        refused
            .assumptions("swapped_def")
            .contains("ontology.candidate")
    );

    // Pass: a child that vouches for the regime itself is compared through the inherited bridge,
    // which reads the child's `gain`: 2 * 3 = 6.
    let vouched = FAMILY.replace(
        "  assume ontology.candidate\n",
        "  assume ontology.candidate, regime.standard\n",
    );
    let pass = case(&vouched).check();
    pass.assert_class("swapped_def", "compared");
    pass.assert_measure("swapped_def", "chi2", Rat::ZERO);
    let standard = &pass.finding("swapped_def").assumptions.assumptions["regime.standard"];
    assert_eq!(standard.introduced_by.as_deref(), Some("signal_fit"));

    // Conflict: at the parent's best amplitude the child's gain overshoots: 3 * 3 = 9.
    let conflict = case(&vouched.replace("at     amp = 2", "at     amp = 3")).check();
    conflict.assert_conflict("swapped_def", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("swapped_def", "chi2", Rat::int(9));
}

#[test]
fn a_childs_own_bridge_replaces_its_parents_for_that_role() {
    // Refusal: the child bridges the role itself, so the parent's bridge and its grant are not
    // inherited for it.
    let own = FAMILY.replace(
        "theory same extends parent {\n}\n",
        "theory same extends parent {\n  predict demo.signal = amp * gain\n}\n\n",
    );
    let refused = case(&own).check();
    refused.assert_clean();
    refused.assert_blocked_by(
        "inherits",
        RefusalReason::IncompatibleConditioning,
        "regime.standard",
    );
    // The parent's other children still inherit the parent's bridge: nothing is ambiguous.
    refused.assert_class("unrelated_override", "compared");

    // Pass: the child's bridge may grant the regime in its own name.
    let granted = own.replace(
        "theory same extends parent {\n  predict demo.signal = amp * gain\n",
        "theory same extends parent {\n  predict demo.signal = amp * gain\n    assuming regime.standard\n",
    );
    let pass = case(&granted).check();
    pass.assert_class("inherits", "compared");
    assert_eq!(
        pass.finding("inherits").bridge_id.as_deref(),
        Some("same.demo.signal")
    );
    let standard = &pass.finding("inherits").assumptions.assumptions["regime.standard"];
    assert_eq!(standard.introduced_by.as_deref(), Some("signal_fit"));

    // Conflict: the child's bridge is the one evaluated.
    let conflict = case(&granted.replace(
        "theory same extends parent {\n  predict demo.signal = amp * gain",
        "theory same extends parent {\n  predict demo.signal = amp * gain + 3",
    ))
    .check();
    conflict.assert_conflict("inherits", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_measure("inherits", "chi2", Rat::int(9));
}

#[test]
fn a_replacing_member_keeps_the_signature_and_dimension_it_replaces() {
    // Pass: the baseline family replaces members by members of the same kind of quantity.
    case(FAMILY).check().assert_clean();

    // Refusal: the inherited bridge would read a length where the parent had a pure number.
    let length = case(&edited(FAMILY, "  def gain = 3\n", "  def gain = 3 m\n")).check();
    let diagnostic = length.assert_code_at(Code::DimensionMismatch, "gain");
    assert!(diagnostic.message.contains("replaces a member of `parent`"));
    assert!(length.report.findings.is_empty());

    // Refusal: a def that takes an argument cannot stand in for a constant.
    let arity = case(&edited(
        FAMILY,
        "  def gain = 3\n",
        "  def gain(x : Dimensionless) = 3 * x\n",
    ))
    .check();
    arity.assert_code_at(Code::DimensionMismatch, "gain");

    // A replacing def keeps each parameter's dimension; only the parameter names may differ.
    let family = edited(
        FAMILY,
        "  def spare = 7\n",
        "  def spare = 7\n  def scale(x : m) : m = 2 * x\n",
    );
    let renamed = "  def spare = 8\n  def scale(y : m) : m = 3 * y\n";
    case(&edited(&family, "  def spare = 8\n", renamed))
        .check()
        .assert_clean();
    let time = "  def spare = 8\n  def scale(x : s) : m = 3 m\n";
    let retyped = case(&edited(&family, "  def spare = 8\n", time)).check();
    let diagnostic = retyped.assert_code_at(Code::DimensionMismatch, "scale");
    assert!(
        diagnostic.message.contains("parameter 1 of `scale`"),
        "{}",
        diagnostic.message
    );
    assert!(retyped.report.findings.is_empty());

    // Refusal: a child member that shadows a global the inherited bridge reads is typed in the arm.
    let global = FAMILY
        .replace("  def gain = 2\n  def spare = 7\n", "  def spare = 7\n")
        .replace("  def gain = 3\n", "  def gain = 3 m\n")
        .replace(
            "role demo.signal : Dimensionless\n",
            "role demo.signal : Dimensionless\n\ndef gain = 2\n",
        );
    let shadowed = case(&global).check();
    let diagnostic = shadowed.assert_code_at(Code::DimensionMismatch, "amp * gain");
    assert!(
        diagnostic.message.contains("inherited by theory `swapped`"),
        "{}",
        diagnostic.message
    );
}

#[test]
fn extends_must_name_a_theory_and_must_not_cycle() {
    let cyclic = "theory first extends second {\n  a : Dimensionless\n}\n\ntheory second extends first {\n  b : Dimensionless\n}\n";
    let checked = case(cyclic).check();
    let cycle = checked.assert_code(Code::DependencyCycle);
    assert!(
        cycle.message.contains("theory `first`"),
        "{}",
        cycle.message
    );
    assert!(
        cycle.message.contains("theory `second`"),
        "{}",
        cycle.message
    );

    let orphan = case("theory child extends nobody {\n  a : Dimensionless\n}\n")
        .check_expecting_diagnostics();
    orphan.assert_code_at(Code::UnresolvedName, "nobody");
}

#[test]
fn an_unbound_parameter_takes_the_theorys_declared_box() {
    // Pass: `narrowed_box` binds nothing, so the search runs over the theory's declared box, which is
    // recorded on the finding and on the ledger as a premise the theory introduced.
    let pass = case(FAMILY).check();
    pass.assert_class("narrowed_box", "compared");
    pass.assert_measure("narrowed_box", "at.amp.lo", rat(5, 2));
    pass.assert_measure("narrowed_box", "at.amp.hi", rat(7, 2));
    let premise = &pass.finding("narrowed_box").assumptions.assumptions["narrowed_box::box.amp"];
    assert_eq!(premise.introduced_by.as_deref(), Some("narrowed"));
    assert_eq!(premise.statement, "amp in [5 / 2, 7 / 2]");

    // The parent's wider box is the default of a child that does not redeclare the parameter.
    let wide = case(&FAMILY.replace("signal_fit ~ narrowed", "signal_fit ~ same")).check();
    wide.assert_class("narrowed_box", "compared");
    wide.assert_measure("narrowed_box", "at.amp.lo", Rat::ZERO);
    wide.assert_measure("narrowed_box", "at.amp.hi", Rat::int(10));

    // Conflict: an explicit `at` overrides the declared box, here onto amplitudes that all miss.
    let moved = FAMILY.replace(
        "compare narrowed_box : signal_fit ~ narrowed\n",
        "compare narrowed_box : signal_fit ~ narrowed\n  at     amp in [4, 5]\n",
    );
    let conflict = case(&moved).check();
    conflict.assert_conflict("narrowed_box", ConflictKind::CertifiedEnclosure);
    conflict.assert_measure("narrowed_box", "at.amp.lo", Rat::int(4));
    conflict.assert_measure("narrowed_box", "at.amp.hi", Rat::int(5));

    // Refusal: a declared box whose bounds do not have the parameter's dimension.
    let dimension = case(&edited(
        FAMILY,
        "amp : Dimensionless in [5/2, 7/2]",
        "amp : Dimensionless in [5/2, 7/2 km]",
    ))
    .check();
    dimension.assert_code_at(Code::DimensionMismatch, "7/2 km");
}

#[test]
fn conditioning_is_local_to_each_observations_producer_closure() {
    let source = r#"
role test.a: Dimensionless
role test.b: Dimensionless
assumption regime.a_only: RegimeApproximation
inference input_a: test.a = 1 +- 1 {
  conditioned on compression requires regime.a_only
}
measurement input_b: test.b = 1 +- 1
theory model {
  predict test.a = 1
  predict test.b = 1
    assuming regime.a_only
}
compare alone: input_a ~ model
  accept chi2 <= 9
  by gaussian_ldlt
compare together: input_a, input_b ~ model
  accept chi2 <= 9
  by gaussian_ldlt

role test.c: Dimensionless
measurement input_c: test.c = 1 +- 1
compare missing: input_a, input_c ~ model
  accept chi2 <= 9
  by gaussian_ldlt
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let source = source.replace("gaussian_ldlt", method);
        let result = case(&source).check();
        result.assert_clean();
        for name in ["alone", "together", "missing"] {
            result.assert_blocked_by(
                name,
                RefusalReason::IncompatibleConditioning,
                "regime.a_only",
            );
        }
        let global = source.replace("theory model {", "theory model {\n assume regime.a_only");
        let pass = case(&global).check();
        for name in ["alone", "together"] {
            pass.assert_class(name, "compared");
        }
        let conflict = source.replace(
            "predict test.a = 1",
            "predict test.a = 10 assuming regime.a_only",
        );
        let conflict = conflict.replace("measurement input_b: test.b = 1 +- 1", "inference input_b: test.b = 1 +- 1 { conditioned on compression requires regime.a_only }");
        case(&conflict).check().assert_conflict(
            "together",
            if method == "gaussian_ldlt" {
                ConflictKind::DeclaredBudgetExceeded
            } else {
                ConflictKind::CertifiedEnclosure
            },
        );
    }
}

#[test]
fn distance_modulus_predictions_carry_their_certified_power_enclosure() {
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let source = format!(
            "import std.astronomy.ladder.parallax\ntheory anchor {{\n mu: mag\n predict astro.distance_megamaser = distance_from_mu(mu)\n}}\ncompare trial: ngc4258_maser ~ anchor\n at mu = 29.397 mag\n accept chi2 <= 1\n by {method}"
        );
        let pass = case(&source).check();
        pass.assert_clean();
        pass.assert_class("trial", "compared");
        if method != "consistency_graph" {
            assert!(pass.measure("trial", "predicted.lo") >= Rat::dec("7.57"));
            assert!(pass.measure("trial", "predicted.hi") <= Rat::dec("7.58"));
        }
        case(&source.replace("29.397", "30.0"))
            .check()
            .assert_class("trial", "conflict");
    }
}

#[test]
fn validated_gaussian_sigma_brackets_the_exact_variance() {
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let source = format!(
            "role demo.mag: mag\nmeasurement datum: demo.mag {{\n value 0.01 mag\n noise gaussian(sigma = sqrt(0.00083513407479) * 1 mag)\n}}\ntheory fixed {{ predict demo.mag = 0 mag }}\ncompare trial: datum ~ fixed\n accept chi2 <= 1\n by {method}"
        );
        let pass = case(&source).check();
        pass.assert_clean().assert_class("trial", "compared");
        let key = if method == "consistency_graph" {
            "chi2_min"
        } else {
            "chi2"
        };
        use plumb::evaluate::num::q_from_str;
        let exact = q_from_str("10000000000/83513407479").unwrap();
        let measures = &pass.finding("trial").measures;
        let value = |suffix| q_from_str(&measures[&format!("{key}.{suffix}")]).unwrap();
        assert!(value("lo") <= exact && exact <= value("hi"));
        case(&source.replace("value 0.01", "value 1"))
            .check()
            .assert_class("trial", "conflict");
        case(&source.replace("sqrt(0.00083513407479)", "(sqrt(2) - sqrt(2))"))
            .check()
            .assert_blocked("trial", RefusalReason::NonPositiveDefiniteCovariance);
    }
}

#[test]
fn positive_scalings_preserve_both_forms_of_supernova_log_magnitude() {
    let base = r#"
role sn.apparent: mag
def d_l_series(z, H0: km/s/Mpc, q0, j0): Mpc = c / H0 * z * (1 + (1 - q0) * z / 2 - (1 - q0 - 3 * q0^2 + j0) * z^2 / 6)
theory amplitude {
 A
 H0: km/s/Mpc
 predict sn.apparent(z) = 5 mag * log10(A * d_l_series(z, H0, -0.55, 1) / 10 pc)
}
theory offset {
 M_B: mag
 H0: km/s/Mpc
 predict sn.apparent(z) = M_B + 5 mag * log10(d_l_series(z, H0, -0.55, 1) / 10 pc)
}
claim amp: forall s in (0, inf), invariant amplitude.sn.apparent under (A, H0) -> (s * A, s * H0)
 by exact_scaling
claim mb: forall s in (0, inf), invariant offset.sn.apparent under (M_B, H0) -> (M_B + 5 mag * log10(s), s * H0)
 by exact_scaling
"#;
    let pass = case(base).check();
    pass.assert_clean()
        .assert_class("amp", "conditional_result");
    pass.assert_class("mb", "conditional_result");
    case(&base.replace("M_B + 5 mag * log10(s)", "M_B + 4 mag * log10(s)"))
        .check()
        .assert_class("mb", "conflict");
    case(&base.replace("(0, inf)", "[-2, -1]"))
        .check()
        .assert_blocked("mb", RefusalReason::DomainViolation);
}

#[test]
fn log_scaling_images_require_positive_arguments_on_the_whole_domain() {
    for (range, arg) in [("[-1, 2]", "s"), ("[1, 2]", "x + s"), ("[1, 2]", "-s * x")] {
        let source = format!(
            "def constant_output(x) = 1\nclaim test: forall s in {range}, invariant constant_output under (x) -> (log10({arg}))\n by exact_scaling"
        );
        case(&source).check().assert_class("test", "unresolved");
    }
}

#[test]
fn release_bound_manifests() {
    let source = r#"
role demo.flux: mag
catalogue sky: "Stable object IDs"
release dr: "Survey release" objects sky
artifact ax: Axes from "first.json" release dr
artifact bx: Axes from "second.json" release dr
"#;
    let axes = FLUX_AXES.replace("\"r1\",", "\"r1\",\"object\":\"SN1\",");
    let fixture = |src: &str, second: &str| {
        case(src)
            .with_artifact("ax", axes.as_bytes().to_vec())
            .with_artifact("bx", second.as_bytes().to_vec())
    };
    fixture(source, &axes).check().assert_clean();
    fixture(source, &axes.replace("z=1", "z=9"))
        .check_expecting_diagnostics()
        .assert_code_at(Code::ReleaseRowConflict, "dr");
    fixture(&source.replace("objects sky", ""), &axes)
        .check_expecting_diagnostics()
        .assert_code_at(Code::ReleaseRowConflict, "dr");
    fixture(
        &source.replace("objects sky", "objects sky covariance ax"),
        &axes,
    )
    .check_expecting_diagnostics()
    .assert_code_at(Code::ArtifactShapeMismatch, "ax");
    fixture(&source.replace("release dr\n", "release missing\n"), &axes)
        .check_expecting_diagnostics()
        .assert_code_at(Code::UnresolvedName, "missing");
}

#[test]
fn csv_covariance_includes_and_shape_diagnostics() {
    let source = r#"role demo.flux: mag
artifact ax: Axes from "a"
artifact cov: CSV from "c" axes ax, ax layout matrix includes zp
nuisance zp: mag ~ gaussian(sigma = 0.01 mag)
measurement yy: Vector[ax, mag] {value 0 mag shared zp along ones noise gaussian(cov = cov)}
theory fixed {predict demo.flux = 0 mag}
compare agreement: yy ~ fixed accept chi2 <= 1 by gaussian_ldlt"#;
    let fixture = |s: &str, bytes: &[u8]| {
        case(s)
            .with_artifact("ax", FLUX_AXES.as_bytes().to_vec())
            .with_artifact("cov", bytes.to_vec())
    };
    fixture(source, b"1,0\n0,1")
        .check_expecting_diagnostics()
        .assert_code_at(Code::NuisanceDoubleCounted, "zp");
    let clean = source.replace(" includes zp", "");
    let mismatch = fixture(&clean, b"1,0,0\n0,1,0").check_expecting_diagnostics();
    assert!(
        mismatch
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::ArtifactShapeMismatch)
    );
    let lfs = b"version https://git-lfs.github.com/spec/v1\n";
    let invalid = fixture(&clean, lfs).check_expecting_diagnostics();
    assert!(
        invalid
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::InvalidDataArtifact)
    );
    invalid.assert_blocked("agreement", RefusalReason::MissingAsset);
}

const RULE_DOMAIN: &str = r#"
roles demo {
  distance: km
  offset: m
  response
}
theory ruler {
  x in [0, 2] km
  predict demo.distance = x
}
rule subtract_baseline: (demo.distance) -> demo.offset = distance - 1 km
rule respond: (demo.offset) -> demo.response
  valid when 0 m <= offset
  = 1
measurement datum: demo.response = 1 +- 0.1
compare point: datum ~ ruler at x = 1000 m accept chi2 <= 1 by gaussian_ldlt
compare boxed: datum ~ ruler at x in [1 km, 2 km] accept chi2 <= 1 by consistency_graph
"#;

#[test]
fn rule_domain_checks_the_composed_input_even_when_the_output_is_constant() {
    let evaluated = case(RULE_DOMAIN).check();
    evaluated.assert_clean();
    for name in ["point", "boxed"] {
        evaluated.assert_class(name, "compared");
    }

    let partial = RULE_DOMAIN
        .replace("1000 m", "999 m")
        .replace("[1 km, 2 km]", "[0 km, 2 km]");
    let rejected = case(&partial).check();
    for name in ["point", "boxed"] {
        rejected.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let conflict = case(&RULE_DOMAIN.replace("= 1 +-", "= 2 +-")).check();
    conflict.assert_conflict("point", ConflictKind::DeclaredBudgetExceeded);
    conflict.assert_conflict("boxed", ConflictKind::CertifiedEnclosure);

    let alternate = format!("{partial}\nrule alternate: (demo.distance) -> demo.response = 1");
    let forked = case(&alternate).check();
    let direct = case(&alternate.replace(
        "predict demo.distance",
        "predict demo.response = 1\n  predict demo.distance",
    ))
    .check();
    for name in ["point", "boxed"] {
        forked.assert_blocked(name, RefusalReason::AmbiguousBridge);
        direct.assert_class(name, "compared");
    }
}

#[test]
fn rule_domain_refuses_an_input_that_takes_coordinates() {
    let coordinates = RULE_DOMAIN.replace(
        "predict demo.distance = x",
        "predict demo.distance = x\n  predict demo.offset(z) = z * 1 m",
    );
    let indirect = RULE_DOMAIN
        .replace(
            "predict demo.distance = x",
            "predict raw {
 demo.distance = offset(1 kg)
 demo.offset(z) = z
 }",
        )
        .replace(
            "rule subtract_baseline: (demo.distance) -> demo.offset = distance - 1 km",
            "",
        )
        .replace(
            "(demo.offset) -> demo.response",
            "(demo.distance) -> demo.response",
        )
        .replace("0 m <= offset", "1 m == distance");
    for source in [coordinates, indirect] {
        let checked = case(&source).check();
        checked.assert_clean();
        for name in ["point", "boxed"] {
            checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
        }
    }
}

#[test]
fn rule_domain_handles_closed_open_and_undefined_inputs() {
    for (bound, point, boxed) in [
        ("offset <= 1 km", true, true),
        ("offset < 1 km", true, false),
        ("offset == 0 m", true, false),
        ("offset != 0 m", false, false),
        ("offset != -1 m", true, true),
    ] {
        let checked = case(&RULE_DOMAIN.replace("0 m <= offset", bound)).check();
        checked.assert_clean();
        for (name, valid) in [("point", point), ("boxed", boxed)] {
            if valid {
                checked.assert_class(name, "compared");
            } else {
                checked.assert_blocked(name, RefusalReason::DomainViolation);
            }
        }
    }
    let singular = RULE_DOMAIN.replace("distance - 1 km", "1 m / (distance / (1 km) - 1)");
    let checked = case(&singular).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked(name, RefusalReason::DomainViolation);
    }
}

#[test]
fn rule_domain_uses_the_input_producers_lexical_scope_and_parameter_units() {
    let shadowed = RULE_DOMAIN
        .replace("theory ruler {", "def baseline: m = -2 km\ntheory ruler {")
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = baseline",
        )
        .replace("at x = 1000 m", "at baseline = 2 kg")
        .replace("at x in [1 km, 2 km]", "at baseline = 2 kg");
    let checked = case(&shadowed).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let opaque = RULE_DOMAIN
        .replace("x in [0, 2] km", "x: Theory")
        .replace("1000 m", "1000 kg")
        .replace("x in [1 km, 2 km]", "x = 1000 kg");
    let checked = case(&opaque).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let foreign = RULE_DOMAIN
        .replace(
            "theory ruler {",
            "theory foreign { x: kg
 def projected: km = x * (1 km / (1 kg)) }
theory ruler {",
        )
        .replace("x in [0, 2] km", "x: s")
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = foreign.projected",
        )
        .replace("at x = 1000 m", "at x = 2 s")
        .replace("at x in [1 km, 2 km]", "at x = 2 s");
    let checked = case(&foreign).check();
    for name in ["point", "boxed"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
    }
    let mixed = RULE_DOMAIN
        .replace(
            "theory ruler {",
            "def project(t: s, d: m): m = t / (1 s) * d
theory ruler {",
        )
        .replace(
            "predict demo.distance = x",
            "predict demo.distance = project(d = 1 m, 1000 m)",
        );
    case(&mixed).check().assert_code(Code::DimensionMismatch);
    let wrong_unit = RULE_DOMAIN.replace("~ ruler at x = 1000 m", "~ joint(ruler) at x = 1000 kg");
    case(&wrong_unit)
        .check()
        .assert_code(Code::DimensionMismatch);
}

#[test]
fn rule_domain_refuses_implicit_cells_with_unknown_input_units() {
    let source = FLUX.replace("role demo.flux : mag", "role demo.time: s\nrole demo.flux : mag")
        .replace("value flux_table[\"m\"]", "value 1 mag")
        .replace("predict demo.flux(z) = k * z\n}", "predict demo.time = flux_table[\"m\"]\n}\nrule response: (demo.time) -> demo.flux valid when time > 0 s = 1 mag");
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let checked = flux_case(&source.replace("gaussian_ldlt", method), FLUX_AXES).check();
        checked.assert_clean();
        checked.assert_blocked_by("row_fit", RefusalReason::DomainViolation, "response");
    }
}

#[test]
fn composed_rule_guard_reports_the_denominator_and_ignores_unreached_rules() {
    let guarded = RULE_DOMAIN.replace(
        "= distance - 1 km",
        "valid when 1 km != distance = 1 m / (distance / (1 km) - 1)",
    );
    let outside = case(&guarded).check();
    outside.assert_clean();
    for name in ["point", "boxed"] {
        outside.assert_blocked_by(name, RefusalReason::DomainViolation, "subtract_baseline");
    }
    let valid = guarded
        .replace("1000 m", "2000 m")
        .replace("[1 km, 2 km]", "[1.5 km, 2 km]");
    let checked = case(&valid).check();
    checked.assert_clean();
    for name in ["point", "boxed"] {
        checked.assert_class(name, "compared");
    }
    let direct = guarded.replace(
        "predict demo.distance",
        "predict demo.response = 1\n  predict demo.distance",
    );
    let checked = case(&direct).check();
    checked.assert_clean();
    for name in ["point", "boxed"] {
        checked.assert_class(name, "compared");
    }
    let cycle = format!(
        "{valid}\nrule back: (demo.offset) -> demo.distance valid when offset > 0 m = 2 km"
    );
    case(&cycle).check().assert_code(Code::DependencyCycle);
}

#[test]
fn an_at_binding_cannot_replace_an_observation_guard_threshold() {
    let source = "role test.y
role test.input
convention ceiling: Dimensionless = -1
assumption stat.local: StatisticalModel
inference datum: test.y = 0 +- 1 {
  conditioned on local_template requires stat.local valid when predicted <= ceiling
}
theory M {
  t: Dimensionless
  predict test.input = t
  assume stat.local
}
rule guarded: (test.input) -> test.y valid when input >= 0 = input
compare point: datum ~ M at t = 0, ceiling = 1 accept chi2 <= 1 by gaussian_ldlt
compare box: datum ~ M at t = 0, ceiling = 1 accept chi2 <= 1 by consistency_graph";
    let checked = case(source).check();
    checked.assert_clean();
    for name in ["point", "box"] {
        checked.assert_blocked_by(name, RefusalReason::DomainViolation, "datum");
    }
}

#[test]
fn a_guarded_integral_cannot_assume_units_for_a_nonzero_endpoint() {
    for (range, valid) in [
        ("range(1 m, 2 km)", true),
        ("range(0, 2 km)", true),
        ("range(2 km, 0)", true),
        ("range(1, 2 km)", false),
        ("range(2 km, 1)", false),
    ] {
        let source = RULE_DOMAIN.replace(
            "predict demo.distance = x",
            &format!("predict demo.distance = abs(integral(u in {range}, 1))"),
        );
        let checked = case(&source).check();
        checked.assert_clean();
        for name in ["point", "boxed"] {
            if valid {
                checked.assert_class(name, "compared");
            } else {
                checked.assert_blocked_by(name, RefusalReason::DomainViolation, "respond");
            }
        }
    }
}

#[test]
fn noise_none_requires_a_declared_premise_and_a_single_noise_stage() {
    let source = "role x: Dimensionless\nassumption stat.fixed: StatisticalModel\nmeasurement member: x { value 1 noise none assuming stat.fixed }";
    case(source).check().assert_clean();
    for (stages, code) in [
        ("value 2", Code::DuplicateClause),
        ("noise none", Code::UnexpectedToken),
        ("noise none assuming stat.missing", Code::UnresolvedName),
        (
            "noise gaussian(sigma = 1) noise none assuming stat.fixed",
            Code::DuplicateClause,
        ),
        (
            "noise none assuming stat.fixed noise gaussian(sigma = 1)",
            Code::DuplicateClause,
        ),
    ] {
        case(&source.replace("noise none assuming stat.fixed", stages))
            .check_expecting_diagnostics()
            .assert_code(code);
    }
}

#[test]
fn unused_prediction_arms_do_not_calibrate_the_tested_role() {
    let src = r#"
assumption calib.sibling: CalibrationAndInstrument
role demo.a
role demo.b
measurement datum: demo.a = 0 +- 1
measurement sibling: demo.b = 0 +- 1 assuming calib.sibling
theory base {
  predict pair {
    demo.a = 0
    demo.b = datum + sibling
  }
}
compare trial: datum ~ base accept chi2 <= 1 by gaussian_ldlt
"#;
    for model in ["base", "base.pair"] {
        let source = src.replace("~ base ", &format!("~ {model} "));
        let pass = case(&source).check();
        pass.assert_clean();
        pass.assert_class("trial", "compared");
        assert!(!pass.assumptions("trial").contains("calib.sibling"));
        case(&source.replace("demo.a = 0\n", "demo.a = 10\n"))
            .check()
            .assert_conflict("trial", ConflictKind::DeclaredBudgetExceeded);
        case(&source.replace("demo.a = 0\n", "demo.a = datum\n"))
            .check()
            .assert_blocked("trial", RefusalReason::CircularCalibration);
    }
}

#[test]
fn compare_at_trailing_unit_box_passes_conflicts_and_refuses_incompatible_units() {
    let source = r#"
role sn.mag : mag
measurement m_b : sn.mag = -19.3 +- 0.05 mag
theory candle {
  M_B : mag
  predict sn.mag = M_B
}
compare check_box : m_b ~ candle
  at M_B in [-19.6, -19.1] mag
  accept chi2 <= 4
  by consistency_graph
"#;
    let pass = case(source).check();
    pass.assert_clean();
    pass.assert_class("check_box", "compared");

    let conflict = case(&source.replace("[-19.6, -19.1] mag", "[-18.5, -18.0] mag")).check();
    conflict.assert_conflict("check_box", ConflictKind::CertifiedEnclosure);

    let wrong_unit = source.replace("[-19.6, -19.1] mag", "[-19.6, -19.1] m");
    case(&wrong_unit)
        .check_expecting_diagnostics()
        .assert_code(Code::DimensionMismatch);
}

#[test]
fn shared_gaussian_nuisance_correlates_unlike_observables_via_dimensioned_along() {
    let source = r#"
assumption calib.laser : CalibrationAndInstrument
role demo.time : s
role demo.mag : mag
role demo.dist : Mpc
nuisance cal : m ~ gaussian(sigma = 10 cm) assuming calib.laser
nuisance zp : mag ~ gaussian(sigma = 0.1 mag) assuming calib.laser
nuisance scale_mpc : Mpc ~ gaussian(sigma = 2 Mpc) assuming calib.laser
measurement obs_t : demo.time as s {
  value 1 s
  shared cal along 10 s/m
  noise gaussian(sigma = 1 s)
}
measurement obs_m : demo.mag as mag {
  value 1 mag
  shared cal along 10 mag/m
  noise gaussian(sigma = 1 mag)
}
measurement obs_d : demo.dist as Mpc {
  value 10 Mpc
  shared zp along 5 Mpc/mag
  noise gaussian(sigma = 1 Mpc)
}
measurement obs_m_from_mpc : demo.mag as mag {
  value 2 mag
  shared scale_mpc along 0.5 mag/Mpc
  noise gaussian(sigma = 1 mag)
}
theory model {
  t0 in [-2, 2] s
  m0 in [-2, 2] mag
  d0 in [8, 12] Mpc
  predict demo.time = t0
  predict demo.mag = m0
  predict demo.dist = d0
}
compare aligned_ldlt : obs_t, obs_m ~ model
  at t0 = 0 s, m0 = 0 mag
  accept chi2 <= 1
  by gaussian_ldlt
compare opposed_ldlt : obs_t, obs_m ~ model
  at t0 = 0 s, m0 = 2 mag
  accept chi2 <= 1
  by gaussian_ldlt
compare parsec_along : obs_d ~ model
  at d0 = 9 Mpc
  accept chi2 <= 1
  by gaussian_ldlt
compare mpc_nuisance_along : obs_m_from_mpc ~ model
  at m0 = 0 mag
  accept chi2 <= 3
  by gaussian_ldlt
compare aligned_graph : obs_t, obs_m ~ model
  at t0 in [-0.1, 0.1] s, m0 in [-0.1, 0.1] mag
  accept chi2 <= 1
  by consistency_graph
compare opposed_graph : obs_t, obs_m ~ model
  at t0 in [-0.1, 0.1] s, m0 in [1.9, 2.1] mag
  accept chi2 <= 1
  by consistency_graph
"#;
    let checked = case(source).check();
    checked.assert_clean();
    // Covariance is [[2, 1], [1, 2]]: aligned residual (1, 1) has chi2 = 2/3; opposed (1, -1) has chi2 = 2.
    checked.assert_class("aligned_ldlt", "compared");
    assert_eq!(checked.measure("aligned_ldlt", "chi2").to_string(), "2/3");
    checked.assert_conflict("opposed_ldlt", ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(checked.measure("opposed_ldlt", "chi2").to_string(), "2");
    // obs_d variance = 1^2 + (0.1 * 5)^2 = 5/4; residual 1 Mpc -> chi2 = 4/5.
    checked.assert_class("parsec_along", "compared");
    assert_eq!(checked.measure("parsec_along", "chi2").to_string(), "4/5");
    // obs_m_from_mpc variance = 1^2 + (2 * 0.5)^2 = 2; residual 2 mag -> chi2 = 2.
    checked.assert_class("mpc_nuisance_along", "compared");
    assert_eq!(
        checked.measure("mpc_nuisance_along", "chi2").to_string(),
        "2"
    );
    checked.assert_class("aligned_graph", "compared");
    checked.assert_conflict("opposed_graph", ConflictKind::CertifiedEnclosure);

    for bad_along in ["along 10", "along 10 kg/m"] {
        case(&source.replace("along 10 s/m", bad_along))
            .check_expecting_diagnostics()
            .assert_code(Code::DimensionMismatch);
    }
}

#[test]
fn expanded_builtin_physics_units_convert_exactly_and_reject_mismatches() {
    let source = r#"
claim len_mm : 1000 mm == 1 m by exact_rational
claim len_fm : 1 fm == 1e-15 m by exact_rational
claim time_ms : 1000 ms == 1 s by exact_rational
claim time_us : 1000 us == 1 ms by exact_rational
claim time_ns : 1000 ns == 1 us by exact_rational
claim freq_khz : 1000 kHz == 1 MHz by exact_rational
claim temp_mk : 1000 mK == 1 K by exact_rational
claim energy_mev : 1000 meV == 1 eV by exact_rational
claim energy_kev : 1000 keV == 1 MeV by exact_rational
claim energy_erg : 1 erg == 1e-7 J by exact_rational
claim area_barn : 1 barn == 1e-28 m^2 by exact_rational
claim area_prefixes : 1e3 mbarn == 1e6 ubarn == 1e9 nbarn == 1e12 pbarn == 1e15 fbarn == 1 barn by exact_rational
claim flux_jy : 1 Jy == 1e-26 W/m^2/Hz by exact_rational
claim flux_kg : 1 Jy == 1e-26 kg/s^2 by exact_rational
claim flux_prefixes : 1000 mJy == 1 Jy == 1e-3 kJy by exact_rational
claim field_gauss : 10000 gauss == 1 T by exact_rational
claim wrong_barn : 1 barn == 2e-28 m^2 by exact_rational
"#;
    let checked = case(source).check();
    checked.assert_clean();
    for name in [
        "len_mm",
        "len_fm",
        "time_ms",
        "time_us",
        "time_ns",
        "freq_khz",
        "temp_mk",
        "energy_mev",
        "energy_kev",
        "energy_erg",
        "area_barn",
        "area_prefixes",
        "flux_jy",
        "flux_kg",
        "flux_prefixes",
        "field_gauss",
    ] {
        checked.assert_class(name, "conditional_result");
    }
    checked.assert_conflict("wrong_barn", ConflictKind::ExactWitness);

    case("claim bad_dim : 1 barn == 1 Jy by exact_rational")
        .check_expecting_diagnostics()
        .assert_code(Code::DimensionMismatch);
    case("claim no_bare_g : 1 G == 1e-4 T by exact_rational")
        .check_expecting_diagnostics()
        .assert_code(Code::UnknownUnit);
}
