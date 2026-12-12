use plumb::check::{MemoryStore, Report, audit_with_modules, check_with_modules, elaborate};
use plumb::domain::{AdmissionStatus, AssumptionKind, AuditStatus, Disposition, RefusalReason};
use plumb::evaluate::lean;
use plumb::syntax::{
    diag::Code,
    parser::{dump, format, parse},
    resolve::resolve_program,
    span::{FileId, SourceFile},
};
use std::collections::{BTreeMap, BTreeSet};

fn check(text: &str, library: &[(&str, &str)]) -> Report {
    check_with_modules(
        &[SourceFile::new("entry.plumb", text)],
        &modules(library),
        &MemoryStore::default(),
    )
}

fn modules(library: &[(&str, &str)]) -> BTreeMap<String, SourceFile> {
    library
        .iter()
        .enumerate()
        .map(|(i, &(name, text))| {
            (
                name.to_owned(),
                SourceFile::with_id(FileId(i as u32 + 1), format!("{name}.plumb"), text),
            )
        })
        .collect()
}

fn clean(report: &Report) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
}

fn blocked(report: &Report, block: &str, assumption: &str) {
    assert!(
        matches!(&report.findings[block].disposition,
            Disposition::Blocked {
                reason: RefusalReason::MissingAssumption | RefusalReason::IncompatibleConditioning,
                blocked_by: Some(req), ..
            } if req == assumption),
        "{:?}",
        report.findings[block]
    );
}

const DISTANCE_MIXINS: &str = r#"
assumption regime.compressed : regime
assumption calibration.split : calibration
assumptions cal = calibration.split
assumptions review.early = regime.compressed, cal, regime.compressed
convention zero_point : mag = 40 mag
role sn.des_modulus : mag
role sn.legacy_modulus : mag
role bao.ratio : Dimensionless
role bao.reviewed : Dimensionless

mixin common_distance {
  param offset in [-1, 1] mag
  def modulus(z : Dimensionless) : mag = zero_point + slope(z)
}
mixin split {
  include common_distance
  predict moduli assuming review.early {
    sn.des_modulus(z) = modulus(z) + offset
    sn.legacy_modulus(z) = des_modulus(z) - offset
  }
}
mixin acoustic {
  include common_distance
  assume cal
  predict bao.ratio = distance / ruler
}
rule reviewed : (bao.ratio) -> bao.reviewed
  requires cal
  grants review.early
  = ratio
"#;

#[test]
fn selective_composition_imports_nested_dependencies_and_reads_the_host() {
    let text = r#"
import library.distance (split, acoustic, reviewed, review.early as early)
theory background {
  def slope(z : Dimensionless) : mag = z * 2 mag
  def distance = 1470 Mpc
  def ruler = 147 Mpc
}
theory combined extends background {
  include library.distance.split
  include acoustic
  include split
}
inference sn : sn.des_modulus = 41 +- 1 mag {
  conditioned on compression requires early
}
inference bao : bao.reviewed = 10 +- 1 {
  conditioned on compression requires library.distance.review.early
}
measurement legacy : sn.legacy_modulus = 41 +- 1 mag assuming early
compare supernova : sn, legacy ~ combined
  at z = 0.5, offset = 0 mag
  by gaussian_ldlt
compare acoustic_scale : bao ~ combined
  by gaussian_ldlt
"#;
    let report = check(text, &[("library.distance", DISTANCE_MIXINS)]);
    clean(&report);
    for block in ["supernova", "acoustic_scale"] {
        assert_eq!(report.findings[block].disposition.class_key(), "compared");
        assert_eq!(report.findings[block].measures["chi2"], "0");
        for assumption in ["regime.compressed", "calibration.split"] {
            assert!(report.findings[block].assumptions.contains(assumption));
        }
    }
}

#[test]
fn direct_members_and_predictions_take_precedence_over_mixins_and_parents() {
    let report = check(
        r#"
role signal.amount : Dimensionless
measurement mixin_reading : signal.amount = 2 +- 1
measurement direct_reading : signal.amount = 3 +- 1
theory parent {
  def response = 1
  predict signal.amount = response
}
mixin alternate {
  def response = 2
  predict signal.amount = response
}
theory mixed { include alternate }
theory direct extends parent {
  include alternate
  override def response = 3
  override predict signal.amount = response
}

claim effective_member: mixed.response == 2 by exact_rational
compare from_mixin : mixin_reading ~ mixed by gaussian_ldlt
compare from_theory : direct_reading ~ direct by gaussian_ldlt
"#,
        &[],
    );
    clean(&report);
    for name in ["from_mixin", "from_theory"] {
        assert_eq!(report.findings[name].measures["chi2"], "0");
    }
    assert_eq!(
        report.findings["effective_member"].disposition.class_key(),
        "conditional_result"
    );
}

#[test]
fn lean_lowering_sees_composed_members_and_expanded_claim_premises() {
    let source = SourceFile::new(
        "proof.plumb",
        r#"
assumption premise.rational : mathematical
assumptions exact = premise.rational
mixin correction { def value_at(x : Dimensionless) = normalization * x }
theory calibrated {
  def normalization = 2
  include correction
}
claim identity : calibrated.value_at(3) == 6
  assuming exact
  by exact_rational
"#,
    );
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (resolved, diagnostics) =
        resolve_program(&[parsed.module], &BTreeMap::new(), &BTreeSet::new());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (program, diagnostics) = elaborate(resolved, &[source], &MemoryStore::default());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let claim = &program.resolved.claims["identity"];
    let goal = lean::lower(&program, claim).unwrap();
    assert!(goal.proposition.contains('*'), "{}", goal.proposition);
    assert!(goal.proposition.contains('6'), "{}", goal.proposition);
}

#[test]
fn formatter_and_ir_are_deterministic_for_composition() {
    let text = r#"
assumptions statistical { stat.gaussian }
assumptions all.premises=stat.gaussian,stat.gaussian
role test.signal:Dimensionless
theory parent { assume all.premises }
mixin shift {include offset
  predict test.signal = gain
}
mixin offset { def gain=2 }
theory child extends parent {
  relax all.premises
  include shift
  def include = gain
}
"#;
    let source = SourceFile::new("format.plumb", text);
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let formatted = format(&parsed.module, &source);
    let formatted = SourceFile::new("format.plumb", formatted);
    let parsed = parse(&formatted);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    assert_eq!(format(&parsed.module, &formatted), formatted.text);
    let dumped = dump(&parsed.module);
    for form in [
        "(assumptions all.premises",
        "(mixin shift",
        "(include offset)",
        "(relax all.premises)",
    ] {
        assert!(dumped.contains(form), "{dumped}");
    }
    let original = check(text, &[]);
    let canonical = check(&formatted.text, &[]);
    clean(&original);
    clean(&canonical);
    assert_eq!(original.ir_sha256, canonical.ir_sha256);
    let kept = check(&text.replace("relax all.premises", ""), &[]);
    clean(&kept);
    assert_ne!(original.ir_sha256, kept.ir_sha256);
}

#[test]
fn composed_and_expanded_theories_have_the_same_conflicts() {
    let observations = r#"
assumption regime.withheld : regime
role test.first : Dimensionless
role test.second : Dimensionless
role test.sum : Dimensionless
measurement first : test.first = 0 +- 0.1
measurement second : test.second = 0 +- 0.1
measurement sum_obs : test.sum = 2 +- 0.1

compare first_point : first ~ model
  at x = 1
  accept chi2 <= 4
  by gaussian_ldlt
compare network : first, second, sum_obs ~ model
  accept chi2 <= 4
  by consistency_graph
"#;
    let expanded = r#"
theory model {
  param x in [-4, 4]
  param y in [-4, 4]
  predict test.first = x
  predict test.second = y
  predict test.sum = x + y
}
"#;
    let composed = r#"
theory parent {
  param x in [-4, 4]
  assume regime.withheld
  predict test.first = x assuming regime.withheld
}
mixin graph_output {
  param y in [-4, 4]
  predict test.second = y
  predict test.sum = x + y
}
theory model extends parent {
  relax regime.withheld
  include graph_output
}
"#;
    let plain = check(&format!("{observations}{expanded}"), &[]);
    let mixed = check(&format!("{observations}{composed}"), &[]);
    clean(&plain);
    clean(&mixed);
    for name in ["first_point", "network"] {
        let a = &plain.findings[name];
        let b = &mixed.findings[name];
        assert_eq!(a.disposition.class_key(), "conflict");
        assert_eq!(a.disposition, b.disposition);
        assert_eq!(a.measures, b.measures);
        assert!(!b.assumptions.contains("regime.withheld"));
    }
}

#[test]
fn invalid_compositions_fail_statically() {
    let common = r#"
assumption regime.known : regime
role test.value : s
measurement reading : test.value = 1 +- 1 s
scope referee { check signal: reading accept chi2 <= 4 }
theory base {}
mixin template {}
"#;
    for (snippet, code, detail) in [
        (
            "assumptions a = b\nassumptions b = a",
            Code::DependencyCycle,
            "assumption bundle cycle",
        ),
        (
            "mixin a { include b }\nmixin b { include a }",
            Code::DependencyCycle,
            "mixin inclusion cycle",
        ),
        (
            "assumptions bad = regime.unknown",
            Code::UnresolvedName,
            "regime.unknown",
        ),
        (
            "theory child { include missing }",
            Code::UnresolvedName,
            "as a mixin",
        ),
        (
            "theory child extends base { relax regime.unknown }",
            Code::InvalidComposition,
            "regime.unknown",
        ),
        (
            "theory child extends base { relax regime.known }",
            Code::InvalidComposition,
            "do not grant it",
        ),
        (
            "mixin a { param x }\nmixin b { param x }\ntheory child { include a\ninclude b }",
            Code::DuplicateDefinition,
            "both declare member",
        ),
        (
            "mixin a { def x = 1 }\nmixin b { def x = 2 }\ntheory child { include a\ninclude b }",
            Code::DuplicateDefinition,
            "both declare member",
        ),
        (
            "mixin a { predict test.value = 1 s }\nmixin b { predict test.value = 2 s }\ntheory child { include a\ninclude b }",
            Code::DuplicateDefinition,
            "both target role",
        ),
        (
            "compare trial : reading ~ template by gaussian_ldlt",
            Code::UnresolvedName,
            "template",
        ),
        (
            "theory child extends template {}",
            Code::UnresolvedName,
            "as a theory",
        ),
        (
            "predict test.value for template = 1 s",
            Code::ExpectedItem,
            "predict",
        ),
        (
            "mixin a { predict test.value = missing }\ntheory child { include a }",
            Code::UnresolvedName,
            "missing",
        ),
        (
            "mixin a { predict test.value = member }\ntheory child { include a\ndef member = 1 m }",
            Code::DimensionMismatch,
            "role",
        ),
    ] {
        let report = check(&format!("{common}{snippet}\n"), &[]);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == code && d.message.contains(detail)),
            "{snippet}\n{:?}",
            report.diagnostics
        );
    }
    let report = check(
        "import lab\naudit template against referee",
        &[("lab", common)],
    );
    assert!(
        report.diagnostics.iter().any(|d| {
            d.code == Code::UnresolvedName && d.message.contains("audit theory `template`")
        }),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn replacements_require_existing_distinct_targets_even_through_aliases() {
    let lab = r#"
assumption regime.reviewed : regime
assumptions review = regime.reviewed
role demo.length : m
role demo.other : m
mixin component {
  param scale in [0, 2]
  def offset = 1 m
  predict demo.length = scale * offset assuming review
}
theory base { include component }
"#;
    let imports = "import lab (base as parent, component, demo.length as length, demo.other as other, regime.reviewed as approved, review)";
    for (body, expected) in [
        ("param scale", Code::InvalidComposition),
        ("def offset = 1 m", Code::InvalidComposition),
        ("predict length = 2 m", Code::InvalidComposition),
        ("include component", Code::InvalidComposition),
        ("override param typo in [0, 1]", Code::InvalidComposition),
        ("override def typo = 1", Code::InvalidComposition),
        ("override predict other = 1 m", Code::InvalidComposition),
        (
            "override predict group { length = 1 m other = 2 m }",
            Code::InvalidComposition,
        ),
        (
            "override param scale override param scale",
            Code::DuplicateDefinition,
        ),
        (
            "override param scale override def scale = 1",
            Code::DuplicateDefinition,
        ),
        (
            "override def offset = 1 m override def offset = 2 m",
            Code::DuplicateDefinition,
        ),
        (
            "override predict a { length = 1 m } override predict b { lab.demo.length = 2 m }",
            Code::DuplicateDefinition,
        ),
        ("relax review, approved", Code::DuplicateClause),
        ("relax review relax approved", Code::DuplicateClause),
        ("relax review assume approved", Code::InvalidComposition),
        (
            "relax approved override predict length = 1 m assuming review",
            Code::InvalidComposition,
        ),
    ] {
        let text = format!("{imports}\ntheory child extends parent {{ {body} }}");
        let report = check(&text, &[("lab", lab)]);
        assert!(
            report.diagnostics.iter().any(|d| d.code == expected),
            "{body}: {:?}",
            report.diagnostics
        );
    }
    for body in ["param scale", "def offset = 2 m", "predict length = 2 m"] {
        let text = format!("{imports}\ntheory child {{ include component {body} }}");
        let report = check(&text, &[("lab", lab)]);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::InvalidComposition),
            "{body}: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn replacing_a_mixin_constant_preserves_nullary_calls_but_revokes_their_grants() {
    let source = r#"
assumption regime.fixed : regime
role demo.length : m
mixin component {
  def offset() = 0 m
  predict demo.length = offset() assuming regime.fixed
}
theory varied { include component override param offset in [0, 3] m }
theory child extends varied {}
measurement raw : demo.length = 2 +- 1 m
inference compressed : demo.length = 2 +- 1 m { conditioned on fitted requires regime.fixed }
compare fits : raw ~ child at offset = 2 m accept chi2 <= 1 by gaussian_ldlt
compare conflict_test : raw ~ varied at offset = 0 m accept chi2 <= 1 by consistency_graph
compare refused : compressed ~ child at offset = 2 m by gaussian_ldlt
"#;
    let report = check(source, &[]);
    clean(&report);
    assert_eq!(report.findings["fits"].disposition.class_key(), "compared");
    assert_eq!(
        report.findings["conflict_test"].disposition.class_key(),
        "conflict"
    );
    blocked(&report, "refused", "regime.fixed");
    let invalid = source.replace("def offset()", "def offset(x)");
    let report = check(&invalid, &[]);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}

#[test]
fn selective_aliases_keep_only_grants_supported_by_the_effective_dependencies() {
    let lab = r#"
assumption regime.reviewed : regime
role demo.length : m
role demo.control : m
mixin component {
  param distance in [0, 2] m
  def readout = distance
  def calibrated = readout
  predict demo.length = calibrated assuming regime.reviewed
  predict demo.control = 1 m assuming regime.reviewed
}
theory base { include component }
"#;
    let text = r#"
import lab (base as root, demo.length as length, demo.control as control, regime.reviewed as approved)
inference sample : length = 1 +- 1 m { conditioned on calibration requires approved }
inference reference : control = 1 +- 1 m { conditioned on calibration requires approved }
theory narrow extends root { override param distance in [50, 100] cm }
theory wide extends narrow { override param distance in [0, 3] m }
theory changed extends narrow { override def readout = 5 m }
theory replaced extends root { override predict length = 1 m }
theory withdrawn extends narrow { relax approved }
compare fits : sample ~ narrow at distance = 1 m by gaussian_ldlt
compare wider : sample ~ wide at distance = 1 m by gaussian_ldlt
compare helper : sample ~ changed at distance = 1 m by gaussian_ldlt
compare replaced_arm : sample ~ replaced by gaussian_ldlt
compare unrelated : reference ~ changed by gaussian_ldlt
compare removed : reference ~ withdrawn by gaussian_ldlt
"#;
    let report = check(text, &[("lab", lab)]);
    clean(&report);
    for id in ["fits", "unrelated"] {
        assert_eq!(report.findings[id].disposition.class_key(), "compared");
    }
    for id in ["wider", "helper", "replaced_arm", "removed"] {
        blocked(&report, id, "approved");
    }
}

const REFEREE: &str = r#"
assumption regime.global : regime
assumption regime.bridge : regime
assumptions shared_grants = regime.global, regime.bridge
assumptions bridge_grant = regime.bridge

role signal.baseline : Dimensionless
role signal.gated : Dimensionless
role signal.linked : Dimensionless
role signal.control : Dimensionless

inference global_data : signal.baseline = 1 +- 1 {
  conditioned on global_fit requires regime.global
}
inference bridge_data : signal.gated = 1 +- 1 {
  conditioned on bridge_fit requires bridge_grant
}
inference linked_data : signal.linked = 1 +- 1 {
  conditioned on link_fit requires bridge_grant
}
measurement control_data : signal.control = 1 +- 1

mixin parameterization {
  param slope in [-2, 2]
  param pinned in [2.7, 2.7]
  def intercept = 1.3
  def gain = 1 + slope
  def control_response = 0.2 * slope + intercept
}
mixin trusted_bridge {
  def amplitude = 1
  param scale in [0, 2]
  predict related assuming bridge_grant {
    signal.gated = amplitude * scale
    signal.linked = gated
  }
}
mixin trusted_assume {
  assume regime.global
}
theory baseline {
  assume regime.global
  include trusted_bridge
  predict signal.baseline = 1
  predict signal.control = 1
}

scope referee {
  baseline baseline
  check global_check: global_data accept chi2 <= 4
  check bridge_check: bridge_data accept chi2 <= 4
  check link_check: linked_data accept chi2 <= 4
  check control_check: control_data accept chi2 <= 4
}
"#;

fn audit(text: &str, referee: &str) -> Report {
    let report = audit_with_modules(
        &[SourceFile::new("proposal.plumb", text)],
        &modules(&[("referee", referee)]),
        &MemoryStore::default(),
        "proposal",
        "referee",
        None,
    );
    clean(&report);
    report
}

#[test]
fn importing_trusted_bundles_and_mixins_does_not_grant_audit_authority() {
    for theory in [
        "assume shared_grants\n  predict signal.baseline = 1\n  predict signal.gated = 1",
        "predict signal.baseline = 1 assuming shared_grants\n  predict signal.gated = 1 assuming bridge_grant",
        "include trusted_assume\n  include trusted_bridge\n  predict signal.baseline = 1",
    ] {
        let candidate = format!("import referee\ntheory proposal {{\n  {theory}\n}}");
        let report = audit(&candidate, REFEREE);
        blocked(&report, "referee::global_check", "regime.global");
        blocked(&report, "referee::bridge_check", "regime.bridge");
        assert_eq!(
            report
                .audit_summary
                .unwrap()
                .complexity
                .candidate_assumptions,
            2
        );
        let allowed = REFEREE.replace("scope referee {", "scope referee {\n  allow shared_grants");
        let report = audit(&candidate, &allowed);
        for block in ["referee::global_check", "referee::bridge_check"] {
            assert_eq!(report.findings[block].disposition.class_key(), "compared");
        }
    }
}

#[test]
fn candidate_inclusion_prices_parameters_pinned_values_and_literals() {
    let imported = audit(
        "import referee\ntheory proposal extends baseline { include parameterization override predict signal.control = control_response }",
        REFEREE,
    );
    let expanded = audit(
        &format!(
            "import referee\ntheory proposal extends baseline {{ {} override predict signal.control = control_response }}",
            REFEREE
                .split("mixin parameterization {")
                .nth(1)
                .unwrap()
                .split("}\nmixin trusted_bridge")
                .next()
                .unwrap()
        ),
        REFEREE,
    );
    let actual = imported.audit_summary.unwrap().complexity;
    assert_eq!(actual, expanded.audit_summary.unwrap().complexity);
    assert_eq!(actual.free_parameters, 1);
    assert_eq!(actual.numeric_literals, 3);
}

#[test]
fn withholding_applies_down_the_chain_and_counts_against_the_baseline() {
    let report = audit(
        "import referee (baseline as root, regime.bridge as bridge, referee)\ntheory intermediate extends root { relax bridge }\ntheory proposal extends intermediate {}",
        REFEREE,
    );
    blocked(&report, "referee::bridge_check", "regime.bridge");
    blocked(&report, "referee::link_check", "regime.bridge");
    // The explicit withdrawal also revokes automatic authority for ancestor-wide grants.
    blocked(&report, "referee::global_check", "regime.global");
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.status, AuditStatus::Incomplete);
    assert_eq!(summary.complexity.dropped_assumptions, 2);

    let report = audit(
        "import referee\ntheory intermediate extends baseline { relax shared_grants }\ntheory proposal extends intermediate {\n assume regime.global\n override predict signal.gated = 1 assuming bridge_grant\n}",
        &REFEREE.replace("scope referee {", "scope referee {\n allow shared_grants"),
    );
    assert_eq!(
        report.findings["referee::bridge_check"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["referee::global_check"]
            .disposition
            .class_key(),
        "compared"
    );
    assert_eq!(
        report.findings["referee::link_check"]
            .disposition
            .class_key(),
        "compared"
    );
}

#[test]
fn withholding_a_bundle_routes_to_the_authorized_deeper_observation() {
    let referee = REFEREE.replace(
        "measurement control_data : signal.control = 1 +- 1",
        "measurement control_data : signal.control = 1 +- 1 {\n  supersedes bridge_data when not bridge_grant\n}",
    ).replace(
        "check bridge_check: bridge_data accept chi2 <= 4",
        "check bridge_check: bridge_data accept chi2 <= 4 when control_data accept chi2 <= 4",
    ).replace("  check control_check: control_data accept chi2 <= 4\n", "");
    let report = audit(
        "import referee\ntheory proposal extends baseline { relax bridge_grant }",
        &referee,
    );
    let routed = &report.findings["referee::bridge_check"];
    assert_eq!(routed.disposition.class_key(), "compared");
    assert_eq!(routed.observed[0].name, "control_data");
    assert!(!routed.assumptions.contains("regime.bridge"));
}

#[test]
fn mixin_predictions_lose_grants_on_member_and_role_replacement() {
    let clean_child =
        "import referee\ntheory proposal extends baseline { override param scale in [0.5, 1] }";
    let result = audit(clean_child, REFEREE);
    assert_eq!(
        result.findings["referee::bridge_check"]
            .disposition
            .class_key(),
        "compared"
    );

    for replacement in ["def amplitude = 2", "param scale in [-1, 2]"] {
        let changed = clean_child.replace("param scale in [0.5, 1]", replacement);
        let result = audit(&changed, REFEREE);
        blocked(&result, "referee::bridge_check", "regime.bridge");
    }
    let overridden_mixin = REFEREE.replace(
        "  include trusted_bridge\n",
        "  include trusted_bridge\n  override def amplitude = 2\n",
    );
    let no_changes = "import referee\ntheory proposal extends baseline {}";
    blocked(
        &audit(no_changes, &overridden_mixin),
        "referee::bridge_check",
        "regime.bridge",
    );

    let inherited_host_members = REFEREE.replace("  def amplitude = 1\n", "").replace(
        "theory baseline {",
        "theory background { def amplitude = 1 }\ntheory baseline extends background {",
    );
    let result = audit(no_changes, &inherited_host_members);
    assert_eq!(
        result.findings["referee::bridge_check"]
            .disposition
            .class_key(),
        "compared"
    );
    let host_replacement = inherited_host_members.replace(
        "  include trusted_bridge\n",
        "  include trusted_bridge\n  override def amplitude = 2\n",
    );
    blocked(
        &audit(no_changes, &host_replacement),
        "referee::bridge_check",
        "regime.bridge",
    );

    let role_precedence = REFEREE
        .replace(
            "assumptions bridge_grant",
            "assumption regime.link : regime\nassumptions bridge_grant",
        )
        .replace(
            "on link_fit requires bridge_grant",
            "on link_fit requires regime.link",
        )
        .replace(
            "predict related assuming bridge_grant",
            "predict related assuming bridge_grant, regime.link",
        )
        .replace(
            "  include trusted_bridge\n",
            "  include trusted_bridge\n  override predict signal.gated = 1 assuming bridge_grant\n",
        );
    let result = audit(no_changes, &role_precedence);
    assert_eq!(
        result.findings["referee::bridge_check"]
            .disposition
            .class_key(),
        "compared"
    );
    blocked(&result, "referee::link_check", "regime.link");
}

#[test]
fn captures_of_mixin_globals_fail_statically() {
    let library = r#"
def helper = 10
role signal.value : Dimensionless
assumption regime.review : regime
mixin model { predict signal.value = helper assuming regime.review }
"#;
    let captured = check(
        "import lab (model as M)\ntheory proposal { def helper = 1000\n include M }",
        &[("lab", library)],
    );
    assert!(
        captured
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DuplicateDefinition
                && d.message.contains("shadows a module definition")),
        "{:?}",
        captured.diagnostics
    );
    // An inherited body keeps the global it was resolved against, so a child member cannot capture it.
    let inherited = [
        check(
            "import lab (parent)\ntheory proposal extends parent { def helper = 7 }",
            &[(
                "lab",
                &format!("{library}\ntheory parent {{ include model }}"),
            )],
        ),
        check(
            "import lab (parent)\nmixin patch { def helper = 7 }\ntheory proposal extends parent { include patch }",
            &[(
                "lab",
                &format!("{library}\ntheory parent {{ include model }}"),
            )],
        ),
        check(
            &format!(
                "{library}\ntheory parent {{ def reading = helper predict signal.value = reading }}\ntheory proposal extends parent {{ param helper in [7, 7] }}"
            ),
            &[],
        ),
    ];
    for report in inherited {
        clean(&report);
    }
    clean(&check(
        "import lab (model as M)\ntheory proposal { include M }",
        &[("lab", library)],
    ));
}

#[test]
fn child_members_named_like_inherited_globals_keep_bridge_and_theory_authority() {
    let referee = REFEREE
        .replace("  def amplitude = 1\n", "")
        .replace(
            "theory baseline {",
            "theory baseline {\n  def amplitude = nominal",
        )
        .replace(
            "assumption regime.global",
            "import constants (nominal)\nassumption regime.global",
        );
    for replacement in ["def nominal = 2", "include patch"] {
        let report = audit_with_modules(
            &[SourceFile::new(
                "proposal.plumb",
                format!(
                    "import referee\nmixin patch {{ def nominal = 2 }}\ntheory proposal extends baseline {{ {replacement} }}"
                ),
            )],
            &modules(&[("referee", &referee), ("constants", "def nominal = 1")]),
            &MemoryStore::default(),
            "proposal",
            "referee",
            None,
        );
        clean(&report);
        // The inherited `amplitude` still reads the imported `nominal`, so the prediction is unchanged.
        for block in ["referee::global_check", "referee::bridge_check"] {
            let finding = &report.findings[block];
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            assert_eq!(finding.measures["chi2"], "0", "{finding:?}");
        }
    }
}

#[test]
fn sibling_mixin_collision_and_explicit_replacement_of_an_inherited_mixin_member() {
    let referee = format!("{REFEREE}\nmixin update {{ def amplitude = 2 }}");
    let collided = check(
        &referee.replace(
            "include trusted_bridge",
            "include trusted_bridge include update",
        ),
        &[],
    );
    assert!(
        collided
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DuplicateDefinition
                && d.message.contains("both declare member `amplitude`")),
        "{:?}",
        collided.diagnostics
    );

    let child = audit(
        "import referee (baseline, update as patch, referee)\ntheory proposal extends baseline { include patch override def amplitude = 2 }",
        &referee,
    );
    blocked(&child, "referee::bridge_check", "regime.bridge");
}

#[test]
fn derived_comparison_carries_only_effective_bridge_grants() {
    let text = r#"
assumption ontology.special : ontology
role demo.a : Dimensionless
role demo.b : Dimensionless
mixin bridge {
  param x in [0, 2]
  predict demo.a = x assuming ontology.special
}
theory parent { include bridge }
theory child extends parent { override param x in [0, 3] }
measurement anchor : demo.a = 3 +- 1
compare upstream : anchor ~ child at x = 3 by gaussian_ldlt
measurement downstream : demo.b = 1 +- 1 { derived from upstream }
measurement independent : demo.b = 1 +- 1
compare checked : downstream ~ independent by gaussian_ldlt
inference missing_role : demo.b = 1 +- 1 { conditioned on model_fit requires ontology.special }
compare incomplete : missing_role ~ child at x = 2 by gaussian_ldlt
"#;
    for variant in [
        text.to_owned(),
        text.replace(
            "extends parent { override param x in [0, 3] }",
            "extends parent { relax ontology.special }",
        )
        .replace("at x = 3", "at x = 2"),
    ] {
        let report = check(&variant, &[]);
        clean(&report);
        for name in ["upstream", "checked"] {
            let finding = &report.findings[name];
            assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
            assert!(
                !finding.assumptions.contains("ontology.special"),
                "{finding:?}"
            );
        }
        blocked(&report, "incomplete", "ontology.special");
        let premise = &report.findings["incomplete"].assumptions.assumptions["ontology.special"];
        assert_eq!(premise.introduced_by.as_deref(), Some("missing_role"));
    }
    let kept = check(
        &text.replace(" ~ child at x = 3", " ~ parent at x = 2"),
        &[],
    );
    assert!(
        kept.diagnostics.iter().any(|diagnostic| {
            diagnostic.code == Code::OntologyInMeasurement
                && diagnostic.message.contains("`downstream`")
        }),
        "{:?}",
        kept.diagnostics
    );
}

#[test]
fn mixin_and_theory_box_checks_compare_converted_units() {
    let length = r#"
assumption regime.review : regime
assumption regime.model : regime
role demo.length : m
mixin bridge {
  param x in [0, 2] m
  predict demo.length = x assuming regime.review
}
inference reading : demo.length = 0.1 +- 1 m {
  conditioned on reviewed requires regime.review
}
inference model_reading : demo.length = 0.1 +- 1 m {
  conditioned on model_fit requires regime.model
}
theory parent { include bridge assume regime.model }
scope referee {
  baseline parent
  check length: reading accept chi2 <= 4
  check model_length: model_reading accept chi2 <= 4
}
"#;
    let narrowed = audit(
        "import referee\ntheory proposal extends parent { override param x in [10, 10] cm }",
        length,
    );
    assert_eq!(
        narrowed.findings["referee::length"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        narrowed.findings["referee::model_length"]
            .disposition
            .class_key(),
        "compared"
    );
    let direct = check(
        &format!(
            "{length}\ntheory test {{ include bridge override param x in [10, 10] cm }}\ncompare checked : reading ~ test at x = 10 cm by gaussian_ldlt"
        ),
        &[],
    );
    clean(&direct);
    assert_eq!(
        direct.findings["checked"].disposition.class_key(),
        "compared"
    );
    assert!(
        direct.findings["checked"]
            .assumptions
            .contains("regime.review")
    );

    let mismatch = check(
        r#"
assumption regime.review : regime
role demo.ratio : Dimensionless
mixin bridge {
  param x : s in [0 s, 2 s]
  predict demo.ratio = x / x assuming regime.review
}
theory test { include bridge override param x in [1, 1] }
inference reading : demo.ratio = 1 +- 1 { conditioned on reviewed requires regime.review }
compare checked : reading ~ test at x = 1 by gaussian_ldlt
"#,
        &[],
    );
    clean(&mismatch);
    blocked(&mismatch, "checked", "regime.review");
}

#[test]
fn plain_extends_redeclaration_keeps_bridge_grants_only_when_it_narrows() {
    let source = r#"
assumption regime.review : regime
role demo.value : Dimensionless
theory parent {
  param x in [0, 2]
  predict demo.value = x assuming regime.review
}
theory child extends parent { override param x in BOX }
inference reading : demo.value = 1 +- 1 { conditioned on reviewed requires regime.review }
compare checked : reading ~ child at x = 1 by gaussian_ldlt
"#;
    let narrowed = check(&source.replace("BOX", "[0, 1]"), &[]);
    clean(&narrowed);
    assert_eq!(
        narrowed.findings["checked"].disposition.class_key(),
        "compared"
    );
    let widened = check(&source.replace("BOX", "[0, 3]"), &[]);
    clean(&widened);
    blocked(&widened, "checked", "regime.review");
}

#[test]
fn inherited_evidence_tracks_guards_and_table_cells_used_only_by_constraints() {
    for (helper, domain) in [
        ("", "checked(z) >= 0"),
        (
            "table samples(v)\n  | first => parent.cap",
            r#"z <= sum(row in samples, row["v"])"#,
        ),
    ] {
        let source = format!(
            r#"
assumption reg.valid : regime
role demo.output
{helper}
theory parent {{
  param z in [0, 1]
  param cap in [1, 2]
  def checked(v) when v <= cap = v
  where {domain}
  predict demo.output = z assuming reg.valid
}}
theory narrow extends parent {{ override param cap in [1, 1] }}
theory wide extends parent {{ override param cap in [1, 3] }}
inference observed : demo.output = 0 +- 1 {{ conditioned on fiducial requires reg.valid }}
compare control : observed ~ narrow at cap = 1, z = 0 accept chi2 <= 1 by consistency_graph
compare mismatch : observed ~ narrow at cap = 1, z = 1 accept chi2 <= 0.1 by consistency_graph
compare changed : observed ~ wide at cap = 1, z = 0 accept chi2 <= 1 by consistency_graph
"#
        );
        let report = check(&source, &[]);
        clean(&report);
        assert_eq!(
            report.findings["control"].disposition.class_key(),
            "compared"
        );
        assert_eq!(
            report.findings["mismatch"].disposition.class_key(),
            "conflict"
        );
        blocked(&report, "changed", "reg.valid");
    }
}

#[test]
fn aliased_parent_matches_frozen_baseline() {
    let referee = r#"
role demo.value : Dimensionless
measurement reading : demo.value = 1 +- 1
theory baseline {
  param x in [0, 2]
  predict demo.value = x
}
scope referee {
  baseline baseline
  check signal: reading accept chi2 <= 4
}
"#;
    let aliased = audit(
        "import referee (baseline as root, referee)\ntheory proposal extends root {}",
        referee,
    );
    let qualified = audit(
        "import referee\ntheory proposal extends referee.baseline {}",
        referee,
    );
    for report in [aliased, qualified] {
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.free_parameters, 0);
        assert_eq!(summary.status, AuditStatus::Consistent);
    }
}

#[test]
fn unused_mixins_check_host_independent_units_and_grants() {
    for (snippet, code) in [
        (
            "mixin bad { def amount = 1 m + 1 s }",
            Code::DimensionMismatch,
        ),
        (
            "mixin bad { predict demo.value = 1 m + 1 s + host_value }",
            Code::DimensionMismatch,
        ),
        (
            "mixin bad { predict demo.value = 1 m assuming missing }",
            Code::UnresolvedName,
        ),
        ("mixin bad { assume missing }", Code::UnresolvedName),
    ] {
        let report = check(&format!("role demo.value : m\n{snippet}"), &[]);
        assert!(
            report.diagnostics.iter().any(|d| d.code == code),
            "{snippet}: {:?}",
            report.diagnostics
        );
    }
    clean(&check(
        "role demo.value : m\nmixin reusable { predict demo.value = host_value }",
        &[],
    ));
}

#[test]
fn named_mixin_prediction_group_is_a_comparison_target() {
    let report = check(
        r#"
import lab (T as model, reading)
compare alias : reading ~ model.grp by gaussian_ldlt
compare qualified : reading ~ lab.T.grp by gaussian_ldlt
"#,
        &[(
            "lab",
            r#"
role demo.value : Dimensionless
mixin bridge { predict grp { demo.value = 1 } }
theory T { include bridge }
measurement reading : demo.value = 1 +- 1
"#,
        )],
    );
    clean(&report);
    for name in ["alias", "qualified"] {
        assert_eq!(report.findings[name].disposition.class_key(), "compared");
        assert_eq!(report.findings[name].measures["chi2"], "0");
    }
}

#[test]
fn independent_include_order_leaves_the_ir_hash_unchanged() {
    let text = r#"
mixin a { param x in [0, 1] }
mixin b { param y in [0, 1] }
mixin both { include b include a }
theory child { include a include b }
theory combined { include both }
"#;
    let first = check(text, &[]);
    let second = check(
        &text
            .replace(
                "both { include b include a }",
                "both { include a include b }",
            )
            .replace(
                "child { include a include b }",
                "child { include b include a }",
            ),
        &[],
    );
    clean(&first);
    clean(&second);
    assert_eq!(first.ir_sha256, second.ir_sha256);
}

#[test]
fn mixin_capture_checks_imported_defs_and_conventions() {
    let model = "import helpers (nominal as scale)\nrole demo.value : Dimensionless\nmixin response { predict demo.value = scale }";
    for helper in [
        "def nominal = 10",
        "convention nominal : Dimensionless = 10",
    ] {
        let report = check(
            "import lab (response)\ntheory D { include response\n def scale = 1 }",
            &[("lab", model), ("helpers", helper)],
        );
        let diagnostic = report
            .diagnostics
            .iter()
            .find(|d| d.code == Code::DuplicateDefinition)
            .expect("the host member must not capture the mixin's imported value");
        assert!(diagnostic.message.contains("theory `D`"), "{diagnostic:?}");
        assert!(
            diagnostic.message.contains("member `scale`"),
            "{diagnostic:?}"
        );
        assert!(
            diagnostic
                .secondary
                .iter()
                .any(|label| label.text.contains("included here")),
            "{diagnostic:?}"
        );

        let inherited = check(
            "import lab (base)\ntheory D extends base { def nominal = 1 }",
            &[
                (
                    "lab",
                    &format!(
                        "{}\ntheory base {{ include response }}",
                        model
                            .replace("nominal as scale", "nominal")
                            .replace("= scale", "= nominal")
                    ),
                ),
                ("helpers", helper),
            ],
        );
        clean(&inherited);
    }
}

#[test]
fn mixin_own_member_shadows_a_global_in_its_module() {
    let source = r#"
import lab (response, sample)
theory model { include response }
compare measured : sample ~ model at scale = 1 by gaussian_ldlt
"#;
    let lab = r#"
def scale = 10
role demo.value : Dimensionless
mixin response { param scale in [0, 2] predict demo.value = scale }
measurement sample : demo.value = 1 +- 1
"#;
    for variant in [
        source.to_owned(),
        source.replace(
            "include response }",
            "include response override param scale in [0, 1] }",
        ),
    ] {
        let report = check(&variant, &[("lab", lab)]);
        clean(&report);
        assert_eq!(report.findings["measured"].measures["chi2"], "0");
    }
}

#[test]
fn module_qualified_values_and_calls_bypass_host_members() {
    let source = r#"
import library
role demo.value : Dimensionless
mixin response {
  param scale in [0, 1]
  def reading(x : Dimensionless) = library.nominal + library.twice(x) + library.offset
  predict demo.value = reading(scale)
}
theory model {
  include response
  def library = 100
  def nominal = 100
  def twice(x) = 100
  def offset = 100
}
measurement sample : demo.value = 6 +- 1
compare fixed : sample ~ model at scale = 0.5 by gaussian_ldlt
compare boxed : sample ~ model accept chi2 <= 1 by consistency_graph
claim exact : model.reading(1) == 7 by exact_rational
"#;
    let library = r#"
def nominal = 4
def twice(x) = 2 * x
convention offset : Dimensionless = 1
"#;
    let report = check(source, &[("library", library)]);
    clean(&report);
    assert_eq!(report.findings["fixed"].measures["chi2"], "0");
    assert_eq!(report.findings["boxed"].disposition.class_key(), "compared");
    assert_eq!(
        report.findings["exact"].disposition.class_key(),
        "conditional_result"
    );

    let entry = SourceFile::new("entry.plumb", source);
    let files = modules(&[("library", library)]);
    let (resolved, diagnostics) = resolve_program(
        &[parse(&entry).module],
        &BTreeMap::from([("library".into(), parse(&files["library"]).module)]),
        &BTreeSet::new(),
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (program, diagnostics) = elaborate(
        resolved,
        &[entry, files["library"].clone()],
        &MemoryStore::default(),
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let goal = lean::lower(&program, &program.resolved.claims["exact"]).unwrap();
    assert!(!goal.proposition.contains("100"), "{}", goal.proposition);
}

#[test]
fn sibling_mixin_replacement_strips_a_bridge_grant() {
    let text = r#"
assumption regime.review : regime
role demo.value : Dimensionless
theory parent { def amplitude = 1 }
mixin trusted_bridge { predict demo.value = amplitude assuming regime.review }
mixin update { def amplitude = 2 }
theory model extends parent { include trusted_bridge }
inference sample : demo.value = 1 +- 1 { conditioned on fit_context requires regime.review }
compare checked : sample ~ model by gaussian_ldlt
"#;
    let unchanged = check(text, &[]);
    clean(&unchanged);
    assert_eq!(
        unchanged.findings["checked"].disposition.class_key(),
        "compared"
    );
    for replacement in [
        "override def amplitude = 2",
        "include update override def amplitude = 2",
    ] {
        let report = check(
            &text.replace(
                "include trusted_bridge }",
                &format!("include trusted_bridge\n {replacement} }}"),
            ),
            &[],
        );
        clean(&report);
        blocked(&report, "checked", "regime.review");
    }
}

#[test]
fn derived_measurement_checks_effective_bridge_ontology_for_both_targets() {
    let text = r#"
assumption ontology.special : ontology
role demo.value : Dimensionless
mixin bridge {
  param scale in [0, 2]
  predict grp assuming ontology.special { demo.value = scale }
}
theory model { include bridge override param scale in [0, 3] }
measurement sample : demo.value = 1 +- 1
compare upstream : sample ~ model.grp at scale = 1 by gaussian_ldlt
measurement downstream : demo.value = 1 +- 1 { derived from upstream }
"#;
    for model in ["model.grp", "model"] {
        let text = text.replace("~ model.grp", &format!("~ {model}"));
        let report = check(&text, &[]);
        clean(&report);
        let upstream = &report.findings["upstream"];
        assert_eq!(upstream.disposition.class_key(), "compared");
        assert!(!upstream.assumptions.contains("ontology.special"));

        let kept = check(&text.replace(" override param scale in [0, 3]", ""), &[]);
        assert!(
            kept.diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{model}: {:?}",
            kept.diagnostics
        );

        let withheld = text
            .replace("grp assuming ontology.special", "grp")
            .replace(
                "theory model { include bridge override param scale in [0, 3] }",
                "theory parent { assume ontology.special }\ntheory model extends parent { relax ontology.special include bridge }",
            );
        let report = check(&withheld, &[]);
        clean(&report);
        let upstream = &report.findings["upstream"];
        assert_eq!(upstream.disposition.class_key(), "compared");
        assert!(!upstream.assumptions.contains("ontology.special"));
    }

    let inherited = text.replace(
        "theory model { include bridge override param scale in [0, 3] }",
        "theory parent { include bridge }\ntheory model extends parent { relax ontology.special }",
    );
    let report = check(&inherited.replace("~ model.grp", "~ model"), &[]);
    clean(&report);
    let upstream = &report.findings["upstream"];
    assert_eq!(upstream.disposition.class_key(), "compared");
    assert!(!upstream.assumptions.contains("ontology.special"));
}

#[test]
fn derived_measurement_checks_ontology_granted_by_a_conversion() {
    let upstream = r#"
assumption ontology.special : ontology
role demo.raw : Dimensionless
role demo.converted : Dimensionless
mixin source { predict demo.raw = 1 }
theory model { include source }
rule conversion : (demo.raw) -> demo.converted grants ontology.special = raw
measurement sample : demo.converted = 1 +- 1
compare upstream : sample ~ model by gaussian_ldlt
"#;
    let report = check(upstream, &[]);
    clean(&report);
    assert_eq!(
        report.findings["upstream"].disposition.class_key(),
        "compared"
    );
    assert!(
        report.findings["upstream"]
            .assumptions
            .contains("ontology.special")
    );

    let downstream = "measurement downstream : demo.raw = 1 +- 1 { derived from upstream }";
    let report = check(&format!("{upstream}{downstream}"), &[]);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn derived_measurement_checks_bridge_ontology_when_the_comparison_plan_is_missing() {
    let report = check(
        r#"
assumption ontology.special : ontology
role demo.raw : Dimensionless
role demo.missing : Dimensionless
mixin source { predict demo.raw = 1 assuming ontology.special }
theory model { include source }
measurement sample : demo.missing = 1 +- 1
compare upstream : sample ~ model by gaussian_ldlt
measurement downstream : demo.raw = 1 +- 1 { derived from upstream }
"#,
        &[],
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::OntologyInMeasurement),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn sibling_of_baseline_pays_for_reopening_a_pinned_parameter() {
    let referee = r#"
role demo.value : Dimensionless
measurement sample : demo.value = 0 +- 1
theory family { param scale in [-1, 1] predict demo.value = scale }
theory baseline extends family { override param scale in [0, 0] }
scope referee {
  baseline baseline
  check checked: sample accept chi2 <= 4
}
"#;
    let report = audit(
        "import referee\ntheory proposal extends family { override param scale in [-1, 1] }",
        referee,
    );
    assert_eq!(report.audit_summary.unwrap().complexity.free_parameters, 1);

    let unpinned = referee.replace("override param scale in [0, 0]", "");
    let report = audit(
        "import referee\ntheory proposal extends family { override param scale in [-1, 1] }",
        &unpinned,
    );
    assert_eq!(report.audit_summary.unwrap().complexity.free_parameters, 0);
}

#[test]
fn unusable_rule_cannot_prevent_routing_after_withholding() {
    let referee = r#"
assumption sci.p : regime
assumption sci.other : regime
role demo.summary : Dimensionless
role demo.raw : Dimensionless
role demo.absent : Dimensionless
role demo.unrelated : Dimensionless
inference compressed : demo.summary = 1 +- 1 { conditioned on method_context requires sci.p }
measurement raw : demo.raw = 1 +- 1 { supersedes compressed when not sci.p }
theory baseline { predict demo.raw = 1 assuming sci.p }
rule conversion : (demo.absent) -> demo.unrelated grants sci.p = absent
scope referee {
  baseline baseline
  check checked: compressed accept chi2 <= 4 when raw accept chi2 <= 4
}
"#;
    let candidate = "import referee\ntheory proposal extends baseline { relax sci.p }";
    let report = audit(candidate, referee);
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(finding.observed[0].name, "raw");
    assert!(!finding.assumptions.contains("sci.p"));

    let guarded = referee.replace("(demo.absent)", "(demo.raw)").replace(
        "grants sci.p = absent",
        "requires sci.other grants sci.p = raw",
    );
    let report = audit(candidate, &guarded);
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(finding.observed[0].name, "raw");
    assert!(!finding.assumptions.contains("sci.p"));

    let usable = audit(
        &candidate.replace("relax sci.p", "relax sci.p assume sci.other"),
        &guarded.replace("scope referee {", "scope referee { allow sci.other"),
    );
    let finding = &usable.findings["referee::checked"];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                ..
            }
        ),
        "{finding:?}"
    );
    assert_eq!(finding.observed[0].name, "compressed");
}

const ROUTED_SCOPE: &str = r#"
assumption sci.p : regime
assumption sci.q : regime
role demo.summary : Dimensionless
role demo.raw : Dimensionless
role demo.intermediate : Dimensionless
role demo.converted : Dimensionless
inference compressed : demo.summary = 1 +- 1 { conditioned on compression requires sci.p }
measurement raw_data : demo.raw = 10 +- 1 { supersedes compressed when not sci.p }
theory baseline { predict demo.raw = 1 }
scope referee {
  baseline baseline
  check checked: compressed accept chi2 <= 4 when raw_data accept chi2 <= 4
}
"#;

#[test]
fn unavailable_upstream_requirement_and_shadowed_rule_cannot_hide_routed_conflicts() {
    let transitive = format!(
        "{ROUTED_SCOPE}{}",
        r#"
rule first : (demo.raw) -> demo.intermediate requires sci.q = raw
rule second : (demo.intermediate) -> demo.converted grants sci.p = intermediate
"#
    );
    let shadowed = format!(
        "{}{}",
        ROUTED_SCOPE.replace(
            "predict demo.raw = 1",
            "predict demo.raw = 1 predict demo.converted = 1"
        ),
        r#"
rule conversion : (demo.raw) -> demo.converted grants sci.p = raw
"#
    );
    for referee in [transitive, shadowed] {
        let report = audit(
            "import referee\ntheory proposal extends baseline {}",
            &referee,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert!(!finding.assumptions.contains("sci.p"));
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Contradicted
        );
    }
}

#[test]
fn incomplete_plans_use_comparison_premises_and_preserve_usable_ambiguity() {
    let text = r#"
assumption sci.p : regime
assumption sci.q : regime
role demo.raw : Dimensionless
role demo.intermediate : Dimensionless
role demo.converted : Dimensionless
role demo.missing : Dimensionless
theory model { predict demo.raw = 1 }
rule first : (demo.raw) -> demo.intermediate requires sci.q = raw
rule another : (demo.raw) -> demo.intermediate requires sci.q = 2 * raw
rule second : (demo.intermediate) -> demo.converted grants sci.p = intermediate
inference sample : demo.missing = 1 +- 1 { conditioned on compression requires sci.p }
compare checked : sample ~ model by gaussian_ldlt
"#;
    let with_premise = text.replace("by gaussian_ldlt", "assuming sci.q by gaussian_ldlt");
    for (text, expected) in [
        (text.to_owned(), RefusalReason::IncompatibleConditioning),
        (with_premise.clone(), RefusalReason::MissingBridge),
        (
            with_premise.replace("sample : demo.missing", "sample : demo.converted"),
            RefusalReason::AmbiguousBridge,
        ),
    ] {
        let report = check(&text, &[]);
        clean(&report);
        let finding = &report.findings["checked"];
        assert!(
            matches!(&finding.disposition, Disposition::Blocked { reason, .. } if *reason == expected),
            "{finding:?}"
        );
    }
}

#[test]
fn routed_baseline_and_empty_extension_have_zero_price() {
    let referee = format!(
        "{}\nrule compression : (demo.raw) -> demo.summary grants sci.q = raw\n",
        ROUTED_SCOPE
            .replace("raw_data : demo.raw = 10", "raw_data : demo.raw = 1")
            .replace("baseline baseline", "baseline baseline\n  limit price <= 0")
    );
    for (candidate, theory) in [
        ("import referee", "baseline"),
        (
            "import referee\ntheory proposal extends baseline {}",
            "proposal",
        ),
    ] {
        let report = audit_with_modules(
            &[SourceFile::new("proposal.plumb", candidate)],
            &modules(&[("referee", &referee)]),
            &MemoryStore::default(),
            theory,
            "referee",
            None,
        );
        clean(&report);
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "compared");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 0);
        assert_eq!(summary.complexity.price, 0);
        assert_eq!(summary.status, AuditStatus::Consistent);
    }
}

#[test]
fn relax_rejects_a_premise_the_parent_already_lost() {
    let text = r#"
assumption sci.old : regime
role demo.value : Dimensionless
mixin reviewed {
  param x in [0, 2]
  predict demo.value = x assuming sci.old
}
theory root { include reviewed }
theory parent extends root { override param x in [0, 3] }
theory model extends parent { relax sci.old }
"#;
    let refused = check(text, &[]);
    assert!(
        refused.diagnostics.iter().any(|d| {
            d.code == Code::InvalidComposition
                && d.message
                    .contains("theory `parent` and its predictions do not grant it")
        }),
        "{:?}",
        refused.diagnostics
    );
    clean(&check(&text.replace("[0, 3]", "[0, 1]"), &[]));
}

#[test]
fn allowed_regrant_counts_for_pricing_even_when_the_role_is_unused() {
    let referee = r#"
assumption sci.old : regime
role demo.unused : Dimensionless
role demo.observed : Dimensionless
mixin restore { def restored = 1 }
theory baseline {
  predict demo.unused = 1 assuming sci.old
  predict demo.observed = 1
}
measurement sample : demo.observed = 1 +- 1
scope referee {
  baseline baseline
  allow sci.old
  check checked: sample accept chi2 <= 4
}
"#;
    let candidate = "import referee\ntheory relaxed extends baseline { relax sci.old }\ntheory proposal extends relaxed { include restore override predict demo.unused = restored assuming sci.old }";
    let allowed = audit(candidate, referee);
    assert!(
        !allowed.findings["referee::checked"]
            .assumptions
            .contains("sci.old")
    );
    let complexity = allowed.audit_summary.unwrap().complexity;
    assert_eq!(complexity.dropped_assumptions, 0);
    assert_eq!(complexity.candidate_assumptions, 1);

    let disallowed = audit(candidate, &referee.replace("  allow sci.old\n", ""));
    assert_eq!(
        disallowed
            .audit_summary
            .unwrap()
            .complexity
            .dropped_assumptions,
        1
    );
}

#[test]
fn unchanged_proposal_keeps_a_restored_grant_on_an_unused_role() {
    let referee = r#"
assumption sci.p : regime
role demo.unused : Dimensionless
role demo.observed : Dimensionless
theory root {
  predict demo.unused = 1 assuming sci.p
  predict demo.observed = 1
}
theory relaxed extends root { relax sci.p }
theory baseline extends relaxed { override predict demo.unused = 1 assuming sci.p }
measurement sample : demo.observed = 1 +- 1
scope referee {
  baseline baseline
  limit price <= 0
  check checked: sample accept chi2 <= 4
}
"#;
    let report = audit(
        "import referee\ntheory proposal extends baseline {}",
        referee,
    );
    assert_eq!(
        report.findings["referee::checked"].disposition.class_key(),
        "compared"
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 0);
    assert_eq!(summary.complexity.price, 0);
    assert_eq!(summary.status, AuditStatus::Consistent);
}

#[test]
fn ir_hash_tracks_an_own_grant_that_restores_authority_after_a_mixin_override() {
    let referee = r#"
assumption sci.p : regime
role demo.value : Dimensionless
mixin reviewed { def amplitude = 1 }
mixin update { def amplitude = 1 }
theory baseline {
  include reviewed
  assume sci.p
  predict demo.value = amplitude
}
inference sample : demo.value = 1 +- 1 { conditioned on method_context requires sci.p }
scope referee {
  baseline baseline
  allow sci.p
  check checked: sample accept chi2 <= 4
}
"#;
    let candidate = "import referee\ntheory proposal extends baseline { include update override def amplitude = 1 }";
    let inherited = audit(candidate, referee);
    assert!(matches!(
        &inherited.findings["referee::checked"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(req), ..
        } if req == "sci.p"
    ));

    let own = audit(
        &candidate.replace("include update", "include update assume sci.p"),
        referee,
    );
    assert_eq!(
        own.findings["referee::checked"].disposition.class_key(),
        "compared"
    );
    assert_ne!(inherited.ir_sha256, own.ir_sha256);
}

#[test]
fn ir_hash_tracks_override_provenance_even_for_identical_definitions() {
    let text = r#"
assumption sci.review : regime
role demo.value : Dimensionless
mixin reviewed {
  def amplitude = 1
  predict demo.value = amplitude assuming sci.review
}
theory model { include reviewed }
inference sample : demo.value = 1 +- 1 { conditioned on method_context requires sci.review }
compare checked : sample ~ model by gaussian_ldlt
"#;
    let inherited = check(text, &[]);
    clean(&inherited);
    assert_eq!(
        inherited.findings["checked"].disposition.class_key(),
        "compared"
    );

    let overridden = check(
        &text.replace(
            "include reviewed }",
            "include reviewed override def amplitude = 1 }",
        ),
        &[],
    );
    clean(&overridden);
    blocked(&overridden, "checked", "sci.review");
    assert_ne!(inherited.ir_sha256, overridden.ir_sha256);
}

#[test]
fn ambiguous_direct_predictions_do_not_route_to_a_conflicting_observation() {
    let referee = ROUTED_SCOPE.replace(
        "predict demo.raw = 1",
        "predict demo.raw = 1
         predict reading_a assuming sci.p { demo.summary = 1 }
         predict reading_b assuming sci.p { demo.summary = 2 }",
    );
    let report = audit(
        "import referee\ntheory proposal extends baseline {}",
        &referee,
    );
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.observed[0].name, "compressed");
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::AmbiguousBridge,
                ..
            }
        ),
        "{finding:?}"
    );
    assert_eq!(
        report.audit_summary.unwrap().status,
        AuditStatus::Incomplete
    );
}

#[test]
fn unusable_chain_targeting_the_observed_role_routes_to_a_conflict() {
    let referee = format!(
        "{ROUTED_SCOPE}{}",
        r#"
rule first : (demo.raw) -> demo.intermediate requires sci.q = raw
rule second : (demo.intermediate) -> demo.summary grants sci.p = intermediate
"#
    );
    let report = audit(
        "import referee\ntheory proposal extends baseline {}",
        &referee,
    );
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
    assert_eq!(finding.disposition.class_key(), "conflict");
    assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "81");
    assert_eq!(
        report.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
}

#[test]
fn alternative_rule_grants_must_supply_observation_conditioning_jointly() {
    let referee = format!(
        "{}{}",
        ROUTED_SCOPE.replace("requires sci.p", "requires sci.p, sci.q"),
        r#"
rule p : (demo.raw) -> demo.summary grants sci.p = raw
rule q : (demo.raw) -> demo.summary grants sci.q = raw
"#
    );
    let candidate = "import referee\ntheory proposal extends baseline {}";
    for (target, ambiguity) in [
        ("demo.summary", RefusalReason::AmbiguousBridge),
        ("demo.converted", RefusalReason::MissingBridge),
    ] {
        let alternatives = referee.replace("-> demo.summary", &format!("-> {target}"));
        let report = audit(candidate, &alternatives);
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "81");

        // One usable plan can now supply both premises, but still cannot decide the comparison.
        let joint = alternatives.replace("grants sci.q = raw", "grants sci.p, sci.q = raw");
        let report = audit(candidate, &joint);
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "compressed");
        assert!(
            matches!(&finding.disposition, Disposition::Blocked { reason, .. } if *reason == ambiguity),
            "{finding:?}"
        );
    }
}

#[test]
fn derived_measurement_checks_ontology_read_by_selected_plan_expressions() {
    let prefix = r#"
assumption ontology.special : ontology
role demo.raw : Dimensionless
role demo.converted : Dimensionless
theory physics { assume ontology.special def gain = 1 }
"#;
    for model in [
        r#"
theory model { predict demo.raw = 1 }
rule conversion : (demo.raw) -> demo.converted = raw * physics.gain
"#,
        r#"
mixin source { predict readings { demo.converted = physics.gain } }
theory model { include source }
"#,
    ] {
        let upstream = format!(
            "{prefix}{model}{}",
            r#"
measurement sample : demo.converted = 1 +- 1
compare upstream : sample ~ model by gaussian_ldlt
"#
        );
        let report = check(&upstream, &[]);
        clean(&report);
        assert_eq!(
            report.findings["upstream"].disposition.class_key(),
            "compared"
        );
        assert!(
            report.findings["upstream"]
                .assumptions
                .contains("ontology.special")
        );
        let report = check(
            &format!(
                "{upstream}measurement downstream : demo.raw = 1 +- 1 {{ derived from upstream }}"
            ),
            &[],
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn candidate_parameter_that_repairs_a_routed_baseline_conflict_is_accommodation() {
    let candidate = "import referee\ntheory proposal extends baseline { param x in [1, 11] override predict demo.raw = x }";
    let direct = ROUTED_SCOPE.replace(
        "check checked: compressed accept chi2 <= 4 when raw_data accept chi2 <= 4",
        "check checked: raw_data accept chi2 <= 4",
    );
    for referee in [ROUTED_SCOPE, direct.as_str()] {
        let report = audit(candidate, referee);
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "compared");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Accommodation);
        let evidence = summary.accommodation.unwrap();
        assert_eq!(evidence.parameters, ["x"]);
        assert_eq!(evidence.conflict_core, ["raw_data"]);
    }
}

#[test]
fn pricing_ignores_grants_from_a_baseline_rule_with_an_unsatisfied_requirement() {
    let referee = format!(
        "{}{}",
        ROUTED_SCOPE
            .replace(" conditioned on compression requires sci.p ", "")
            .replace(" { supersedes compressed when not sci.p }", "")
            .replace(" when raw_data accept chi2 <= 4", "")
            .replace(
                "baseline baseline\n",
                "baseline baseline\n  limit price <= 0\n"
            ),
        "\nrule conversion : (demo.raw) -> demo.summary requires sci.q grants sci.p = raw\n"
    );
    let candidate = "import referee\ntheory proposal extends baseline { predict demo.summary = 1 }";
    let report = audit(candidate, &referee);
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.disposition.class_key(), "compared");
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 0);
    assert_eq!(summary.complexity.price, 0);
    assert_eq!(summary.status, AuditStatus::Consistent);

    let report = audit(candidate, &referee.replace(" requires sci.q", ""));
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 1);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.status, AuditStatus::Consistent);
}

#[test]
fn baseline_conflict_replay_respects_after_dependencies() {
    let referee = ROUTED_SCOPE
        .replace(
            "theory baseline {",
            r#"
role demo.anchor : Dimensionless
measurement anchor : demo.anchor = 10 +- 1
theory baseline { predict demo.anchor = 1 "#,
        )
        .replace(
            "when raw_data accept chi2 <= 4",
            r#"
        when raw_data accept chi2 <= 4 after prerequisite
  check prerequisite: anchor accept chi2 <= 4"#,
        );
    let candidate = r#"
import referee
theory proposal extends baseline {
  param x in [1, 11]
  override predict demo.raw = x
  override predict demo.anchor = 10
}
"#;
    let report = audit(candidate, &referee);
    assert_eq!(
        report.findings["referee::checked"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        report.audit_summary.unwrap().status,
        AuditStatus::Unresolved
    );
}

#[test]
fn incomplete_plans_can_combine_compatible_trusted_and_allowed_prediction_grants() {
    let referee = ROUTED_SCOPE
        .replace("requires sci.p", "requires sci.p, sci.q")
        .replace(
            "predict demo.raw = 1",
            "assume sci.p predict demo.raw = 1 predict demo.converted = 1 assuming sci.p",
        )
        .replace("baseline baseline", "baseline baseline\n  allow sci.q");
    let candidate = r#"
import referee
theory proposal extends baseline { predict demo.intermediate = 1 assuming sci.q }
"#;
    let report = audit(candidate, &referee);
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.observed[0].name, "compressed", "{finding:?}");
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                ..
            }
        ),
        "{finding:?}"
    );
}

#[test]
fn incomplete_plan_preserves_theory_ontology_when_routing() {
    let referee = format!(
        "assumption ont.o : ontology\n{}",
        ROUTED_SCOPE
            .replace("requires sci.p", "requires sci.p, sci.q")
            .replace("conditioned on compression", "derived from upstream conditioned on compression")
            .replace(
                "theory baseline { predict demo.raw = 1 }",
                "inference upstream : demo.intermediate = 1 +- 1 { assuming ont.o }\n\
                 theory baseline { assume ont.o predict demo.raw = 1 predict demo.converted = 1 assuming sci.q }"
            )
    );
    let report = audit(
        "import referee\ntheory proposal extends baseline {}",
        &referee,
    );
    let finding = &report.findings["referee::checked"];
    assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
    assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "81");
    assert_eq!(
        report.audit_summary.unwrap().status,
        AuditStatus::Contradicted
    );
}

#[test]
fn incomplete_plan_preserves_prediction_ontology_when_routing() {
    let referee = format!(
        "assumption ont.o : ontology\n{}",
        ROUTED_SCOPE
            .replace("requires sci.p", "requires sci.p, sci.q")
            .replace("conditioned on compression", "derived from upstream conditioned on compression")
            .replace(
                "theory baseline { predict demo.raw = 1 }",
                "inference upstream : demo.intermediate = 1 +- 1 { assuming ont.o }\n\
                 theory baseline { predict demo.raw = 1 predict demo.converted = 1 assuming sci.q, ont.o }"
            )
    );
    let restated = referee.replace("requires sci.p, sci.q", "requires sci.p, sci.q, ont.o");
    for library in [&referee, &restated] {
        let report = audit(
            "import referee\ntheory proposal extends baseline {}",
            library,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "81");
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Contradicted
        );
    }
}

#[test]
fn incomplete_plan_preserves_independent_upstream_ontology_when_routing() {
    let referee = format!(
        "assumption ont.o : ontology\n{}",
        ROUTED_SCOPE
            .replace("requires sci.p", "requires sci.p, sci.q")
            .replace("conditioned on compression", "derived from upstream conditioned on compression")
            .replace(
                "theory baseline { predict demo.raw = 1 }",
                "inference upstream : demo.intermediate = 1 +- 1 { assuming ont.o }\n\
                 theory baseline { predict demo.raw = 1 assuming ont.o predict demo.converted = 1 assuming sci.q }"
            )
    );
    for withdrawal in ["", " relax sci.q"] {
        let report = audit(
            &format!("import referee\ntheory proposal extends baseline {{{withdrawal} }}"),
            &referee,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.disposition.class_key(), "conflict");
        assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "81");
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Contradicted
        );
    }
}

#[test]
fn dropping_a_carried_ontology_grant_costs_one_at_every_routing_tier() {
    let referee = r#"
assumption ont.o : ontology
assumption sci.p : regime
assumption sci.q : regime
role demo.summary : Dimensionless
role demo.raw : Dimensionless
role demo.intermediate : Dimensionless
role demo.converted : Dimensionless
inference upstream : demo.intermediate = 1 +- 1 { assuming ont.o }
inference compressed : demo.summary = 1 +- 1 {
  derived from upstream
  conditioned on compression requires sci.p
}
inference raw_data : demo.raw = 1 +- 1 {
  conditioned on raw_reduction requires sci.q
  supersedes compressed when not sci.p
}
measurement fallback : demo.raw = 1 +- 1 { supersedes raw_data when not sci.q }
theory baseline {
  def k = 1
  predict demo.raw = 1
  predict demo.converted = k assuming ont.o
}
scope referee {
  baseline baseline
  limit price <= 0
  check checked: compressed accept chi2 <= 4 when raw_data accept chi2 <= 4 when fallback accept chi2 <= 4
}
"#;
    let routed = referee
        .replace("  derived from upstream\n", "")
        .replace("compression requires sci.p", "compression requires ont.o")
        .replace("compressed when not sci.p", "compressed when not ont.o");
    for extension in [
        "{ relax ont.o }",
        "{ override predict demo.converted = 1 }",
        "{ override def k = 2 }",
    ] {
        let candidate = format!("import referee\ntheory proposal extends baseline {extension}");
        let carried = audit(&candidate, referee);
        assert_eq!(
            carried
                .audit_summary
                .unwrap()
                .complexity
                .dropped_assumptions,
            1,
            "{extension}"
        );

        let report = audit(&candidate, &routed);
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "fallback", "{finding:?}");
        assert_eq!(
            finding.measures["chi2_min"].as_interval().unwrap().lo,
            "0",
            "{extension}"
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1, "{extension}");
        assert_eq!(
            summary.study_admission.status,
            AdmissionStatus::Rejected,
            "{extension}"
        );
        assert_eq!(summary.status, AuditStatus::Consistent, "{extension}");
    }
}

#[test]
fn shadowing_a_rule_that_grants_a_routing_premise_costs_one() {
    let scope = ROUTED_SCOPE
        .replace("raw_data : demo.raw = 10", "raw_data : demo.raw = 1")
        .replace("baseline baseline", "baseline baseline\n  limit price <= 0");
    let rule = format!("{scope}\nrule convert : (demo.raw) -> demo.converted grants sci.p = raw");
    let prediction = scope.replace(
        "predict demo.raw = 1",
        "predict demo.raw = 1 predict demo.converted = 1 assuming sci.p",
    );
    for (referee, prefix) in [(&rule, ""), (&prediction, "override ")] {
        let report = audit(
            &format!(
                "import referee\ntheory proposal extends baseline {{ {prefix}predict demo.converted = 1 }}"
            ),
            referee,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{finding:?}");
        assert_eq!(finding.measures["chi2_min"].as_interval().unwrap().lo, "0");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1);
        assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
        assert_eq!(summary.status, AuditStatus::Consistent);
    }
}

#[test]
fn a_sibling_block_does_not_exclude_carried_ontology_from_pricing() {
    let referee = ROUTED_SCOPE
        .replace("assumption sci.p", "assumption ont.o : ontology\nassumption sci.p")
        .replace("measurement raw_data : demo.raw = 10", "inference upstream : demo.intermediate = 1 +- 1 { assuming ont.o }\ninference raw_data : demo.raw = 1")
        .replace("supersedes compressed", "derived from upstream supersedes compressed")
        .replace("predict demo.raw = 1", "predict demo.raw = 1 predict demo.summary = 1 assuming sci.p predict demo.intermediate = 1 predict demo.converted = 1 assuming ont.o")
        .replace("baseline baseline", "baseline baseline\n  limit price <= 0\n  check second: upstream accept chi2 <= 4");
    let report = audit(
        "import referee\ntheory proposal extends baseline { override predict demo.converted = 1 }",
        &referee,
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 1);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.status, AuditStatus::Consistent);
}

#[test]
fn shadowing_a_rule_costs_only_grants_inside_its_numeric_domain() {
    for (raw, dropped, admission) in [
        (1, 0, AdmissionStatus::WithinLimits),
        (3, 1, AdmissionStatus::Rejected),
    ] {
        let scope = ROUTED_SCOPE
            .replace("raw_data : demo.raw = 10", "raw_data : demo.raw = 1")
            .replace("predict demo.raw = 1", &format!("predict demo.raw = {raw}"))
            .replace("baseline baseline", "baseline baseline\n  limit price <= 0");
        let referee = format!(
            "{scope}\nrule convert : (demo.raw) -> demo.converted grants sci.p valid when raw >= 2 = raw"
        );
        let report = audit(
            "import referee\ntheory proposal extends baseline { predict demo.converted = 1 }",
            &referee,
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, dropped);
        assert_eq!(summary.study_admission.status, admission);
        assert_eq!(summary.status, AuditStatus::Consistent);
    }
}

#[test]
fn competing_rules_cannot_jointly_replace_a_prediction_granting_both_premises() {
    let scope = ROUTED_SCOPE
        .replace("requires sci.p", "requires sci.p, sci.q")
        .replace("raw_data : demo.raw = 10", "raw_data : demo.raw = 1")
        .replace(
            "predict demo.raw = 1",
            "predict demo.raw = 1 predict demo.intermediate = 1 assuming sci.p, sci.q",
        )
        .replace("baseline baseline", "baseline baseline\n  limit price <= 0");
    let referee = format!(
        "{scope}\nrule first : (demo.raw) -> demo.converted grants sci.p = raw\nrule second : (demo.raw) -> demo.converted grants sci.q = raw"
    );
    let report = audit(
        "import referee\ntheory proposal extends baseline { override predict demo.intermediate = 1 }",
        &referee,
    );
    assert_eq!(
        report.findings["referee::checked"].observed[0].name,
        "raw_data"
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 2);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.status, AuditStatus::Consistent);
}

#[test]
fn disabled_rules_do_not_hide_a_grant_from_an_independent_prediction() {
    let referee = ROUTED_SCOPE.replace(
        "predict demo.raw = 1",
        "predict demo.raw = 1 predict demo.converted = 1 assuming sci.p",
    );
    let with_rule =
        format!("{referee}\nrule disabled : (demo.raw) -> demo.summary requires sci.q = raw");
    let with_two_rules = format!(
        "{with_rule}\nrule also_disabled : (demo.raw) -> demo.summary requires sci.q = 2 * raw"
    );
    for library in [&referee, &with_rule, &with_two_rules] {
        let report = audit(
            "import referee\ntheory proposal extends baseline {}",
            library,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "compressed", "{finding:?}");
        assert!(
            matches!(
                finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingBridge,
                    ..
                }
            ),
            "{finding:?}"
        );
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Incomplete
        );
    }
}

#[test]
fn baseline_pricing_respects_its_own_proof_dependencies() {
    let referee = r#"
assumption sci.p : regime
assumption sci.q : mathematical
  states 1 == 1
role demo.anchor : Dimensionless
role demo.raw : Dimensionless
role demo.summary : Dimensionless
measurement anchor : demo.anchor = 10 +- 1
measurement summary : demo.summary = 1 +- 1
theory baseline { predict demo.anchor = 1 predict demo.raw = 1 }
rule conversion : (demo.raw) -> demo.summary requires sci.q grants sci.p = raw
claim identity : 1 == 1 discharges sci.q by exact_rational
scope referee {
  baseline baseline
  limit price <= 1
  check anchor_check: anchor accept chi2 <= 4
  check identity after anchor_check
  check summary_check: summary accept chi2 <= 4 after anchor_check
}
"#;
    let candidate = r#"
import referee
theory proposal extends baseline {
  override predict demo.anchor = 10
  predict demo.summary = 1
}
"#;
    let report = audit(candidate, referee);
    assert_eq!(
        report.findings["identity"].disposition.class_key(),
        "conditional_result"
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 0);
    assert_eq!(summary.complexity.price, 1);
    assert_eq!(summary.status, AuditStatus::Consistent);

    let report = audit(
        candidate,
        &referee.replace("demo.anchor = 1 predict", "demo.anchor = 10 predict"),
    );
    let summary = report.audit_summary.unwrap();
    assert_eq!(summary.complexity.dropped_assumptions, 1);
    assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
    assert_eq!(summary.status, AuditStatus::Consistent);
}

#[test]
fn derived_measurement_checks_ontology_read_by_default_parameter_boxes() {
    let prefix = r#"
assumption ontology.special : ontology
role demo.signal : Dimensionless
theory physics { assume ontology.special def gain = 1 }
"#;
    for model in [
        "theory model { param scale in [physics.gain, physics.gain] predict demo.signal = scale }",
        "mixin source { param scale in [physics.gain, physics.gain] predict demo.signal = scale }\n\
         theory model { include source }",
    ] {
        let upstream = format!(
            "{prefix}{model}\nmeasurement sample : demo.signal = 1 +- 1\n\
             compare upstream : sample ~ model accept chi2 <= 1 by consistency_graph"
        );
        let report = check(&upstream, &[]);
        clean(&report);
        assert_eq!(
            report.findings["upstream"].disposition.class_key(),
            "compared"
        );
        assert!(
            report.findings["upstream"]
                .assumptions
                .contains("ontology.special")
        );
        let downstream = format!(
            "{upstream}\nmeasurement downstream : demo.signal = 1 +- 1 {{ derived from upstream }}"
        );
        let report = check(&downstream, &[]);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::OntologyInMeasurement),
            "{:?}",
            report.diagnostics
        );

        let overridden = downstream.replace("accept chi2", "at scale = 1 accept chi2");
        clean(&check(&overridden, &[]));

        let derived_inference = format!(
            "{}\nmeasurement independent : demo.signal = 1 +- 1\n\
             compare checked : downstream ~ independent by gaussian_ldlt",
            downstream.replace("measurement downstream", "inference downstream")
        );
        let report = check(&derived_inference, &[]);
        clean(&report);
        blocked(&report, "checked", "ontology.special");
    }
}

#[test]
fn derived_measurement_ignores_unread_theory_and_mixin_defs() {
    let report = check(
        r#"
assumption ontology.special : ontology
role demo.signal : Dimensionless
theory physics { assume ontology.special def gain = 1 }
mixin source {
  def spare = physics.gain
  predict demo.signal = 1
}
theory model {
  include source
  def unused = physics.gain
}
measurement sample : demo.signal = 1 +- 1
compare upstream : sample ~ model by gaussian_ldlt
measurement downstream : demo.signal = 1 +- 1 { derived from upstream }
"#,
        &[],
    );
    clean(&report);
    assert!(
        report.findings["upstream"]
            .assumptions
            .assumptions
            .is_empty()
    );
}

#[test]
fn missing_bridge_preserves_theory_ontology_on_the_ledger() {
    let report = check(
        r#"
assumption ontology.special : ontology
role demo.raw : Dimensionless
role demo.missing : Dimensionless
theory model { assume ontology.special predict demo.raw = 1 }
measurement sample : demo.missing = 1 +- 1
compare checked : sample ~ model by gaussian_ldlt
"#,
        &[],
    );
    clean(&report);
    let finding = &report.findings["checked"];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::MissingBridge,
                ..
            }
        ),
        "{finding:?}"
    );
    assert_eq!(finding.assumptions.assumptions.len(), 1);
    let ontology = finding
        .assumptions
        .by_kind(AssumptionKind::PhysicalOntology);
    assert_eq!(ontology.len(), 1);
    assert_eq!(ontology[0].id, "ontology.special");
}

#[test]
fn routing_premise_pricing_is_independent_of_how_the_grant_was_dropped() {
    let referee = ROUTED_SCOPE.replace(
        "predict demo.raw = 1",
        "def k = 1 predict demo.raw = 1 predict demo.converted = k assuming sci.p, sci.q",
    );
    for (withdrawal, replacement) in [
        (" relax sci.p", ""),
        ("", "override predict demo.converted = 1"),
        ("", "override def k = 2"),
    ] {
        let candidate = format!(
            "import referee\ntheory proposal extends baseline {{{withdrawal} override predict demo.raw = 10 {replacement} }}"
        );
        let report = audit(&candidate, &referee);
        assert_eq!(
            report.findings["referee::checked"].observed[0].name,
            "raw_data"
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1, "{candidate}");
        assert_eq!(summary.status, AuditStatus::Consistent);
    }
}

#[test]
fn surviving_prediction_grants_are_priced_equally_in_joint_and_split_blocks() {
    let referee = r#"
assumption sci.p : regime
assumption sci.q : regime
role demo.a : Dimensionless
role demo.b : Dimensionless
role demo.c : Dimensionless
measurement a_data : demo.a = 1 +- 1
measurement c_data : demo.c = 1 +- 1
theory baseline { predict demo.a = 1 assuming sci.p predict demo.b = 1 assuming sci.q }
rule conversion : (demo.b) -> demo.c requires sci.q = b
scope referee {
  baseline baseline
  limit price <= 1
  BLOCKS
}
"#;
    for blocks in [
        "check joint: a_data, c_data accept chi2 <= 4",
        "check first: a_data accept chi2 <= 4\n  check second: c_data accept chi2 <= 4",
    ] {
        let report = audit(
            "import referee\ntheory proposal extends baseline { relax sci.q }",
            &referee.replace("BLOCKS", blocks),
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1, "{blocks}");
        assert_eq!(summary.complexity.price, 1);
        assert_eq!(summary.status, AuditStatus::Incomplete);
    }
}

fn guarded_scope(data: u32) -> String {
    ROUTED_SCOPE
        .replace(
            "raw_data : demo.raw = 10",
            &format!("raw_data : demo.raw = {data}"),
        )
        .replace("baseline baseline", "baseline baseline\n  limit price <= 0")
}

#[test]
fn rule_guards_read_the_parameter_box_when_routing_and_pricing() {
    let rule = "rule convert : (demo.raw) -> demo.converted grants sci.p valid when raw >= 2 = raw";
    for (prediction, inside) in [
        ("predict demo.raw = 3", true),
        ("param k in [3, 3] predict demo.raw = k", true),
        ("param k in [2, 4] predict demo.raw = k", true),
        ("param k in [0, 1] predict demo.raw = k", false),
    ] {
        let tier = format!("{}\n{rule}", guarded_scope(12)).replace(
            "theory baseline { predict demo.raw = 1 }",
            &format!("theory baseline {{ {prediction} }}"),
        );
        let report = audit("import referee\ntheory proposal extends baseline {}", &tier);
        let finding = &report.findings["referee::checked"];
        let expected = if inside { "compressed" } else { "raw_data" };
        assert_eq!(finding.observed[0].name, expected, "{prediction}");

        let price = format!("{}\n{rule}", guarded_scope(3)).replace(
            "theory baseline { predict demo.raw = 1 }",
            &format!("theory baseline {{ {prediction} }}"),
        );
        let report = audit(
            "import referee\ntheory proposal extends baseline { predict demo.converted = 1 }",
            &price,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{prediction}");
        let summary = report.audit_summary.unwrap();
        assert_eq!(
            summary.complexity.dropped_assumptions,
            usize::from(inside),
            "{prediction}"
        );
        let admission = if inside {
            AdmissionStatus::Rejected
        } else {
            AdmissionStatus::WithinLimits
        };
        assert_eq!(summary.study_admission.status, admission, "{prediction}");
        assert_eq!(summary.status, AuditStatus::Consistent, "{prediction}");
    }
}

#[test]
fn a_unique_rule_outside_its_domain_cannot_hide_the_routed_conflict() {
    let rule = "rule convert : (demo.raw) -> demo.summary grants sci.p valid when raw >= 2 = raw";
    let duplicate = rule.replace("rule convert ", "rule duplicate ");
    for rules in [
        String::new(),
        rule.to_owned(),
        format!("{rule}\n{duplicate}"),
    ] {
        let referee = format!("{}\n{rules}", ROUTED_SCOPE);
        let report = audit(
            "import referee\ntheory proposal extends baseline {}",
            &referee,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "raw_data", "{rules}");
        assert_eq!(finding.disposition.class_key(), "conflict", "{rules}");
        assert_eq!(
            finding.measures["chi2_min"].as_interval().unwrap().lo,
            "81",
            "{rules}"
        );
        assert_eq!(
            report.audit_summary.unwrap().status,
            AuditStatus::Contradicted
        );
    }
    let report = check(
        &format!(
            "{}\n{rule}\ncompare direct: compressed ~ baseline\n  by gaussian_ldlt",
            ROUTED_SCOPE
        ),
        &[],
    );
    assert!(
        matches!(
            report.findings["direct"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ),
        "{:?}",
        report.findings["direct"]
    );
}

#[test]
fn an_unreachable_rule_grant_does_not_offset_a_dropped_premise() {
    let scope = guarded_scope(1)
        .replace("requires sci.p", "requires sci.q, sci.p")
        .replace("compressed when not sci.p", "compressed when not sci.q")
        .replace(
            "theory baseline { predict demo.raw = 1 }",
            r#"theory baseline {
  predict demo.raw = 1
  predict demo.intermediate = 1 assuming sci.p
  predict aa assuming sci.p { demo.converted = 1 }
  predict bb assuming sci.p { demo.converted = 2 }
}
role demo.absent : Dimensionless
role demo.spare : Dimensionless"#,
        );
    for grant in ["", "grants sci.p"] {
        let referee =
            format!("{scope}\nrule unused : (demo.absent) -> demo.spare {grant} = absent");
        let report = audit(
            "import referee\ntheory proposal extends baseline { override predict demo.intermediate = 1 }",
            &referee,
        );
        assert_eq!(
            report.findings["referee::checked"].observed[0].name,
            "raw_data"
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1, "{grant}");
        assert_eq!(
            summary.study_admission.status,
            AdmissionStatus::Rejected,
            "{grant}"
        );
        assert_eq!(summary.status, AuditStatus::Consistent, "{grant}");
    }
}

#[test]
fn joint_supersession_prices_ontology_carried_from_a_replaced_root() {
    let referee = r#"
assumption ont.o : ontology
assumption sci.p : regime
assumption sci.q : regime
role demo.a : Dimensionless
role demo.b : Dimensionless
role demo.c : Dimensionless
role demo.d : Dimensionless
role demo.spare : Dimensionless
inference first : demo.a = 1 +- 1 { conditioned on ca requires sci.p }
inference second : demo.b = 1 +- 1 {
  assuming ont.o
  conditioned on cb requires sci.q
}
inference lower_a : demo.c = 1 +- 1 {
  derived from second
  EXTRA
  supersedes first when not sci.p
}
measurement lower_b : demo.d = 1 +- 1 { supersedes second when not sci.q }
theory baseline {
  predict demo.a = 1 assuming sci.p
  predict demo.b = 1 assuming sci.q
  predict demo.c = 1 assuming sci.q
  predict demo.d = 1
  predict demo.spare = 1 assuming ont.o
}
scope referee {
  baseline baseline
  limit price <= 0
  check checked: first, second accept chi2 <= 4 when lower_a, lower_b accept chi2 <= 4
}
"#;
    for extra in ["", "conditioned on lineage requires ont.o"] {
        let referee = referee.replace("EXTRA", extra);
        let report = audit(
            "import referee\ntheory proposal extends baseline { override predict demo.spare = 1 }",
            &referee,
        );
        assert_eq!(
            report.findings["referee::checked"].observed[0].name,
            "first"
        );
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 1, "{extra}");
        assert_eq!(
            summary.study_admission.status,
            AdmissionStatus::Rejected,
            "{extra}"
        );
        assert_eq!(summary.status, AuditStatus::Consistent, "{extra}");

        let report = audit(
            "import referee\ntheory proposal extends baseline { override predict demo.a = 1 override predict demo.b = 1 override predict demo.spare = 1 }",
            &referee,
        );
        let finding = &report.findings["referee::checked"];
        assert_eq!(finding.observed[0].name, "lower_a");
        blocked(&report, "referee::checked", "ont.o");
        let summary = report.audit_summary.unwrap();
        assert_eq!(summary.complexity.dropped_assumptions, 2, "{extra}");
        assert_eq!(summary.status, AuditStatus::Incomplete, "{extra}");
    }
}

const REPLACED_BOUND: &str = r#"
role lab.signal
assumption reg.verified : regime
theory root {
  param cap in [0, 1]
  param x in [0, 5]
  where x <= root.cap
}
theory base extends root {
  override def cap = 1
  predict lab.signal = x assuming reg.verified
}
inference obs : lab.signal = 3 +- 0.1 { conditioned on fit_tag requires reg.verified }
measurement raw : lab.signal = 7 +- 0.1 { supersedes obs when not reg.verified }
scope referee {
  baseline base
  limit price <= 1
  check test: obs accept chi2 <= 1 when raw accept chi2 <= 1
}
"#;

#[test]
fn replacing_a_qualified_constraint_member_withdraws_inherited_evidence() {
    for referee in [
        REPLACED_BOUND.to_owned(),
        REPLACED_BOUND.replace("root.cap", "cap"),
        format!(
            "def ceiling() = root.cap\n{}",
            REPLACED_BOUND.replace("root.cap", "ceiling()")
        ),
    ] {
        for replacement in ["def cap = 3", "param cap in [3, 3]"] {
            let candidate = format!(
                "import referee (base as source)\ntheory proposal extends source {{ override {replacement} }}"
            );
            let report = audit(&candidate, &referee);
            let finding = &report.findings["referee::test"];
            assert_eq!(finding.observed[0].name, "raw", "{replacement}");
            assert_eq!(finding.disposition.class_key(), "conflict");
            assert_eq!(finding.measures["chi2_min.lo"], "1600");
            let summary = report.audit_summary.unwrap();
            assert_eq!(summary.complexity.dropped_assumptions, 1);
            assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);

            let no_route = referee.replace(" when raw accept chi2 <= 1", "").replace(
                "measurement raw : lab.signal = 7 +- 0.1 { supersedes obs when not reg.verified }",
                "",
            );
            let withheld = audit(&candidate, &no_route);
            blocked(&withheld, "referee::test", "reg.verified");
        }
    }

    let permitted = audit(
        "import referee\ntheory proposal extends base { override def cap = 3 assume reg.verified }",
        &REPLACED_BOUND.replace("baseline base", "baseline base allow reg.verified"),
    );
    let finding = &permitted.findings["referee::test"];
    assert_eq!(finding.observed[0].name, "obs");
    assert_eq!(finding.disposition.class_key(), "compared");
    assert_eq!(finding.measures["chi2"], "0");
    assert_eq!(
        permitted.audit_summary.unwrap().study_admission.status,
        AdmissionStatus::WithinLimits
    );
}

#[test]
fn replaced_qualified_parameters_follow_the_active_definition_dependencies() {
    let source = REPLACED_BOUND.replace(
        "override def cap = 1",
        "def limit_value = 1 override def cap = limit_value",
    );
    let changed = audit(
        "import referee\ntheory proposal extends base { override def limit_value = 3 }",
        &source,
    );
    let finding = &changed.findings["referee::test"];
    assert_eq!(finding.observed[0].name, "raw");
    assert_eq!(finding.disposition.class_key(), "conflict");
    let unchanged = audit(
        "import referee\ntheory proposal extends base { def other = 3 }",
        &source,
    );
    let finding = &unchanged.findings["referee::test"];
    assert_eq!(finding.observed[0].name, "obs");
    assert_eq!(finding.measures["chi2_min.lo"], "400");
}

#[test]
fn differentiate_the_replacement_of_an_ancestor_parameter() {
    let referee = r#"
role lab.signal
measurement observed : lab.signal = 3 +- 0.1 {}
theory root {
  param cap in [0, 0]
  def helper = cap
  predict lab.signal = cap
}
scope referee { baseline root check test: observed accept chi2 <= 1 }
"#;
    for member in ["cap", "root.cap", "root.helper"] {
        let run = |body: &str| {
            let candidate = format!(
                "import referee\ntheory proposal extends root {{
                  param v in [0, 3]
                  override def cap = v
                  override predict lab.signal = deriv(v, {body})
                }}"
            );
            audit(&candidate, referee)
        };
        let product = run(&format!("v * {member}"));
        let finding = &product.findings["referee::test"];
        assert_eq!(finding.disposition.class_key(), "compared", "{member}");
        assert_eq!(finding.measures["witness.v"], "3/2");
        assert_eq!(finding.measures["chi2"], "0");
        let summary = product.audit_summary.unwrap();
        assert_eq!(summary.status, AuditStatus::Accommodation);
        assert!(summary.unused_parameters.is_empty());
        let constant = run(member);
        let finding = &constant.findings["referee::test"];
        assert_eq!(finding.disposition.class_key(), "conflict", "{member}");
        assert_eq!(
            finding.measures["chi2_min"].as_interval().unwrap().lo,
            "400"
        );
        assert_eq!(constant.audit_summary.unwrap().unused_parameters.len(), 1);
    }
}

#[test]
fn foreign_derivatives_cannot_capture_an_ancestor_parameter_replacement() {
    for slope in ["deriv(t, t * root.k)", "root.slope(t)"] {
        let source = format!(
            r#"
role lab.signal
measurement observed : lab.signal = 3 +- 0.1 {{}}
theory root {{
  param k in [0, 3]
  def slope(t) = deriv(t, t * k)
}}
theory foreign extends root {{ def other(t) = {slope} }}
theory active extends root {{
  override def k = 3
  predict lab.signal = foreign.other(1)
}}
compare test: observed ~ active accept chi2 <= 1 by consistency_graph
"#
        );
        let report = check(&source, &[]);
        clean(&report);
        let finding = &report.findings["test"];
        assert!(
            !finding.measures.contains_key("chi2"),
            "{slope}: {finding:?}"
        );
        assert_eq!(
            finding.disposition.class_key(),
            "unresolved",
            "{slope}: {finding:?}"
        );
    }
}

#[test]
fn inherited_constraints_distinguish_lexical_definitions_from_parameter_reads() {
    for parent in ["base", "source", "relay"] {
        let candidate = format!(
            "import referee (base, base as source)\ntheory relay extends base {{}}\ntheory proposal extends {parent} {{ override def knob = 5 }}"
        );
        for (members, anchored) in [
            ("def knob = 2 def cutoff = knob", true),
            ("def knob = 2 def cutoff when knob > 0 = 2", true),
            ("param knob in [1, 2] def cutoff = knob", false),
            ("param knob in [1, 2] def cutoff when knob > 0 = 2", false),
        ] {
            let referee = format!(
                r#"
role lab.signal
assumption reg.review : regime
theory root {{ param cap in [0, 2] param x in [0, 8] where x <= root.cap }}
theory base extends root {{
  {members}
  override def cap = base.cutoff
  predict lab.signal = x assuming reg.review
}}
inference obs : lab.signal = 5 +- 0.25 {{ conditioned on fitted requires reg.review }}
measurement raw : lab.signal = 2 +- 0.25 {{ supersedes obs when not reg.review }}
scope referee {{
  baseline base
  limit price <= 1
  check test: obs accept chi2 <= 1 when raw accept chi2 <= 1
}}
"#
            );
            let report = audit(&candidate, &referee);
            let finding = &report.findings["referee::test"];
            let summary = report.audit_summary.unwrap();
            if anchored {
                assert_eq!(finding.observed[0].name, "obs", "{members} in {parent}");
                assert_eq!(finding.disposition.class_key(), "conflict");
                assert_eq!(finding.measures["chi2_min.lo"], "144");
                assert_eq!(summary.complexity.dropped_assumptions, 0);
                assert_eq!(
                    summary.study_admission.status,
                    AdmissionStatus::WithinLimits
                );
            } else {
                assert_eq!(finding.observed[0].name, "raw", "{members} in {parent}");
                assert_eq!(finding.disposition.class_key(), "compared");
                assert_eq!(finding.measures["chi2"], "0");
                assert_eq!(summary.complexity.dropped_assumptions, 1);
                assert_eq!(summary.study_admission.status, AdmissionStatus::Rejected);
            }
        }
    }
}

#[test]
fn sibling_derivatives_can_explicitly_return_to_the_selected_branch() {
    for cap in ["5", "3 + t"] {
        for (expr, score) in [
            ("live.helper", "0"),
            ("deriv(z, z * live.helper)", "0"),
            ("deriv(z, z * indirect())", "0"),
            ("deriv(z, z * root.helper)", "4"),
            ("deriv(z, z * (root.helper - live.helper))", "9"),
        ] {
            let source = format!(
                r#"
role lab.signal
measurement observed: lab.signal = 5 +- 1
theory root {{ param gain in [0, 9] def helper = gain }}
theory live extends root {{}}
def indirect() = live.helper
theory side extends root {{ override def gain = 7 def pick(z) = {expr} }}
theory model extends live {{
    param t in [1, 3]
    override def gain = {cap}
    predict lab.signal = side.pick(1)
}}
compare graph: observed ~ model at t = 2 accept chi2 <= 1 by consistency_graph
compare point: observed ~ model at t = 2 accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ model at t = 2 accept chi2 <= 1 by bounded_gaussian
"#
            );
            let report = check(&source, &[]);
            clean(&report);
            for name in ["graph", "point", "bound"] {
                let f = &report.findings[name];
                assert_eq!(
                    f.disposition.class_key(),
                    if score == "0" { "compared" } else { "conflict" },
                    "{name} {cap} {expr}: {f:?}"
                );
                if let Some(value) = f.measures.get("chi2") {
                    assert_eq!(value, score, "{name} {cap} {expr}: {f:?}");
                } else {
                    assert_eq!(f.measures["chi2_min"].as_interval().unwrap().lo, score);
                }
            }
        }
    }
}
