use crate::span::{SourceFile, Span};
use serde::{Deserialize, Serialize};
use std::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum Code {
    UnexpectedChar = 1,
    UnterminatedString = 2,
    MalformedNumber = 3,
    ExpectedItem = 101,
    UnexpectedToken = 102,
    ReservedWord = 103,
    UnclosedDelimiter = 104,
    DuplicateClause = 105,
    MissingClause = 106,
    Juxtaposition = 107,
    MixedChain = 108,
    LooseUnit = 109,
    MalformedGoal = 110,
    UnknownWord = 111,
    InvalidScaledUnit = 112,
    UnresolvedName = 120,
    DuplicateDefinition = 121,
    UnknownImport = 122,
    UnknownAssumptionKind = 123,
    UnknownUnit = 124,
    InvalidUnitDeclaration = 125,
    MethodGoalMismatch = 207,
    DimensionMismatch = 301,
    RoleMismatch = 302,
    InvalidArgument = 303,
    UnfilledHole = 304,
    BoundedInCovariance = 312,
    NuisanceDoubleCounted = 315,
    NonAffineEmission = 316,
    SplitFactorPin = 317,
    InvalidFitBound = 318,
    PredictionWithoutLineage = 321,
    OntologyInMeasurement = 322,
    InvalidSupersession = 323,
    InvalidComposition = 324,
    InvalidBackendRange = 325,
    DependencyCycle = 330,
    CandidateShadowing = 341,
    CandidateForbiddenItem = 342,
    CandidateAssumptionNamespace = 343,
    RowCountMismatch = 401,
    ArtifactHashMismatch = 402,
    HashHole = 403,
    InvalidDataArtifact = 404,
    ReleaseRowConflict = 406,
    ArtifactShapeMismatch = 405,
    InvalidFoldTable = 407,
    CovarianceIncludesMismatch = 408,
}

impl Code {
    pub const ALL: &'static [Code] = &[
        Code::UnexpectedChar,
        Code::UnterminatedString,
        Code::MalformedNumber,
        Code::ExpectedItem,
        Code::UnexpectedToken,
        Code::ReservedWord,
        Code::UnclosedDelimiter,
        Code::DuplicateClause,
        Code::MissingClause,
        Code::Juxtaposition,
        Code::MixedChain,
        Code::LooseUnit,
        Code::MalformedGoal,
        Code::UnknownWord,
        Code::InvalidScaledUnit,
        Code::UnresolvedName,
        Code::DuplicateDefinition,
        Code::UnknownImport,
        Code::UnknownAssumptionKind,
        Code::UnknownUnit,
        Code::InvalidUnitDeclaration,
        Code::MethodGoalMismatch,
        Code::DimensionMismatch,
        Code::RoleMismatch,
        Code::InvalidArgument,
        Code::UnfilledHole,
        Code::BoundedInCovariance,
        Code::NuisanceDoubleCounted,
        Code::NonAffineEmission,
        Code::SplitFactorPin,
        Code::InvalidFitBound,
        Code::PredictionWithoutLineage,
        Code::OntologyInMeasurement,
        Code::InvalidSupersession,
        Code::InvalidComposition,
        Code::InvalidBackendRange,
        Code::DependencyCycle,
        Code::CandidateShadowing,
        Code::CandidateForbiddenItem,
        Code::CandidateAssumptionNamespace,
        Code::RowCountMismatch,
        Code::ArtifactHashMismatch,
        Code::HashHole,
        Code::InvalidDataArtifact,
        Code::ArtifactShapeMismatch,
        Code::ReleaseRowConflict,
        Code::InvalidFoldTable,
        Code::CovarianceIncludesMismatch,
    ];

    pub fn as_str(self) -> String {
        format!("P{:04}", self as u16)
    }

    pub fn explanation(self) -> &'static str {
        match self {
            Code::UnexpectedChar => {
                "Use the identifier letters, operators and string escapes listed in `plumb doc language`. Separate Greek letters from other letters with `_`, as in `Ω_m`."
            }
            Code::UnterminatedString => {
                "Close the string with a double quote before the end of the line. Escape any double quote inside the string as `\\\"`."
            }
            Code::MalformedNumber => {
                "Check the literal's syntax and range. A scientific exponent needs digits after `e` and any sign, while row counts and unit powers must be integers."
            }
            Code::ExpectedItem => {
                "Start a declaration with a keyword such as `def`, `claim`, or `compare`. Place imports before declarations."
            }
            Code::UnexpectedToken => {
                "At the marked location, supply the token or expression named in the diagnostic. Remove any extra token that appears there."
            }
            Code::ReservedWord => "Choose an identifier that Plumb does not reserve as a keyword.",
            Code::UnclosedDelimiter => {
                "Add the matching closing delimiter for the marked opener before starting the next clause or declaration."
            }
            Code::DuplicateClause => {
                "Keep one clause of the reported kind on the declaration. Combine its contents if the clause accepts a list."
            }
            Code::MissingClause => {
                "Supply the missing clause. When Plumb cannot select a unique certified checker, end the declaration with an explicit `by method`. See `plumb doc checkers`."
            }
            Code::Juxtaposition => {
                "Insert `*` between a number and the following function call to express multiplication."
            }
            Code::MixedChain => {
                "Write the comparison chain in a single direction or join the individual comparisons with `and`."
            }
            Code::LooseUnit => {
                "Attach the exponent directly to the unit, as in `2 kpc^2`. Use `(2 kpc)^2` to raise the whole quantity to a power."
            }
            Code::MalformedGoal => {
                "Use a theory name or application before `supports` or `conflicts`, followed by the condition being tested. In an `ode` proposition, place surrogates either inline on every equation or in `on` pieces, not both."
            }
            Code::UnknownWord => {
                "Use one of the spellings listed in the diagnostic for this clause."
            }
            Code::InvalidScaledUnit => {
                "A scaled unit states the factor printed with a data column, as in `Table[Dimensionless, 1e-8 erg/cm^2/s]` or `1e-9 Dimensionless`. Write a positive decimal scale, a space and a unit or `Dimensionless`, without `*`. Use it only among the element types of a `Table`, `CSV`, `FITS` or `Matrix` artifact. Every read of the column is the exact physical quantity in the plain unit, so use the plain unit everywhere else."
            }
            Code::UnresolvedName => {
                "Check the spelling and qualification of the name, then declare it in scope or import the module that provides it."
            }
            Code::DuplicateDefinition => {
                "Give the declarations distinct names or remove the redundant declaration. A premise takes one discharging claim."
            }
            Code::UnknownImport => {
                "Check the `import` path or run `plumb list modules` to find the module."
            }
            Code::UnknownAssumptionKind => {
                "Use `PhysicalOntology`, `RegimeApproximation`, `NumericalApproximation`, `CalibrationAndInstrument`, `StatisticalModel`, or `MathematicalPremise` to classify the assumption."
            }
            Code::UnknownUnit => {
                "Use a recognized Plumb unit symbol. If the name is a variable, insert `*` to multiply by it."
            }
            Code::InvalidUnitDeclaration => {
                "Only std.core declares units. A base unit (m, s, kg, A, K, mol, arcsec, mag) takes only an authority. A derived unit needs a name, a dimension in coherent base units, a scale and an authority. Its scale must have the declared dimension and equal a positive exact rational times an integer power of `pi`."
            }
            Code::MethodGoalMismatch => {
                "Choose a verification method that accepts this goal shape, such as `exact_scaling` for a scaling invariance. Only a `MathematicalPremise` or `NumericalApproximation` may declare `states` or be discharged. A claim that discharges a premise must prove exactly the proposition the premise states, and only the standard library discharges its own premises. Certified ODE state reads (`<premise>.<state>(...)`) are allowed only in `ode_enclosure` claims, which must contain at least one."
            }
            Code::DimensionMismatch => {
                "Check the units and arithmetic so the expression has the physical dimension required by the declaration or comparison."
            }
            Code::RoleMismatch => {
                "Compare quantities with the same observable role. Give every row of an observable or fit axis manifest a declared role, and give a prediction or rule exactly one arm per target role. Match coordinate names and physical roles. Use an explicit axis label mapping or a rule for a change of coordinates."
            }
            Code::InvalidArgument => {
                "Pass a value the function accepts. A constant argument such as the degree of `chebyshev(n, x)` must be an exact number within the documented range."
            }
            Code::UnfilledHole => {
                "Replace each `?` with an expression and check again. Matching a local's type does not establish its physical meaning. A hole blocks checking even in an unused definition."
            }
            Code::BoundedInCovariance => {
                "Keep the systematic in a separate `bounded ...` stage and compare with `by bounded_gaussian` or `by consistency_graph`."
            }
            Code::SplitFactorPin => {
                "Pin the axes from one fit together in a single pin clause with their joint covariance."
            }
            Code::InvalidFitBound => {
                "Use exact, ordered validity endpoints in the parameter's units and a certified nonnegative, dimensionless Gaussianity defect bound."
            }
            Code::NonAffineEmission => {
                "Use an affine combination of named fitted coordinates with exact rational coefficients."
            }
            Code::NuisanceDoubleCounted => {
                "The covariance already includes this nuisance parameter. Remove the separate `shared` clause or use a covariance that excludes the nuisance."
            }
            Code::PredictionWithoutLineage => {
                "Add a `derived from` clause to the `prediction` and name the inputs that contributed to it."
            }
            Code::OntologyInMeasurement => {
                "Keep `PhysicalOntology` assumptions off empirical measurements. Declare the model-conditioned result as an `inference` with `conditioned on`."
            }
            Code::InvalidSupersession => {
                "Declare `supersedes <observation> when not <assumption>` on a `measurement` or `inference` that replaces a different `measurement` or `inference`, naming only assumptions from that observation's `conditioned on ... requires` clause. A scope replacement budget names its complete observation group once and sets a fixed upper chi2 cut."
            }
            Code::InvalidComposition => {
                "Use `override param`, `override def` or `override predict` only for a member or role inherited through `extends` or supplied by an included mixin. Use `relax` only for premises the parent or its effective predictions grant."
            }
            Code::InvalidBackendRange => {
                "Bind a multipole range only from a CAMB spectrum backend (camb.lensed_tt, camb.lensed_ee, camb.lensed_te or camb.lens_potential_pp), as `param tt(l in range(lo, hi)) : Dimensionless from camb.lensed_tt(<cosmology>, l, <discrepancy>)`. Give integer literal bounds with lo below hi, covering multipoles from 2 to 9000, and pass the binder once, as the multipole argument."
            }
            Code::CandidateShadowing => {
                "Choose a candidate name distinct from the referee and standard library symbols."
            }
            Code::CandidateAssumptionNamespace => {
                "Audit candidates declare new premises under <family>.cand.<name> so they can never be confused with referee premises."
            }
            Code::CandidateForbiddenItem => {
                "Audit candidates may import modules and declare assumptions, assumption bundles, mixins, theories, definitions, inline predictions, claims, and an audit against a frozen library scope. A candidate claim may discharge only candidate premises."
            }
            Code::DependencyCycle => {
                "Break the cycle: an import, definition, theory, mixin, assumption bundle, rule, observable, or obligation cannot depend on itself, directly or through other declarations."
            }
            Code::RowCountMismatch => {
                "Check that the pinned artifact is the intended dataset and that its actual row count matches the `rows` pin."
            }
            Code::ArtifactHashMismatch => {
                "Supply the artifact bytes matching its lockfile digest, or run `plumb lock` after verifying a deliberate data revision."
            }
            Code::InvalidFoldTable => {
                "Supply the pinned nonempty table and matching ordered axis, with one declared unit per numeric column."
            }
            Code::InvalidDataArtifact => "Supply complete data in the declared artifact format.",
            Code::ArtifactShapeMismatch => {
                "Match the artifact dimensions and axis ordering to the declared manifests."
            }
            Code::CovarianceIncludesMismatch => {
                "Declare the same nuisance set in the Matrix JSON and the artifact's `includes` clause."
            }
            Code::ReleaseRowConflict => {
                "Give each release row consistent metadata and declare the catalogue for any object IDs."
            }
            Code::HashHole => {
                "Run `plumb lock` to pin the artifact's exact-byte SHA-256 in the lockfile before checking it."
            }
        }
    }
}

impl Serialize for Code {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.as_str())
    }
}

impl<'de> Deserialize<'de> for Code {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Self::ALL
            .iter()
            .copied()
            .find(|code| code.as_str() == text)
            .ok_or_else(|| serde::de::Error::custom(format_args!("unknown Plumb code {text:?}")))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fix {
    pub span: Span,
    pub replacement: String,
    pub machine_applicable: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct HoleInfo {
    pub expected_type: Option<String>,
    pub expected_unit: Option<String>,
    pub role: Option<String>,
    pub signature: Option<String>,
    pub locals: Vec<HoleLocal>,
    pub candidates: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HoleLocal {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: Code,
    pub severity: Severity,
    pub message: String,
    pub primary: Label,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub secondary: Vec<Label>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub help: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fix: Option<Fix>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hole: Option<Box<HoleInfo>>,
}

pub fn did_you_mean<'a>(
    query: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    plumb_domain::names::closest_names(query, candidates, 1)
        .into_iter()
        .next()
}

pub fn did_you_mean_many<'a>(
    query: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Vec<&'a str> {
    plumb_domain::names::closest_names(query, candidates, 3)
}

impl Diagnostic {
    pub(crate) fn with_suggestion<'a>(
        mut self,
        query: &str,
        candidates: impl IntoIterator<Item = &'a str>,
    ) -> Self {
        if let Some(name) = did_you_mean(query, candidates) {
            self.help.insert(0, format!("did you mean `{name}`?"));
        }
        self
    }

    pub fn syntax_error(
        code: Code,
        span: Span,
        message: impl Into<String>,
        help: impl Into<String>,
    ) -> Self {
        let message = message.into();
        Self {
            code,
            severity: Severity::Error,
            primary: Label {
                span,
                text: message.clone(),
            },
            message,
            secondary: Vec::new(),
            help: vec![help.into()],
            fix: None,
            hole: None,
        }
    }

    pub(crate) fn hole(span: Span, info: HoleInfo) -> Self {
        let expected = info.expected_type.as_deref().map_or_else(
            || "the expected type is unknown".to_owned(),
            |ty| format!("expected `{ty}`"),
        );
        let mut diagnostic = Self::syntax_error(
            Code::UnfilledHole,
            span,
            format!("unfilled expression `?`, {expected}"),
            Code::UnfilledHole.explanation(),
        );
        if let Some(signature) = &info.signature {
            diagnostic.help.push(format!("in `{signature}`"));
        }
        if let Some(role) = &info.role {
            diagnostic.help.push(format!("target role `{role}`"));
        }
        if !info.locals.is_empty() {
            let locals = info
                .locals
                .iter()
                .map(|local| {
                    format!(
                        "`{} : {}`",
                        local.name,
                        local.ty.as_deref().unwrap_or("unknown")
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            diagnostic.help.push(format!("in scope {locals}"));
        }
        if !info.candidates.is_empty() {
            diagnostic.help.push(format!(
                "matching locals `{}`",
                info.candidates.join("`, `")
            ));
        }
        diagnostic.hole = Some(Box::new(info));
        diagnostic
    }
}

pub fn render(diag: &Diagnostic, files: &[SourceFile]) -> String {
    let sev = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let mut out = format!("{sev}[{}]: {}\n", diag.code.as_str(), diag.message);
    render_label(&mut out, &diag.primary, files, "-->", '^');
    for label in &diag.secondary {
        render_label(&mut out, label, files, ":::", '-');
    }
    for help in &diag.help {
        let _ = writeln!(out, "   = help: {help}");
    }
    if let Some(fix) = &diag.fix {
        let _ = writeln!(out, "   = fix: `{}`", fix.replacement.escape_debug());
    }
    out
}

fn render_label(out: &mut String, label: &Label, files: &[SourceFile], arrow: &str, mark: char) {
    let Some(file) = files.iter().find(|f| f.id == label.span.file) else {
        return;
    };
    let (line, col) = file.line_col(label.span.start);
    let (end_line, end_col) = file.line_col(label.span.end.max(label.span.start));
    let line_text = file.line_text(line);
    let gutter = line.to_string().len().max(2);
    let _ = writeln!(out, "{:gutter$}{arrow} {}:{line}:{col}", "", file.name);
    let _ = writeln!(out, "{:>width$}|", "", width = gutter + 1);
    let _ = write!(out, "{line:>gutter$} | ");
    let mut prefix = String::new();
    let mut marked = 0;
    for (i, ch) in line_text.chars().enumerate() {
        // Show hidden controls and combining marks without moving the source location.
        let width = if ch.is_ascii_graphic() || matches!(ch, ' ' | '\t') {
            out.push(ch);
            1
        } else {
            let escaped = ch.escape_debug();
            let width = escaped.len();
            out.extend(escaped);
            width
        };
        let column = i as u32 + 1;
        if column < col {
            prefix.extend(std::iter::repeat_n(
                if ch == '\t' { '\t' } else { ' ' },
                width,
            ));
        } else if end_line != line || column < end_col {
            marked += width;
        }
    }
    out.push('\n');
    let marks = mark.to_string().repeat(marked.max(1));
    let _ = write!(out, "{:gutter$} | {prefix}{marks}", "");
    if !label.text.is_empty() {
        let _ = write!(out, " {}", label.text);
    }
    out.push('\n');
}
