use crate::syntax::span::{SourceFile, Span};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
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
    UnresolvedName = 120,
    DuplicateDefinition = 121,
    UnknownImport = 122,
    UnknownAssumptionKind = 123,
    UnknownUnit = 124,
    MethodGoalMismatch = 207,
    DimensionMismatch = 301,
    RoleMismatch = 302,
    BoundedInCovariance = 312,
    NuisanceDoubleCounted = 315,
    PredictionWithoutLineage = 321,
    OntologyInMeasurement = 322,
    RowCountMismatch = 401,
    ArtifactHashMismatch = 402,
    HashHole = 403,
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
        Code::UnresolvedName,
        Code::DuplicateDefinition,
        Code::UnknownImport,
        Code::UnknownAssumptionKind,
        Code::UnknownUnit,
        Code::MethodGoalMismatch,
        Code::DimensionMismatch,
        Code::RoleMismatch,
        Code::BoundedInCovariance,
        Code::NuisanceDoubleCounted,
        Code::PredictionWithoutLineage,
        Code::OntologyInMeasurement,
        Code::RowCountMismatch,
        Code::ArtifactHashMismatch,
        Code::HashHole,
    ];

    pub fn as_str(self) -> String {
        format!("P{:04}", self as u16)
    }

    pub fn explanation(self) -> &'static str {
        match self {
            Code::BoundedInCovariance => {
                "A deterministic bounded systematic cannot be added to a statistical covariance matrix. Declare it in a separate `bounded` clause or explicitly introduce a prior with `nuisance ... assuming ...`."
            }
            Code::NuisanceDoubleCounted => {
                "A shared nuisance parameter is already included in the referenced covariance artifact's `includes` list."
            }
            Code::PredictionWithoutLineage => {
                "A theoretical `prediction` entry must declare `derived from` provenance so shared components are traceable."
            }
            Code::OntologyInMeasurement => {
                "Empirical `measurement` declarations cannot require or encode model-level `PhysicalOntology` assumptions; use `inference` with `conditioned on` instead."
            }
            Code::MethodGoalMismatch => {
                "The declared verification method does not accept this obligation's goal shape."
            }
            _ => {
                "See `docs/vocabulary.md` and `docs/architecture.md` for Plumb syntax and typing rules."
            }
        }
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
}

pub fn render(diag: &Diagnostic, files: &[SourceFile]) -> String {
    let sev = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let mut out = format!("{}[{}]: {}\n", sev, diag.code.as_str(), diag.message);
    if let Some(file) = files.iter().find(|f| f.id == diag.primary.span.file) {
        let (line, col) = file.line_col(diag.primary.span.start);
        out.push_str(&format!("  --> {}:{}:{}\n", file.name, line, col));
        let line_str = file.line_text(line);
        let width = diag
            .primary
            .span
            .end
            .saturating_sub(diag.primary.span.start)
            .max(1) as usize;
        out.push_str("   |\n");
        out.push_str(&format!("{:>2} | {}\n", line, line_str));
        out.push_str(&format!(
            "   | {}{} {}\n",
            " ".repeat(col.saturating_sub(1) as usize),
            "^".repeat(width),
            diag.primary.text
        ));
    }
    for h in &diag.help {
        out.push_str(&format!("   = help: {h}\n"));
    }
    if let Some(ref fix) = diag.fix {
        out.push_str(&format!("   = fix: `{}`\n", fix.replacement));
    }
    out
}
