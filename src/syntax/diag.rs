use crate::syntax::span::{SourceFile, Span};
use serde::{Deserialize, Serialize};
use std::fmt::Write;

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

impl Diagnostic {
    pub(crate) fn syntax_error(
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
        }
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
    let _ = writeln!(out, "{line:>gutter$} | {line_text}");
    let prefix = line_text
        .chars()
        .take(col.saturating_sub(1) as usize)
        .map(|ch| if ch == '\t' { '\t' } else { ' ' })
        .collect::<String>();
    let end = if end_line == line {
        end_col as usize - 1
    } else {
        line_text.chars().count()
    };
    let marks = mark
        .to_string()
        .repeat(end.saturating_sub(prefix.len()).max(1));
    let _ = write!(out, "{:gutter$} | {prefix}{marks}", "");
    if !label.text.is_empty() {
        let _ = write!(out, " {}", label.text);
    }
    out.push('\n');
}
