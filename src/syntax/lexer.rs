use crate::syntax::diag::Diagnostic;
use crate::syntax::span::{SourceFile, Span};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kw {
    Import,
    Assumption,
    Artifact,
    Table,
    Nuisance,
    Measurement,
    Inference,
    Prediction,
    Theory,
    Bridge,
    Condition,
    Def,
    Claim,
    Compare,
    Scope,
    Sha256,
    Axes,
    Rows,
    Includes,
    Value,
    Noise,
    Transform,
    Shared,
    Bounded,
    Select,
    Conditioned,
    Derived,
    Assuming,
    Param,
    Grants,
    At,
    Witness,
    Accept,
    Expect,
    Obligation,
    Open,
    Requires,
    Valid,
    Along,
    Forall,
    Exists,
    In,
    As,
    And,
    Or,
    Not,
    By,
    Under,
    Invariant,
    Supports,
    Conflicts,
}

impl Kw {
    pub const ALL: &'static [Kw] = &[
        Kw::Import,
        Kw::Assumption,
        Kw::Artifact,
        Kw::Table,
        Kw::Nuisance,
        Kw::Measurement,
        Kw::Inference,
        Kw::Prediction,
        Kw::Theory,
        Kw::Bridge,
        Kw::Condition,
        Kw::Def,
        Kw::Claim,
        Kw::Compare,
        Kw::Scope,
        Kw::Sha256,
        Kw::Axes,
        Kw::Rows,
        Kw::Includes,
        Kw::Value,
        Kw::Noise,
        Kw::Transform,
        Kw::Shared,
        Kw::Bounded,
        Kw::Select,
        Kw::Conditioned,
        Kw::Derived,
        Kw::Assuming,
        Kw::Param,
        Kw::Grants,
        Kw::At,
        Kw::Witness,
        Kw::Accept,
        Kw::Expect,
        Kw::Obligation,
        Kw::Open,
        Kw::Requires,
        Kw::Valid,
        Kw::Along,
        Kw::Forall,
        Kw::Exists,
        Kw::In,
        Kw::As,
        Kw::And,
        Kw::Or,
        Kw::Not,
        Kw::By,
        Kw::Under,
        Kw::Invariant,
        Kw::Supports,
        Kw::Conflicts,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Kw::Import => "import",
            Kw::Assumption => "assumption",
            Kw::Artifact => "artifact",
            Kw::Table => "table",
            Kw::Nuisance => "nuisance",
            Kw::Measurement => "measurement",
            Kw::Inference => "inference",
            Kw::Prediction => "prediction",
            Kw::Theory => "theory",
            Kw::Bridge => "bridge",
            Kw::Condition => "condition",
            Kw::Def => "def",
            Kw::Claim => "claim",
            Kw::Compare => "compare",
            Kw::Scope => "scope",
            Kw::Sha256 => "sha256",
            Kw::Axes => "axes",
            Kw::Rows => "rows",
            Kw::Includes => "includes",
            Kw::Value => "value",
            Kw::Noise => "noise",
            Kw::Transform => "transform",
            Kw::Shared => "shared",
            Kw::Bounded => "bounded",
            Kw::Select => "select",
            Kw::Conditioned => "conditioned",
            Kw::Derived => "derived",
            Kw::Assuming => "assuming",
            Kw::Param => "param",
            Kw::Grants => "grants",
            Kw::At => "at",
            Kw::Witness => "witness",
            Kw::Accept => "accept",
            Kw::Expect => "expect",
            Kw::Obligation => "obligation",
            Kw::Open => "open",
            Kw::Requires => "requires",
            Kw::Valid => "valid",
            Kw::Along => "along",
            Kw::Forall => "forall",
            Kw::Exists => "exists",
            Kw::In => "in",
            Kw::As => "as",
            Kw::And => "and",
            Kw::Or => "or",
            Kw::Not => "not",
            Kw::By => "by",
            Kw::Under => "under",
            Kw::Invariant => "invariant",
            Kw::Supports => "supports",
            Kw::Conflicts => "conflicts",
        }
    }

    pub fn from_word(s: &str) -> Option<Kw> {
        Kw::ALL.iter().copied().find(|k| k.as_str() == s)
    }

    pub fn starts_item(self) -> bool {
        matches!(
            self,
            Kw::Import
                | Kw::Assumption
                | Kw::Artifact
                | Kw::Table
                | Kw::Nuisance
                | Kw::Measurement
                | Kw::Inference
                | Kw::Prediction
                | Kw::Theory
                | Kw::Bridge
                | Kw::Condition
                | Kw::Def
                | Kw::Claim
                | Kw::Compare
                | Kw::Scope
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TokenKind {
    Ident,
    Number,
    Str,
    Kw(Kw),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Dot,
    Colon,
    Question,
    Pipe,
    Tilde,
    ColonEq,
    FatArrow,
    Arrow,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Unknown,
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub newline_before: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lexed {
    pub tokens: Vec<Token>,
    pub comments: Vec<Span>,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn lex(file: &SourceFile) -> Lexed {
    Lexed {
        tokens: vec![Token {
            kind: TokenKind::Eof,
            span: Span::new(file.id, file.text.len() as u32, file.text.len() as u32),
            newline_before: false,
        }],
        comments: Vec::new(),
        diagnostics: Vec::new(),
    }
}
