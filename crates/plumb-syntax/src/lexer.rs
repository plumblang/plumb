use crate::diag::{Code, Diagnostic};
use crate::span::{SourceFile, Span};
use serde::{Deserialize, Serialize};

/// Exact identifier letters and their case-sensitive editor shortcuts.
pub const MATH_LETTERS: &[(&str, char)] = &[
    ("alpha", 'α'),
    ("beta", 'β'),
    ("gamma", 'γ'),
    ("delta", 'δ'),
    ("epsilon", 'ε'),
    ("zeta", 'ζ'),
    ("eta", 'η'),
    ("theta", 'θ'),
    ("iota", 'ι'),
    ("kappa", 'κ'),
    ("lambda", 'λ'),
    ("mu", 'μ'),
    ("nu", 'ν'),
    ("xi", 'ξ'),
    ("pi", 'π'),
    ("rho", 'ρ'),
    ("sigma", 'σ'),
    ("tau", 'τ'),
    ("upsilon", 'υ'),
    ("phi", 'φ'),
    ("chi", 'χ'),
    ("psi", 'ψ'),
    ("omega", 'ω'),
    ("Gamma", 'Γ'),
    ("Delta", 'Δ'),
    ("Theta", 'Θ'),
    ("Lambda", 'Λ'),
    ("Xi", 'Ξ'),
    ("Pi", 'Π'),
    ("Sigma", 'Σ'),
    ("Phi", 'Φ'),
    ("Psi", 'Ψ'),
    ("Omega", 'Ω'),
];

fn is_word_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric()
        || ch == '_'
        || (!ch.is_ascii() && MATH_LETTERS.iter().any(|&(_, letter)| ch == letter))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kw {
    Import,
    Assumption,
    Assumptions,
    Catalogue,
    Release,
    Artifact,
    Table,
    Nuisance,
    Convention,
    Measurement,
    Inference,
    Prediction,
    Theory,
    Audit,
    Against,
    Condition,
    Def,
    Claim,
    Compare,
    Scope,
    Role,
    Roles,
    Fit,
    Correlated,
    Rule,
    Extends,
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
    Supersedes,
    Assuming,
    Assume,
    Predict,
    Grants,
    At,
    Witness,
    Accept,
    Expect,
    Check,
    Open,
    Requires,
    Valid,
    Along,
    Forall,
    Exists,
    Let,
    If,
    Then,
    Else,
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
        Kw::Assumptions,
        Kw::Catalogue,
        Kw::Release,
        Kw::Artifact,
        Kw::Table,
        Kw::Nuisance,
        Kw::Convention,
        Kw::Measurement,
        Kw::Inference,
        Kw::Prediction,
        Kw::Theory,
        Kw::Audit,
        Kw::Against,
        Kw::Condition,
        Kw::Def,
        Kw::Claim,
        Kw::Compare,
        Kw::Scope,
        Kw::Role,
        Kw::Roles,
        Kw::Fit,
        Kw::Correlated,
        Kw::Rule,
        Kw::Extends,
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
        Kw::Supersedes,
        Kw::Assuming,
        Kw::Assume,
        Kw::Predict,
        Kw::Grants,
        Kw::At,
        Kw::Witness,
        Kw::Accept,
        Kw::Expect,
        Kw::Check,
        Kw::Open,
        Kw::Requires,
        Kw::Valid,
        Kw::Along,
        Kw::Forall,
        Kw::Exists,
        Kw::Let,
        Kw::If,
        Kw::Then,
        Kw::Else,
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
            Kw::Assumptions => "assumptions",
            Kw::Catalogue => "catalogue",
            Kw::Release => "release",
            Kw::Artifact => "artifact",
            Kw::Table => "table",
            Kw::Nuisance => "nuisance",
            Kw::Convention => "convention",
            Kw::Measurement => "measurement",
            Kw::Inference => "inference",
            Kw::Prediction => "prediction",
            Kw::Theory => "theory",
            Kw::Audit => "audit",
            Kw::Against => "against",
            Kw::Condition => "condition",
            Kw::Def => "def",
            Kw::Claim => "claim",
            Kw::Compare => "compare",
            Kw::Scope => "scope",
            Kw::Role => "role",
            Kw::Roles => "roles",
            Kw::Fit => "fit",
            Kw::Correlated => "correlated",
            Kw::Rule => "rule",
            Kw::Extends => "extends",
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
            Kw::Supersedes => "supersedes",
            Kw::Assuming => "assuming",
            Kw::Assume => "assume",
            Kw::Predict => "predict",
            Kw::Grants => "grants",
            Kw::At => "at",
            Kw::Witness => "witness",
            Kw::Accept => "accept",
            Kw::Expect => "expect",
            Kw::Check => "check",
            Kw::Open => "open",
            Kw::Requires => "requires",
            Kw::Valid => "valid",
            Kw::Along => "along",
            Kw::Forall => "forall",
            Kw::Exists => "exists",
            Kw::Let => "let",
            Kw::If => "if",
            Kw::Then => "then",
            Kw::Else => "else",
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
                | Kw::Assumptions
                | Kw::Catalogue
                | Kw::Release
                | Kw::Artifact
                | Kw::Table
                | Kw::Nuisance
                | Kw::Convention
                | Kw::Bounded
                | Kw::Measurement
                | Kw::Inference
                | Kw::Prediction
                | Kw::Theory
                | Kw::Audit
                | Kw::Condition
                | Kw::Def
                | Kw::Claim
                | Kw::Compare
                | Kw::Scope
                | Kw::Role
                | Kw::Roles
                | Kw::Fit
                | Kw::Correlated
                | Kw::Rule
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TokenKind {
    Ident,
    Number,
    Str,
    Hole,
    Kw(Kw),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Dot,
    Colon,
    Pipe,
    Tilde,
    Prime,
    Eq,
    PlusMinus,
    LBrace,
    RBrace,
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
    let mut lexer = Lexer {
        file,
        offset: 0,
        newline_before: false,
        result: Lexed {
            tokens: Vec::new(),
            comments: Vec::new(),
            diagnostics: Vec::new(),
        },
    };
    lexer.run();
    lexer
        .result
        .diagnostics
        .sort_by_key(|diag| diag.primary.span.start);
    lexer.result
}

struct Lexer<'a> {
    file: &'a SourceFile,
    offset: usize,
    newline_before: bool,
    result: Lexed,
}

impl Lexer<'_> {
    fn run(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            let start = self.offset;
            if matches!(ch, ' ' | '\t' | '\r' | '\n') {
                self.newline_before |= matches!(ch, '\n' | '\r');
                self.offset += ch.len_utf8();
                continue;
            }
            if self.rest().starts_with("--") {
                self.offset += self.rest().find(['\r', '\n']).unwrap_or(self.rest().len());
                let span = self.span(start, self.offset);
                self.result.comments.push(span);
                continue;
            }

            let kind = match ch {
                '0'..='9' => self.number(),
                _ if is_word_char(ch) => self.word(),
                '"' => self.string(),
                _ => self.punctuation(ch),
            };
            self.push(kind, start);
        }
        self.push(TokenKind::Eof, self.offset);
    }

    fn rest(&self) -> &str {
        &self.file.text[self.offset..]
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.file.id, start as u32, end as u32)
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.result.tokens.push(Token {
            kind,
            span: self.span(start, self.offset),
            newline_before: std::mem::take(&mut self.newline_before),
        });
    }

    fn word(&mut self) -> TokenKind {
        let start = self.offset;
        let rest = self.rest();
        let len = rest.find(|ch| !is_word_char(ch)).unwrap_or(rest.len());
        self.offset += len;
        let word = &self.file.text[start..self.offset];
        if word.is_ascii() {
            return Kw::from_word(word).map_or(TokenKind::Ident, TokenKind::Kw);
        }
        // Consume a mixed spelling as one error, never a keyword or unit prefix.
        if word
            .split('_')
            .any(|part| !part.is_ascii() && !part.chars().skip(1).all(|ch| ch.is_ascii_digit()))
        {
            let help = if word.starts_with('μ') {
                "use `u` for the micro prefix in units such as `um`. For a subscript write `μ_m`, or multiply with `*`"
            } else {
                "separate a Greek letter from other letters with `_` (as in `Ω_m`), or multiply with `*`"
            };
            self.result.diagnostics.push(Diagnostic::syntax_error(
                Code::UnexpectedChar,
                self.span(start, self.offset),
                format!("invalid mathematical identifier `{word}`"),
                help,
            ));
            return TokenKind::Unknown;
        }
        TokenKind::Ident
    }

    fn digits(&mut self) {
        self.offset += self.rest().bytes().take_while(u8::is_ascii_digit).count();
    }

    fn number(&mut self) -> TokenKind {
        self.digits();
        if matches!(self.rest().as_bytes(), [b'.', digit, ..] if digit.is_ascii_digit()) {
            self.offset += 1;
            self.digits();
        }
        if let [b'e' | b'E', rest @ ..] = self.rest().as_bytes() {
            let signed = matches!(rest.first(), Some(b'+' | b'-'));
            let prefix = 1 + usize::from(signed);
            let next = self.rest().as_bytes().get(prefix).copied();
            if next.is_some_and(|b| b.is_ascii_digit()) {
                self.offset += prefix;
                self.digits();
            } else if signed || !self.rest()[prefix..].starts_with(is_word_char) {
                // An identifier such as eV can touch the number.
                let span = self.span(self.offset, self.offset + prefix);
                self.result.diagnostics.push(Diagnostic::syntax_error(
                    Code::MalformedNumber,
                    span,
                    "decimal exponent is missing digits",
                    "write at least one digit after the exponent marker and optional sign",
                ));
            }
        }
        TokenKind::Number
    }

    fn string(&mut self) -> TokenKind {
        let start = self.offset;
        self.offset += 1;
        while let Some(ch) = self.rest().chars().next() {
            match ch {
                '\r' | '\n' => break,
                '"' => {
                    self.offset += 1;
                    return TokenKind::Str;
                }
                '\\' => {
                    let escape_start = self.offset;
                    self.offset += 1;
                    match self.rest().chars().next() {
                        None | Some('\r' | '\n') => break,
                        Some('"' | '\\' | 'n' | 't') => self.offset += 1,
                        Some(unknown) => {
                            self.offset += unknown.len_utf8();
                            let span = self.span(escape_start, self.offset);
                            self.result.diagnostics.push(Diagnostic::syntax_error(
                                Code::UnexpectedChar,
                                span,
                                format!("unknown string escape `\\{unknown}`"),
                                r#"valid escapes are \", \\, \n, and \t"#,
                            ));
                        }
                    }
                }
                _ => self.offset += ch.len_utf8(),
            }
        }
        let span = self.span(start, self.offset);
        self.result.diagnostics.push(Diagnostic::syntax_error(
            Code::UnterminatedString,
            span,
            "unterminated string",
            "close the string with a double quote on this line",
        ));
        TokenKind::Str
    }

    fn punctuation(&mut self, ch: char) -> TokenKind {
        use self::Kw::{Exists, Forall, In};
        use TokenKind::*;
        let start = self.offset;
        if let Some((_, kind)) = [
            ("+-", PlusMinus),
            ("=>", FatArrow),
            ("->", Arrow),
            ("==", EqEq),
            ("!=", NotEq),
            ("<=", Le),
            (">=", Ge),
        ]
        .into_iter()
        .find(|(spelling, _)| self.rest().starts_with(spelling))
        {
            self.offset += 2;
            return kind;
        }

        self.offset += ch.len_utf8();
        match ch {
            '=' => Eq,
            '{' => LBrace,
            '}' => RBrace,
            '(' => LParen,
            ')' => RParen,
            '[' => LBracket,
            ']' => RBracket,
            ',' => Comma,
            '.' => Dot,
            ':' => Colon,
            '|' => Pipe,
            '~' => Tilde,
            '?' => Hole,
            '\'' => Prime,
            '+' => Plus,
            '-' => Minus,
            '*' => Star,
            '/' => Slash,
            '^' => Caret,
            '<' => Lt,
            '>' => Gt,
            '≤' => Le,
            '≥' => Ge,
            '≠' => NotEq,
            '→' => Arrow,
            '⇒' => FatArrow,
            '∀' => Kw(Forall),
            '∃' => Kw(Exists),
            '∈' => Kw(In),
            '∞' => Ident,
            _ => {
                let span = self.span(start, self.offset);
                let help = match ch {
                    'Ω' => "use Greek `Ω` (U+03A9) for a variable or `Ohm` for the unit",
                    'µ' => "use Greek `μ` (U+03BC) for a variable or `u` in a unit such as `um`",
                    '\\' => {
                        "accept a backslash completion in the editor or type the letter directly"
                    }
                    _ if !ch.is_ascii() || ch.is_control() => {
                        "use ASCII or a listed Greek letter such as `α`, `θ` or `ρ` (see `plumb doc language`). Use ordinary spaces or tabs between tokens"
                    }
                    _ => "remove the character or replace it with Plumb punctuation",
                };
                self.result.diagnostics.push(Diagnostic::syntax_error(
                    Code::UnexpectedChar,
                    span,
                    format!("unexpected character {ch:?} (U+{:04X})", ch as u32),
                    help,
                ));
                Unknown
            }
        }
    }
}
