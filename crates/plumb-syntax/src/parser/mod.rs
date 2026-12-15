mod format;
mod layout;
mod sexpr;
mod study;

pub use format::format;
pub use format::{
    bindings_text, coordinates_text, expr_text, goal_text, input_bound_text, prop_text, quoted,
    replacement_budget_text, select_spelling, type_text,
};
pub use sexpr::{dump, dump_binding, dump_expr, dump_stage};
pub(crate) use sexpr::{dump_coordinates, dump_item, dump_ode, dump_open, dump_provenance_file};
pub(crate) use sexpr::{dump_replacement_budget, fit_header, sexpr};

use crate::ast::*;
use crate::diag::{Code, Diagnostic, Fix, Label};
use crate::ir::BASE_UNITS;
use crate::lexer::{Kw, Lexed, Token, TokenKind, lex};
use crate::span::{SourceFile, Span, Spanned};
use plumb_domain::AssumptionKind;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parse {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
}

fn follows_number(word: &str) -> bool {
    matches!(
        word,
        "after"
            | "param"
            | "override"
            | "relax"
            | "include"
            | "where"
            | "when"
            | "from"
            | "fixed"
            | "discharges"
            | "within"
            | "approx"
            | "residual"
            | "on"
    )
}

pub(crate) fn valid_unit_symbol(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !matches!(name.as_bytes(), [b'e' | b'E', b'0'..=b'9', ..])
        && Kw::from_word(name).is_none()
        && !follows_number(name)
        && !crate::resolve::is_prelude_symbol(name)
        && !matches!(
            name,
            "e" | "E"
                | "unit"
                | "units"
                | "Dimensionless"
                | "Scalar"
                | "Vector"
                | "Axes"
                | "Table"
                | "CSV"
                | "FITS"
                | "Matrix"
                | "Function"
                | "Theory"
        )
}

/// Only the selected standard library can extend the vocabulary used for disambiguation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitSymbols(Arc<BTreeSet<String>>);

impl Default for UnitSymbols {
    fn default() -> Self {
        static SYMBOLS: OnceLock<UnitSymbols> = OnceLock::new();
        SYMBOLS
            .get_or_init(|| {
                let base = Self(Arc::new(
                    BASE_UNITS
                        .iter()
                        .map(|u| u.0)
                        .chain(["1"])
                        .map(str::to_owned)
                        .collect(),
                ));
                base.extended(&crate::resolve::embedded_core_source())
            })
            .clone()
    }
}

impl UnitSymbols {
    pub fn for_core(core: Option<&SourceFile>) -> Self {
        let embedded = Self::default();
        match core {
            Some(file) if file.text != crate::resolve::embedded_core_text() => {
                let extended = embedded.extended(file);
                if extended == embedded {
                    embedded
                } else {
                    extended
                }
            }
            _ => embedded,
        }
    }

    fn extended(&self, core: &SourceFile) -> Self {
        // The prefix symbol "name": is independent of every scale. Bootstrap just this
        // parse with those tokens, then export only actual unit declarations.
        let mut candidates = self.clone();
        let lexed = lex(core);
        for prefix in lexed.tokens.windows(3) {
            if prefix[0].kind == TokenKind::Ident
                && prefix[1].kind == TokenKind::Str
                && prefix[2].kind == TokenKind::Colon
            {
                Arc::make_mut(&mut candidates.0).insert(core.slice(prefix[0].span).to_owned());
            }
        }
        let mut symbols = self.clone();
        for item in parse_module(Parser::new(core, &candidates)).module.items {
            if let ItemKind::Unit {
                symbol,
                signature: Some(_),
                ..
            } = item.kind
                && valid_unit_symbol(&symbol.text)
            {
                Arc::make_mut(&mut symbols.0).insert(symbol.text);
            }
        }
        symbols
    }

    pub fn from_units(units: &crate::ir::Units) -> Self {
        Self(Arc::new(
            units.keys().cloned().chain(["1".into()]).collect(),
        ))
    }

    pub fn is_embedded(&self) -> bool {
        Arc::ptr_eq(&self.0, &Self::default().0)
    }

    pub fn contains(&self, symbol: &str) -> bool {
        self.0.contains(symbol)
    }

    pub fn parse(&self, file: &SourceFile) -> Parse {
        let mut parser = Parser::new(file, self);
        if !self.is_embedded() {
            parser.unit_uses = Some(BTreeMap::new());
        }
        parse_module(parser)
    }

    pub fn parse_expr(&self, file: &SourceFile) -> (Expr, Vec<Diagnostic>) {
        expression(Parser::new(file, self), false)
    }

    pub fn parse_complete_expr(&self, file: &SourceFile) -> (Expr, Vec<Diagnostic>) {
        expression(Parser::new(file, self), true)
    }
}

pub fn parse(file: &SourceFile) -> Parse {
    UnitSymbols::default().parse(file)
}

fn parse_module(mut parser: Parser<'_>) -> Parse {
    let mut imports = Vec::new();
    let mut items = Vec::new();
    let study = parser
        .eat_word("study")
        .and_then(|start| match parser.study(start) {
            Ok(study) => Some(Box::new(study)),
            Err(error) => {
                items.push(parser.recover(start, *error));
                None
            }
        });
    while let Some(start) = parser.eat_kw(Kw::Import) {
        match parser.import(start) {
            Ok(import) if parser.at_item_boundary() => imports.push(import),
            Ok(_) => {
                let error = parser.expected_item();
                items.push(parser.recover(start, *error));
            }
            Err(error) => items.push(parser.recover(start, *error)),
        }
    }
    let mut groups = Vec::new();
    while !parser.at(TokenKind::Eof) {
        let start = parser.current().span;
        let mut children = Vec::new();
        let parsed = if matches!(
            parser.current().kind,
            TokenKind::Kw(Kw::Roles | Kw::Assumptions)
        ) {
            parser.group(&mut children)
        } else if parser.at_unit_group() {
            parser.unit_group(&mut children)
        } else {
            parser.item(&mut children).map(|kind| {
                children.insert(
                    0,
                    Item {
                        kind,
                        span: parser.through(start),
                    },
                );
                None
            })
        };
        match parsed {
            Ok(group) if parser.at_item_boundary() => {
                if let Some(header) = group {
                    groups.push(DeclarationGroup {
                        header,
                        span: parser.through(start),
                        first: items.len(),
                        count: children.len(),
                    });
                }
                items.extend(children);
            }
            Ok(_) => {
                let error = parser.expected_item();
                items.push(parser.recover(start, *error));
            }
            Err(error) => items.push(parser.recover(start, *error)),
        }
    }
    let diagnostics = parser.finish_diagnostics();
    Parse {
        module: Module {
            study,
            groups,
            imports,
            items,
            comments: parser.lexed.comments,
            unit_uses: parser.unit_uses.unwrap_or_default().into_values().collect(),
            holes: parser.holes,
        },
        diagnostics,
    }
}

pub fn parse_expr(file: &SourceFile) -> (Expr, Vec<Diagnostic>) {
    UnitSymbols::default().parse_expr(file)
}

fn expression(mut parser: Parser<'_>, complete: bool) -> (Expr, Vec<Diagnostic>) {
    let expr = parser.expr().and_then(|expr| {
        parser.expect(TokenKind::Eof, "the end of the expression")?;
        Ok(expr)
    });
    let expr = match expr {
        Ok(expr) => expr,
        Err(error) => {
            let span = error.primary.span;
            parser.errors.push(*error);
            Expr {
                kind: ExprKind::Error,
                span,
            }
        }
    };
    if complete {
        for &span in &parser.holes {
            parser
                .errors
                .push(Diagnostic::hole(span, Default::default()));
        }
    }
    (expr, parser.finish_diagnostics())
}

type Parsed<T> = Result<T, Box<Diagnostic>>;

struct Parser<'a> {
    file: &'a SourceFile,
    units: &'a UnitSymbols,
    unit_uses: Option<BTreeMap<&'a str, Ident>>,
    lexed: Lexed,
    errors: Vec<Diagnostic>,
    holes: Vec<Span>,
    cursor: usize,
    nesting: usize,
    reading_sigma: bool,
    reading_scope_cut: bool,
}

impl<'a> Parser<'a> {
    fn new(file: &'a SourceFile, units: &'a UnitSymbols) -> Self {
        Self {
            file,
            units,
            unit_uses: None,
            lexed: lex(file),
            errors: Vec::new(),
            holes: Vec::new(),
            cursor: 0,
            nesting: 0,
            reading_sigma: false,
            reading_scope_cut: false,
        }
    }

    fn current(&self) -> &Token {
        &self.lexed.tokens[self.cursor]
    }

    fn next(&self) -> &Token {
        self.lexed
            .tokens
            .get(self.cursor + 1)
            .unwrap_or(self.current())
    }

    fn advance(&mut self) -> Span {
        let span = self.current().span;
        if !self.at(TokenKind::Eof) {
            self.cursor += 1;
        }
        span
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.current().kind == kind
    }

    fn eat(&mut self, kind: TokenKind) -> Option<Span> {
        self.at(kind).then(|| self.advance())
    }

    fn eat_kw(&mut self, kw: Kw) -> Option<Span> {
        self.eat(TokenKind::Kw(kw))
    }

    fn through(&self, start: Span) -> Span {
        let end = self
            .cursor
            .checked_sub(1)
            .map(|i| self.lexed.tokens[i].span);
        Span::new(
            start.file,
            start.start,
            end.map_or(start.end, |end| end.end.max(start.end)),
        )
    }

    fn expect(&mut self, kind: TokenKind, spelling: &str) -> Parsed<Span> {
        self.eat(kind).ok_or_else(|| self.expected(spelling))
    }

    fn expect_kw(&mut self, kw: Kw) -> Parsed<Span> {
        self.expect(TokenKind::Kw(kw), &format!("`{}`", kw.as_str()))
    }

    fn at_word(&self, word: &str) -> bool {
        self.at(TokenKind::Ident) && self.file.slice(self.current().span) == word
    }

    fn eat_word(&mut self, word: &str) -> Option<Span> {
        self.at_word(word).then(|| self.advance())
    }

    fn expect_word(&mut self, word: &str) -> Parsed<Span> {
        self.eat_word(word)
            .ok_or_else(|| self.expected(&format!("`{word}`")))
    }

    fn describe_current(&self) -> String {
        if self.at(TokenKind::Eof) {
            "end of input".into()
        } else {
            format!("`{}`", self.file.slice(self.current().span).escape_debug())
        }
    }

    fn error(
        &self,
        code: Code,
        message: impl Into<String>,
        help: impl Into<String>,
    ) -> Box<Diagnostic> {
        Box::new(Diagnostic::syntax_error(
            code,
            self.current().span,
            message,
            help,
        ))
    }

    fn expected(&self, spelling: &str) -> Box<Diagnostic> {
        self.error(
            Code::UnexpectedToken,
            format!("expected {spelling}, found {}", self.describe_current()),
            format!("write {spelling} here"),
        )
    }

    fn close(&mut self, kind: TokenKind, spelling: &str, opener: Span) -> Parsed<Span> {
        self.eat(kind)
            .ok_or_else(|| self.unclosed(spelling, opener))
    }

    fn unclosed(&self, spelling: &str, opener: Span) -> Box<Diagnostic> {
        let mut error = Box::new(Diagnostic::syntax_error(
            Code::UnclosedDelimiter,
            opener,
            format!(
                "unclosed delimiter: expected closing {spelling}, found {}",
                self.describe_current()
            ),
            format!("close the delimiter with {spelling}"),
        ));
        error.primary.text = format!("opened here; missing closing {spelling}");
        error.secondary.push(Label {
            span: self.current().span,
            text: format!("found {} here", self.describe_current()),
        });
        error
    }

    fn starts_item(&self) -> bool {
        matches!(self.current().kind, TokenKind::Kw(kw) if kw.starts_item())
            || self.at_word("mixin")
            || self.at_benchmark()
            || self.at_unit()
            || self.at_unit_group()
    }

    fn at_benchmark(&self) -> bool {
        self.at_word("benchmark") && self.next().kind == TokenKind::Ident
    }

    fn at_unit(&self) -> bool {
        self.at_word("unit") && self.next().kind == TokenKind::Ident
    }

    fn at_unit_group(&self) -> bool {
        self.at_word("units") && self.next().kind == TokenKind::LBrace
    }

    fn unit_entry(&mut self) -> Parsed<ItemKind> {
        let symbol = self.ident()?;
        let signature = if self.at(TokenKind::Str) && self.next().kind == TokenKind::Colon {
            let name = self.string()?;
            self.advance();
            let head = self.unit_or_ident()?;
            let dimension = self.unit(head, None)?;
            Some(UnitSignature { name, dimension })
        } else {
            None
        };
        let scale = self.eat(TokenKind::Eq).map(|_| self.expr()).transpose()?;
        let authority = self.string()?;
        Ok(ItemKind::Unit {
            symbol,
            signature,
            scale,
            authority,
        })
    }

    fn unit_group(&mut self, items: &mut Vec<Item>) -> Parsed<Option<String>> {
        self.expect_word("units")?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let start = self.current().span;
            let kind = self.unit_entry()?;
            items.push(Item {
                kind,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(Some("units".into()))
    }

    fn at_item_boundary(&self) -> bool {
        self.at(TokenKind::Eof) || self.starts_item()
    }

    fn expected_item(&self) -> Box<Diagnostic> {
        self.error(
            Code::ExpectedItem,
            format!("expected a declaration, found {}", self.describe_current()),
            "start an item with a declaration keyword such as `def`, `claim`, or `compare`",
        )
    }

    fn recover(&mut self, start: Span, error: Diagnostic) -> Item {
        self.errors.push(error);
        if self.current().span == start {
            self.advance();
        }
        while !self.at(TokenKind::Eof) && !(self.current().newline_before && self.starts_item()) {
            self.advance();
        }
        Item {
            kind: ItemKind::Error,
            span: self.through(start),
        }
    }

    fn finish_diagnostics(&mut self) -> Vec<Diagnostic> {
        let mut diagnostics = std::mem::take(&mut self.lexed.diagnostics);
        let lexical_count = diagnostics.len();
        for error in self.errors.drain(..) {
            let same_start = &diagnostics[..lexical_count];
            let start = error.primary.span.start;
            let at = same_start.partition_point(|diag| diag.primary.span.start < start);
            let already_reported = same_start[at..]
                .iter()
                .take_while(|diag| diag.primary.span.start == start)
                .any(|diag| {
                    diag == &error
                        || (diag.primary.span == error.primary.span
                            && matches!(error.code, Code::UnexpectedToken | Code::ExpectedItem))
                });
            if !already_reported {
                diagnostics.push(error);
            }
        }
        diagnostics.sort_by_key(|diag| diag.primary.span.start);
        diagnostics
    }

    fn lexical_error_at(&self, offset: u32, code: Code) -> Option<Box<Diagnostic>> {
        let at = self
            .lexed
            .diagnostics
            .partition_point(|diag| diag.primary.span.start < offset);
        self.lexed.diagnostics[at..]
            .iter()
            .take_while(|diag| diag.primary.span.start == offset)
            .find(|diag| diag.code == code)
            .cloned()
            .map(Box::new)
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.nesting == 64 {
            return Err(self.error(
                Code::UnexpectedToken,
                "syntax nesting limit exceeded",
                "split this expression or proposition into named definitions",
            ));
        }
        self.nesting += 1;
        let result = parse(self);
        self.nesting -= 1;
        result
    }

    fn ident(&mut self) -> Parsed<Ident> {
        match self.current().kind {
            TokenKind::Ident => Ok(self.word()),
            TokenKind::Kw(kw) if !(kw.starts_item() && self.current().newline_before) => Err(self
                .error(
                    Code::ReservedWord,
                    format!("`{}` is reserved", kw.as_str()),
                    "choose a name that is not a Plumb keyword",
                )),
            _ => Err(self.expected("an identifier")),
        }
    }

    fn word(&mut self) -> Ident {
        let kind = self.current().kind;
        let span = self.advance();
        let text = match kind {
            TokenKind::Kw(kw) => kw.as_str(),
            _ => match self.file.slice(span) {
                "∞" => "inf",
                text => text,
            },
        };
        Ident {
            text: text.into(),
            span,
        }
    }

    fn path(&mut self) -> Parsed<Path> {
        let head = self.ident()?;
        self.path_tail(head)
    }

    fn ascii_path(&mut self) -> Parsed<Path> {
        let path = self.path()?;
        for segment in &path.segments {
            if !self.file.slice(segment.span).is_ascii() {
                return Err(Box::new(Diagnostic::syntax_error(
                    Code::UnexpectedChar,
                    segment.span,
                    "module and external theorem paths require ASCII names",
                    "use ASCII letters, digits and underscores in each path segment. A selected Plumb name or alias can use Greek letters",
                )));
            }
        }
        Ok(path)
    }

    fn path_tail(&mut self, head: Ident) -> Parsed<Path> {
        let mut span = head.span;
        let mut segments = vec![head];
        while self.eat(TokenKind::Dot).is_some() {
            if !matches!(self.current().kind, TokenKind::Ident | TokenKind::Kw(_)) {
                return Err(self.expected("a path segment after `.`"));
            }
            let word = self.word();
            span = span.merge(word.span);
            segments.push(word);
        }
        Ok(Path {
            declaration: false,
            segments,
            span,
        })
    }

    fn list<T>(&mut self, mut element: impl FnMut(&mut Self) -> Parsed<T>) -> Parsed<Vec<T>> {
        let mut elements = vec![element(self)?];
        while self.eat(TokenKind::Comma).is_some() {
            elements.push(element(self)?);
        }
        Ok(elements)
    }

    fn string(&mut self) -> Parsed<StrLit> {
        let span = self.expect(TokenKind::Str, "a string")?;
        let at = self
            .lexed
            .diagnostics
            .partition_point(|diag| diag.primary.span.start < span.start);
        if let Some(error) = self.lexed.diagnostics.get(at)
            && error.primary.span.start < span.end
        {
            return Err(Box::new(error.clone()));
        }

        let mut chars = self.file.slice(span).chars().skip(1);
        let mut value = String::new();
        while let Some(ch) = chars.next() {
            match ch {
                '"' => return Ok(StrLit { value, span }),
                '\\' => match chars.next() {
                    Some('n') => value.push('\n'),
                    Some('t') => value.push('\t'),
                    Some(escaped) => value.push(escaped),
                    None => break,
                },
                _ => value.push(ch),
            }
        }
        Err(self.expected("a closing double quote"))
    }

    fn integer_text(&mut self) -> Parsed<(Span, &'a str)> {
        let span = self.current().span;
        let text = self.file.slice(span);
        if !self.at(TokenKind::Number) || !text.bytes().all(|b| b.is_ascii_digit()) {
            return Err(self.expected("an integer"));
        }
        if let Some(error) = self.lexical_error_at(span.end, Code::MalformedNumber) {
            return Err(error);
        }
        self.advance();
        Ok((span, text))
    }

    fn import(&mut self, start: Span) -> Parsed<Import> {
        let path = self.ascii_path()?;
        let items = match self.eat(TokenKind::LParen) {
            Some(open) => {
                let items = self.list(Self::import_item)?;
                self.close(TokenKind::RParen, "`)`", open)?;
                items
            }
            None => Vec::new(),
        };
        Ok(Import {
            path,
            items,
            span: self.through(start),
        })
    }

    fn import_item(&mut self) -> Parsed<ImportItem> {
        let path = self.path()?;
        let name = Ident {
            text: path.dotted(),
            span: path.span,
        };
        let alias = self.eat_kw(Kw::As).map(|_| self.ident()).transpose()?;
        Ok(ImportItem {
            span: self.through(name.span),
            name,
            alias,
        })
    }

    fn item(&mut self, children: &mut Vec<Item>) -> Parsed<ItemKind> {
        if self.eat_word("benchmark").is_some() {
            return self.observable(Layer::Prediction);
        }
        if self.at_unit() {
            self.advance();
            return self.unit_entry();
        }
        if self.eat_word("mixin").is_some() {
            let name = self.ident()?;
            let mut predictions = Vec::new();
            let members = self.theory_body(&name, &mut predictions, true)?;
            return Ok(ItemKind::Mixin {
                name,
                members,
                predictions,
            });
        }
        if self.at(TokenKind::Kw(Kw::Predict)) {
            return Err(self.error(
                Code::ExpectedItem,
                "a `predict` declaration belongs inside a theory or mixin",
                "write the prediction inside the theory or include a mixin that declares it",
            ));
        }
        let kind = self.current().kind;
        if !matches!(kind, TokenKind::Kw(kw) if kw.starts_item() && kw != Kw::Import) {
            return Err(self.expected_item());
        }
        let start = self.advance();
        match kind {
            TokenKind::Kw(Kw::Assumption) => {
                let name = self.path()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let kind = Self::assumption_kind(&self.ident()?)?;
                let statement = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                let states = if self.eat_word("states").is_some() {
                    Some(Box::new(self.prop()?))
                } else {
                    None
                };
                Ok(ItemKind::Assumption {
                    states,
                    name,
                    kind,
                    statement,
                })
            }
            TokenKind::Kw(Kw::Catalogue | Kw::Release) => {
                let name = self.ident()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let statement = self.string()?;
                if kind == TokenKind::Kw(Kw::Catalogue) {
                    return Ok(ItemKind::Catalogue { name, statement });
                }
                let (mut objects, mut covariance) = (None, None);
                loop {
                    let slot = if self.eat_word("objects").is_some() {
                        &mut objects
                    } else if self.eat_word("covariance").is_some() {
                        &mut covariance
                    } else {
                        break;
                    };
                    if slot.is_some() {
                        return Err(self.error(
                            Code::DuplicateClause,
                            "duplicate release clause",
                            "declare each release clause once",
                        ));
                    }
                    *slot = Some(self.path()?);
                }
                Ok(ItemKind::Release {
                    name,
                    statement,
                    objects,
                    covariance,
                })
            }
            TokenKind::Kw(Kw::Artifact) => self.artifact(),
            TokenKind::Kw(Kw::Table) => self.table(),
            TokenKind::Kw(Kw::Nuisance) => {
                let (name, ty) = self.typed_name()?;
                self.expect(TokenKind::Tilde, "`~`")?;
                let prior = self.expr()?;
                let assuming = self.optional_paths(Kw::Assuming)?;
                Ok(ItemKind::Nuisance {
                    name,
                    ty,
                    prior,
                    assuming,
                })
            }
            TokenKind::Kw(Kw::Convention) => {
                let (name, ty) = self.typed_name()?;
                self.expect(TokenKind::Eq, "`=`")?;
                let value = self.expr()?;
                let authority = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                Ok(ItemKind::Convention {
                    name,
                    ty,
                    value,
                    authority,
                })
            }
            TokenKind::Kw(Kw::Bounded) => {
                let name = self.ident()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let bound = self.expr()?;
                let assuming = self.optional_paths(Kw::Assuming)?;
                Ok(ItemKind::Bounded {
                    name,
                    bound,
                    assuming,
                })
            }
            TokenKind::Kw(Kw::Measurement) => self.observable(Layer::Measurement),
            TokenKind::Kw(Kw::Inference) => self.observable(Layer::Inference),
            TokenKind::Kw(Kw::Theory) => self.theory(children),
            TokenKind::Kw(Kw::Def) => self.def(true).map(ItemKind::Def),
            TokenKind::Kw(Kw::Audit) => self.audit(),
            TokenKind::Kw(Kw::Condition) => {
                let name = self.ident()?;
                let params = self.params()?;
                self.expect(TokenKind::Eq, "`=`")?;
                let body = self.prop()?;
                Ok(ItemKind::Condition { name, params, body })
            }
            TokenKind::Kw(Kw::Claim) => {
                let name = self.ident()?;
                let goal = if self.at_word("discharges") {
                    None
                } else {
                    self.expect(TokenKind::Colon, "`:`")?;
                    Some(self.goal()?)
                };
                let mut discharges = if goal.is_none() {
                    self.advance();
                    Some(self.list(Self::path)?)
                } else {
                    None
                };
                let one_premise = |span| {
                    Box::new(Diagnostic::syntax_error(
                        Code::MalformedGoal,
                        span,
                        "a claim without a proposition discharges exactly one premise",
                        "write `claim name: <proposition>` to discharge several premises",
                    ))
                };
                if let Some(second) = discharges.as_ref().and_then(|d| d.get(1)) {
                    return Err(one_premise(second.span));
                }
                let header = self.through(start);
                let mut judges = self.judges()?;
                while let Some(at) = self.eat_word("discharges") {
                    if goal.is_none() {
                        return Err(one_premise(at));
                    }
                    if discharges.is_some() {
                        return Err(Box::new(Diagnostic::syntax_error(
                            Code::DuplicateClause,
                            at,
                            "duplicate `discharges` clause",
                            "list every premise in one `discharges` clause",
                        )));
                    }
                    discharges = Some(self.list(Self::path)?);
                    judges.extend(self.judges()?);
                }
                let method = self.optional_method(header)?;
                Ok(ItemKind::Claim {
                    name,
                    goal,
                    discharges: discharges.unwrap_or_default().into_boxed_slice(),
                    judges,
                    method,
                })
            }
            TokenKind::Kw(Kw::Compare) => {
                let name = self.ident()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let observed = self.list(Self::path)?;
                self.expect(TokenKind::Tilde, "`~`")?;
                let model = self.expr()?;
                let header = self.through(start);
                let judges = self.judges()?;
                if let Some(at) = self.eat_word("discharges") {
                    return Err(Box::new(Diagnostic::syntax_error(
                        Code::MalformedGoal,
                        at,
                        "only a claim discharges premises",
                        "prove the premise with a `claim` and write `discharges` there",
                    )));
                }
                let method = self.optional_method(header)?;
                Ok(ItemKind::Compare {
                    name,
                    observed,
                    model,
                    judges,
                    method,
                })
            }
            TokenKind::Kw(Kw::Scope) => self.scope(),
            TokenKind::Kw(Kw::Role) => {
                let name = self.path()?;
                let coordinates = self.role_coordinates()?;
                let ty = self.optional_type(name.span)?;
                let doc = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                Ok(ItemKind::Role {
                    name,
                    coordinates,
                    ty,
                    doc,
                })
            }
            TokenKind::Kw(Kw::Fit) => self.fit(start),
            TokenKind::Kw(Kw::Correlated) => {
                let name = self.ident()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let left = self.path()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let right = self.path()?;
                self.expect_word("cov")?;
                let cov = self.expr()?;
                let assuming = self.optional_paths(Kw::Assuming)?;
                Ok(ItemKind::Correlated {
                    name,
                    pair: [left, right],
                    cov,
                    assuming,
                })
            }
            TokenKind::Kw(Kw::Rule) => self.rule(),
            _ => Err(self.expected_item()),
        }
    }

    fn assumption_kind(word: &Ident) -> Parsed<Spanned<AssumptionKind>> {
        let span = word.span;
        if let Some(node) = AssumptionKind::DECLARABLE
            .into_iter()
            .find(|kind| kind.label() == word.text)
        {
            return Ok(Spanned { node, span });
        }
        let code = Code::UnknownAssumptionKind;
        let error = if matches!(word.text.as_str(), "ParameterDomain" | "parameter_domain") {
            Diagnostic::syntax_error(
                code,
                span,
                format!(
                    "`{}` is reserved for the parameter ranges a `compare` tests",
                    word.text
                ),
                "declare the range with `at <param> in [lo, hi]`, a theory parameter box or a theory `where` clause",
            )
        } else {
            Diagnostic::syntax_error(
                code,
                span,
                format!("unknown assumption kind `{}`", word.text),
                code.explanation(),
            )
            .with_suggestion(
                &word.text,
                AssumptionKind::DECLARABLE.map(AssumptionKind::label),
            )
        };
        Err(Box::new(error))
    }

    fn group(&mut self, items: &mut Vec<Item>) -> Parsed<Option<String>> {
        let start = self.current().span;
        let roles = self.eat_kw(Kw::Roles).is_some();
        if !roles {
            self.expect_kw(Kw::Assumptions)?;
        }
        let prefix = self.path()?;
        if !roles && self.eat(TokenKind::Eq).is_some() {
            let assumptions = self.list(Self::path)?;
            items.push(Item {
                kind: ItemKind::AssumptionBundle {
                    name: prefix,
                    assumptions,
                },
                span: self.through(start),
            });
            return Ok(None);
        }
        let assumption_kind = if roles {
            None
        } else {
            let [kind] = prefix.segments.as_slice() else {
                return Err(self.expected("an assumption kind followed by `{`"));
            };
            Some(Self::assumption_kind(kind)?)
        };
        let header = format!(
            "{} {}",
            if roles { "roles" } else { "assumptions" },
            prefix.dotted()
        );
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let start = self.current().span;
            let kind = if let Some(kind) = &assumption_kind {
                let name = self.path()?;
                let statement = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                ItemKind::Assumption {
                    name,
                    kind: kind.clone(),
                    statement,
                    states: None,
                }
            } else {
                let entry = self.ident()?;
                let coordinates = self.role_coordinates()?;
                let ty = self.optional_type(entry.span)?;
                let mut segments = prefix.segments.clone();
                segments.push(entry);
                let doc = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                ItemKind::Role {
                    name: Path {
                        declaration: false,
                        segments,
                        span: start,
                    },
                    coordinates,
                    ty,
                    doc,
                }
            };
            items.push(Item {
                kind,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(Some(header))
    }

    fn role_coordinates(&mut self) -> Parsed<Vec<Coordinate>> {
        if self.at(TokenKind::LParen) {
            self.coordinates(false)
        } else {
            Ok(Vec::new())
        }
    }

    fn coordinates(&mut self, axes: bool) -> Parsed<Vec<Coordinate>> {
        let open = self.expect(TokenKind::LParen, "`(`")?;
        let coordinates = self.list(|parser| {
            let name = parser.ident()?;
            parser.expect(TokenKind::Colon, "`:` followed by a coordinate role")?;
            let role = parser.path()?;
            let source = if axes && parser.eat_word("from").is_some() {
                Some(parser.string()?)
            } else {
                None
            };
            Ok(Coordinate { name, role, source })
        })?;
        self.close(TokenKind::RParen, "`)`", open)?;
        Ok(coordinates)
    }

    fn optional_type(&mut self, span: Span) -> Parsed<Type> {
        if self.eat(TokenKind::Colon).is_some() {
            self.ty()
        } else {
            Ok(Type::Named {
                name: Ident {
                    text: "Dimensionless".into(),
                    span,
                },
                args: Vec::new(),
                span,
            })
        }
    }

    fn typed_name(&mut self) -> Parsed<(Ident, Type)> {
        let name = self.ident()?;
        self.expect(TokenKind::Colon, "`:`")?;
        Ok((name, self.ty()?))
    }

    fn optional_paths(&mut self, kw: Kw) -> Parsed<Vec<Path>> {
        if self.eat_kw(kw).is_some() {
            self.list(Self::path)
        } else {
            Ok(Vec::new())
        }
    }

    fn artifact(&mut self) -> Parsed<ItemKind> {
        let name = self.ident()?;
        self.expect(TokenKind::Colon, "`:`")?;
        let ty = self.ty_in(true)?;
        let mut pins = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        loop {
            let tag = if self.at(TokenKind::Ident) && self.file.slice(self.current().span) == "from"
            {
                "from"
            } else if self.at(TokenKind::Ident)
                && matches!(
                    self.file.slice(self.current().span),
                    "delimiter"
                        | "layout"
                        | "labels"
                        | "objects"
                        | "hdu"
                        | "coordinates"
                        | "producer"
                        | "input"
                )
            {
                self.file.slice(self.current().span)
            } else {
                match self.current().kind {
                    TokenKind::Kw(Kw::Axes) => "axes",
                    TokenKind::Kw(Kw::Release)
                        if self
                            .lexed
                            .tokens
                            .get(self.cursor + 2)
                            .is_none_or(|t| t.kind != TokenKind::Colon) =>
                    {
                        "release"
                    }
                    TokenKind::Kw(Kw::Rows) => "rows",
                    TokenKind::Kw(Kw::Includes) => "includes",
                    _ => break,
                }
            };
            if tag != "input" && !seen.insert(tag) {
                return Err(self.error(
                    Code::DuplicateClause,
                    format!("duplicate `{tag}` pin"),
                    "keep one pin of each kind on this artifact",
                ));
            }
            let start = self.advance();
            let node = match tag {
                "producer" | "input" => {
                    let supplied = self.eat_word("from").is_some();
                    let path = self.string()?.value;
                    self.expect_word("sha256")?;
                    let sha256 = self.string()?.value;
                    let file = plumb_domain::ProvenanceFile {
                        path,
                        sha256,
                        supplied,
                    };
                    if tag == "producer" {
                        Pin::Producer(file)
                    } else {
                        Pin::Input(file)
                    }
                }
                "delimiter" => Pin::Delimiter(self.string()?),
                "objects" => Pin::Objects(self.string()?),
                "hdu" if self.at(TokenKind::Str) => Pin::Hdu(HduPin::Name(self.string()?)),
                "hdu" => {
                    let (span, text) = self.integer_text()?;
                    let index = text.parse().map_err(|_| {
                        Box::new(Diagnostic::syntax_error(
                            Code::MalformedNumber,
                            span,
                            "FITS HDU index is out of range",
                            "use a 1-based HDU index or quote the extension name",
                        ))
                    })?;
                    Pin::Hdu(HduPin::Index(index))
                }
                "labels" => Pin::Labels(self.list(Self::string)?),
                "layout" => {
                    let token = self.current().span;
                    let layout = if self.eat_kw(Kw::Table).is_some() {
                        Ident {
                            text: "table".into(),
                            span: token,
                        }
                    } else {
                        self.ident()?
                    };
                    Pin::Layout(layout)
                }
                "from" => Pin::From(self.string()?),
                "release" => Pin::Release(self.path()?),
                "axes" => Pin::Axes(self.list(Self::path)?),
                "coordinates" => Pin::Coordinates(self.coordinates(true)?),
                "rows" => {
                    let (span, text) = self.integer_text()?;
                    let count = text.parse().map_err(|_| {
                        Box::new(Diagnostic::syntax_error(
                            Code::MalformedNumber,
                            span,
                            "row count is out of range",
                            "use a nonnegative integer that fits in 64 bits",
                        ))
                    })?;
                    Pin::Rows(count)
                }
                _ => Pin::Includes(self.list(Self::path)?),
            };
            pins.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        if let Err(message) = artifact_provenance(&pins) {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::InvalidDataArtifact,
                name.span,
                message,
                "declare the output with `from`, one producer and distinct raw inputs with their SHA-256 digests",
            )));
        }
        Ok(ItemKind::Artifact { name, ty, pins })
    }

    fn table(&mut self) -> Parsed<ItemKind> {
        let name = self.ident()?;
        let open = self.expect(TokenKind::LParen, "`(`")?;
        let columns = self.list(Self::ident)?;
        self.close(TokenKind::RParen, "`)`", open)?;
        let mut rows = Vec::new();
        while let Some(start) = self.eat(TokenKind::Pipe) {
            let label = self.ident()?;
            self.expect(TokenKind::FatArrow, "`=>`")?;
            let cells = self.list(Self::expr)?;
            let span = self.through(start);
            if cells.len() != columns.len() {
                return Err(Box::new(Diagnostic::syntax_error(
                    Code::UnexpectedToken,
                    span,
                    format!(
                        "row `{}` has {} cells but the table has {} columns",
                        label.text,
                        cells.len(),
                        columns.len()
                    ),
                    "supply one cell per declared column",
                )));
            }
            rows.push(Row { label, cells, span });
        }
        Ok(ItemKind::Table {
            name,
            columns,
            rows,
        })
    }

    fn observable(&mut self, layer: Layer) -> Parsed<ItemKind> {
        let name = self.ident()?;
        self.expect(TokenKind::Colon, "`:`")?;
        let vector = self.file.slice(self.current().span) == "Vector"
            && self.next().kind == TokenKind::LBracket;
        let ty = if vector {
            self.ty()?
        } else {
            let role = self.path()?;
            let start = role.span;
            let mut args = vec![TypeArg::Name(role)];
            if self.eat_kw(Kw::As).is_some() {
                args.push(self.type_arg()?);
            }
            Type::Named {
                name: Ident {
                    text: "Scalar".into(),
                    span: start,
                },
                args,
                span: self.through(start),
            }
        };
        let mut stages = Vec::new();
        let reading = if let Some(start) = self.eat(TokenKind::Eq) {
            if vector {
                return Err(self.expected("a scalar role for a Gaussian reading"));
            }
            let center = self.expr()?;
            let pm = self.expect(TokenKind::PlusMinus, "`+-`")?;
            self.reading_sigma = true;
            let sigma = self.expr();
            self.reading_sigma = false;
            let sigma = sigma?;
            let unit = if !self.current().newline_before
                && !self.at_benchmark()
                && (self.at(TokenKind::Ident) || self.at(TokenKind::Number))
            {
                let symbol = self.unit_or_ident()?;
                Some(self.unit(symbol, None)?)
            } else {
                None
            };
            let scale = |expr: &Expr| match &unit {
                Some(unit) => apply_unit(expr.clone(), unit),
                None => expr.clone(),
            };
            stages.push(Spanned {
                span: start.merge(center.span),
                node: Stage::Value(scale(&center)),
            });
            let span = self.through(pm);
            let model = Expr {
                kind: ExprKind::Call {
                    callee: Path::named("gaussian", pm),
                    args: vec![Arg {
                        name: Some(Ident {
                            text: "sigma".into(),
                            span: pm,
                        }),
                        value: scale(&sigma),
                    }],
                },
                span,
            };
            stages.push(Spanned {
                node: Stage::Noise {
                    model,
                    assuming: Vec::new(),
                },
                span,
            });
            Some(Box::new(GaussianReading {
                center,
                sigma,
                unit,
            }))
        } else {
            None
        };
        let open = self.eat(TokenKind::LBrace);
        if open.is_none() && reading.is_none() {
            return Err(self.expected("a braced observable or a Gaussian reading"));
        }
        while let TokenKind::Kw(
            kw @ (Kw::Value
            | Kw::Transform
            | Kw::Shared
            | Kw::Bounded
            | Kw::Noise
            | Kw::Select
            | Kw::Conditioned
            | Kw::Derived
            | Kw::Supersedes
            | Kw::Assuming),
        ) = self.current().kind
        {
            if open.is_none() && (kw != Kw::Assuming || stages.len() > 2) {
                break;
            }
            let start = self.advance();
            let node = match kw {
                Kw::Value if stages.iter().any(|s| matches!(s.node, Stage::Value(_))) => {
                    return Err(self.error(
                        Code::DuplicateClause,
                        "an observable declares its value twice",
                        "declare one value and use transform for subsequent changes",
                    ));
                }
                Kw::Value => Stage::Value(self.expr()?),
                Kw::Transform => {
                    let var = self.ident()?;
                    self.expect(TokenKind::FatArrow, "`=>`")?;
                    Stage::Transform {
                        var,
                        body: self.expr()?,
                    }
                }
                Kw::Shared => {
                    let nuisance = self.path()?;
                    self.expect_kw(Kw::Along)?;
                    Stage::Shared {
                        nuisance,
                        along: self.expr()?,
                    }
                }
                Kw::Bounded => {
                    let name = self.ident()?;
                    self.expect(TokenKind::Colon, "`:`")?;
                    let bound = self.expr()?;
                    self.expect_kw(Kw::Along)?;
                    Stage::Bounded {
                        name,
                        bound,
                        along: self.expr()?,
                    }
                }
                Kw::Noise
                    if stages
                        .iter()
                        .any(|s| matches!(s.node, Stage::Noise { .. } | Stage::NoNoise(_))) =>
                {
                    return Err(self.error(
                        Code::DuplicateClause,
                        "an observable declares noise twice",
                        "declare one noise model per observable",
                    ));
                }
                Kw::Noise if self.eat_word("none").is_some() => {
                    self.expect_kw(Kw::Assuming)?;
                    Stage::NoNoise(self.list(Self::path)?)
                }
                Kw::Noise => {
                    let model = self.expr()?;
                    let assuming = if self.current().newline_before {
                        Vec::new()
                    } else {
                        self.optional_paths(Kw::Assuming)?
                    };
                    Stage::Noise { model, assuming }
                }
                Kw::Select => Stage::Select {
                    mode: self.select_mode()?,
                    predicate: self.expr()?,
                },
                Kw::Conditioned => {
                    self.expect_word("on")?;
                    let on = self.ident()?;
                    self.expect_kw(Kw::Requires)?;
                    let requires = self.list(Self::path)?;
                    let valid_when = if self.eat_kw(Kw::Valid).is_some() {
                        self.expect_word("when")?;
                        Some(self.expr()?)
                    } else {
                        None
                    };
                    Stage::Conditioned {
                        on,
                        requires,
                        valid_when,
                    }
                }
                Kw::Derived => {
                    self.expect_word("from")?;
                    Stage::DerivedFrom(self.list(Self::path)?)
                }
                Kw::Supersedes => {
                    let target = self.path()?;
                    self.expect_word("when")?;
                    self.expect_kw(Kw::Not)?;
                    Stage::Supersedes {
                        target,
                        unless: self.list(Self::path)?,
                    }
                }
                _ => Stage::Assuming(self.list(Self::path)?),
            };
            stages.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        if let Some(open) = open {
            self.close(TokenKind::RBrace, "`}`", open)?;
        }
        Ok(ItemKind::Observable {
            layer,
            name,
            ty,
            stages,
            reading,
        })
    }

    fn select_mode(&mut self) -> Parsed<SelectMode> {
        if self.eat_word("model").is_some() && self.eat_word("coordinate").is_some() {
            return Ok(SelectMode::ModelCoordinate);
        }
        if self.eat_word("censor").is_some() {
            return Ok(SelectMode::Censor);
        }
        if self.eat_word("mask").is_some() && self.eat_word("covariate").is_some() {
            return Ok(SelectMode::MaskCovariate);
        }
        if self.eat_word("truncate").is_some() {
            if self.eat_word("observed").is_some() {
                return Ok(SelectMode::TruncateObserved);
            }
            if self.eat_word("latent").is_some() {
                return Ok(SelectMode::TruncateLatent);
            }
        }
        Err(self.error(
            Code::UnknownWord,
            format!("unexpected {} in selection mode", self.describe_current()),
            "use `model coordinate`, `mask covariate`, `censor`, `truncate observed`, or `truncate latent`",
        ))
    }

    fn theory(&mut self, predictions: &mut Vec<Item>) -> Parsed<ItemKind> {
        let name = self.ident()?;
        let extends = self.eat_kw(Kw::Extends).map(|_| self.path()).transpose()?;
        if self.at(TokenKind::Colon) {
            return Err(self.error(
                Code::UnexpectedToken,
                "a theory declares its predictions inside braces",
                "remove the role after the theory name and put it after `predict`, as in `theory ruler { predict lab.length = 5 m }`",
            ));
        }
        let members = self.theory_body(&name, predictions, false)?;
        Ok(ItemKind::Theory {
            name,
            extends,
            members,
        })
    }

    fn theory_body(
        &mut self,
        name: &Ident,
        predictions: &mut Vec<Item>,
        mixin: bool,
    ) -> Parsed<Vec<Spanned<Member>>> {
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let start = self.current().span;
            if mixin && (self.at_word("override") || self.at_word("relax") || self.at_word("where"))
            {
                return Err(self.error(
                    Code::UnexpectedToken,
                    format!(
                        "`{}` belongs in a theory, not a mixin",
                        self.file.slice(start)
                    ),
                    "write this clause in the theory that includes the mixin",
                ));
            }
            let is_override = self.eat_word("override").is_some();
            let node = if self.eat_kw(Kw::Predict).is_some() {
                let kind = self.predict(name, is_override)?;
                predictions.push(Item {
                    kind,
                    span: self.through(start),
                });
                continue;
            } else if self.eat_kw(Kw::Def).is_some() {
                Member::Def {
                    def: self.def(false)?,
                    is_override,
                }
            } else if self.eat_word("param").is_some() {
                Member::Param {
                    param: self.theory_param()?,
                    is_override,
                }
            } else if is_override {
                return Err(self.expected("`param`, `def` or `predict` after `override`"));
            } else if self.eat_word("relax").is_some() {
                Member::Relax(self.list(Self::path)?)
            } else if self.eat_kw(Kw::Assume).is_some() {
                Member::Assume(self.list(Self::path)?)
            } else if self.eat_word("include").is_some() {
                Member::Include(self.path()?)
            } else if self.eat_word("where").is_some() {
                Member::Where(Box::new(self.expr()?))
            } else {
                return Err(self.error(
                    Code::UnexpectedToken,
                    format!("expected a member declaration, found {}", self.describe_current()),
                    "start a parameter with `param`, as in `param x in [0, 1]` or `param length: m`",
                ));
            };
            members.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(members)
    }

    fn theory_param(&mut self) -> Parsed<Param> {
        let name = self.ident()?;
        let axis = if let Some(open) = self.eat(TokenKind::LParen) {
            let var = self.ident()?;
            self.expect_kw(Kw::In)?;
            let range = self.expr()?;
            self.close(TokenKind::RParen, "`)`", open)?;
            Some(Box::new(Axis { var, range }))
        } else {
            None
        };
        let typed = self.at(TokenKind::Colon);
        let mut ty = self.optional_type(name.span)?;
        if axis.is_none() && self.at(TokenKind::Eq) {
            return Err(self.error(
                Code::UnexpectedToken,
                "a parameter cannot be assigned with `=`",
                "use `def length = 5 m` for a fixed value, or declare `param length: m` and set `at length = 5 m` in the comparison",
            ));
        }
        let bounds = if axis.is_none() && self.eat_kw(Kw::In).is_some() {
            let bracket = self.expect(TokenKind::LBracket, "`[`")?;
            let mut lo = self.expr()?;
            self.expect(TokenKind::Comma, "`,`")?;
            let mut hi = self.expr()?;
            self.close(TokenKind::RBracket, "`]`", bracket)?;
            let trailing = !typed
                && !self.current().newline_before
                && self.units.contains(self.file.slice(self.current().span));
            if trailing {
                let symbol = self.unit_or_ident()?;
                let unit = self.unit(symbol, None)?;
                if has_quantity_unit(&lo) || has_quantity_unit(&hi) {
                    return Err(Box::new(Diagnostic::syntax_error(
                        Code::UnexpectedToken,
                        unit.span,
                        "duplicate unit on parameter box",
                        "write either `[lo, hi] Unit` or `[lo Unit, hi Unit]`, not both",
                    )));
                }
                ty = Type::Unit(unit);
            }
            if let Type::Unit(unit) = &ty {
                for expr in [&mut lo, &mut hi] {
                    if trailing || is_unitless_literal(expr) {
                        *expr = apply_unit(expr.clone(), unit);
                    }
                }
            }
            Some((lo, hi))
        } else {
            None
        };
        let backend = if bounds.is_none() && self.eat_word("from").is_some() {
            Some(Box::new(self.expr()?))
        } else if axis.is_some() {
            return Err(self.expected("`from` and a backend spectrum call"));
        } else {
            None
        };
        Ok(Param {
            name,
            ty,
            axis,
            bounds,
            backend,
        })
    }

    fn def(&mut self, top_level: bool) -> Parsed<Def> {
        let name = self.ident()?;
        let params = self.params()?;
        let ty = self.eat(TokenKind::Colon).map(|_| self.ty()).transpose()?;
        let guard = self.eat_word("when").map(|_| self.expr()).transpose()?;
        self.expect(TokenKind::Eq, "`=`")?;
        let body = self.expr()?;
        let fixed = if top_level && self.eat_word("fixed").is_some() {
            self.expect_word("from")?;
            let source = self.path()?;
            self.expect_kw(Kw::Assuming)?;
            let premise = self.path()?;
            Some(Box::new(FixedInput { source, premise }))
        } else {
            None
        };
        Ok(Def {
            fixed,
            name,
            params,
            ty,
            guard,
            body,
        })
    }

    fn params(&mut self) -> Parsed<Vec<Param>> {
        let Some(open) = self.eat(TokenKind::LParen) else {
            return Ok(Vec::new());
        };
        let params = if self.at(TokenKind::RParen) {
            Vec::new()
        } else {
            self.list(|p| {
                let name = p.ident()?;
                let ty = p.optional_type(name.span)?;
                Ok(Param {
                    name,
                    ty,
                    axis: None,
                    bounds: None,
                    backend: None,
                })
            })?
        };
        self.close(TokenKind::RParen, "`)`", open)?;
        Ok(params)
    }

    /// `shifts` admits `shared <bounded> along <weight>` after the body of a theory's prediction.
    fn arm(&mut self, label: Path, shifts: bool) -> Parsed<Arm> {
        let start = label.span;
        let binders = if let Some(open) = self.eat(TokenKind::LParen) {
            let binders = self.list(Self::ident)?;
            self.close(TokenKind::RParen, "`)`", open)?;
            binders
        } else {
            Vec::new()
        };
        self.expect(TokenKind::Eq, "`=`")?;
        let body = self.expr()?;
        if self.at(TokenKind::Ident)
            && !self.current().newline_before
            && self.units.contains(self.file.slice(self.current().span))
            && !matches!(
                self.next().kind,
                TokenKind::Dot | TokenKind::Eq | TokenKind::LParen
            )
        {
            let unit = self.file.slice(self.current().span);
            return Err(self.error(
                Code::UnexpectedToken,
                format!("`{unit}` cannot directly follow this expression"),
                format!("attach units to numeric literals, as in `10 {unit} + k * 5 {unit}`, or multiply the whole expression by a quantity, as in `(10 + 5*k) * 1 {unit}`"),
            ));
        }
        let mut shared = Vec::new();
        while shifts && self.eat_kw(Kw::Shared).is_some() {
            let systematic = self.path()?;
            self.expect_kw(Kw::Along)?;
            shared.push(SharedShift {
                systematic,
                along: self.expr()?,
            });
        }
        Ok(Arm {
            label,
            binders,
            body,
            shared,
            span: self.through(start),
        })
    }

    fn arms(&mut self, shifts: bool) -> Parsed<Vec<Arm>> {
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        loop {
            let label = self.path()?;
            arms.push(self.arm(label, shifts)?);
            if self.at(TokenKind::Eof) || self.at(TokenKind::RBrace) {
                break;
            }
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(arms)
    }

    fn predict(&mut self, theory: &Ident, is_override: bool) -> Parsed<ItemKind> {
        let head = self.at(TokenKind::Ident).then(|| self.path()).transpose()?;
        let grouped = self.at(TokenKind::Kw(Kw::Assuming)) || self.at(TokenKind::LBrace);
        let (arms, grants, id) = if grouped {
            let grants = self.assumption_clause(Kw::Assuming)?;
            let arms = self.arms(true)?;
            let id = head.unwrap_or_else(|| arms[0].label.clone());
            (arms, grants, id)
        } else {
            let label = head.ok_or_else(|| self.expected("a prediction role"))?;
            let arm = self.arm(label.clone(), true)?;
            (vec![arm], self.assumption_clause(Kw::Assuming)?, label)
        };
        let name = Ident {
            text: format!("{}.{}", theory.text, id.dotted()),
            span: id.span,
        };
        Ok(ItemKind::Predict {
            is_override,
            name,
            theory: Path::named(&theory.text, theory.span),
            targets: arms.iter().map(|a| a.label.clone()).collect(),
            grants,
            arms,
        })
    }

    fn rule(&mut self) -> Parsed<ItemKind> {
        let name = self.ident()?;
        self.expect(TokenKind::Colon, "`:`")?;
        let open = self.expect(TokenKind::LParen, "`(`")?;
        let inputs = self.list(Self::path)?;
        self.close(TokenKind::RParen, "`)`", open)?;
        self.expect(TokenKind::Arrow, "`->`")?;
        let targets = self.list(Self::path)?;
        let requires = self.assumption_clause(Kw::Requires)?;
        let grants = self.assumption_clause(Kw::Grants)?;
        let mut valid_when = Vec::new();
        while self.eat_kw(Kw::Valid).is_some() {
            self.expect_word("when")?;
            valid_when.push(self.expr()?);
        }
        let arms = if self.at(TokenKind::Eq) {
            let [target] = targets.as_slice() else {
                return Err(self.expected("a braced body for multiple targets"));
            };
            let start = self.current().span;
            let mut arm = self.arm(target.clone(), false)?;
            arm.span = self.through(start);
            vec![arm]
        } else {
            self.arms(false)?
        };
        Ok(ItemKind::Rule {
            name,
            inputs,
            targets,
            requires,
            grants,
            valid_when,
            arms,
        })
    }

    fn assumption_clause(&mut self, keyword: Kw) -> Parsed<AssumptionClause> {
        let Some(start) = self.eat_kw(keyword) else {
            return Ok(None);
        };
        let node = self.list(Self::path)?;
        Ok(Some(Spanned {
            node,
            span: self.through(start),
        }))
    }

    fn audit(&mut self) -> Parsed<ItemKind> {
        let head = self.ident()?;
        let (name, theory) = if self.eat(TokenKind::Colon).is_some() {
            (Some(head), self.path()?)
        } else {
            (None, self.path_tail(head)?)
        };
        self.expect_kw(Kw::Against)?;
        let scope = self.path()?;
        let mut clauses = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        if let Some(open) = self.eat(TokenKind::LBrace) {
            if name.is_none() {
                return Err(Box::new(Diagnostic::syntax_error(
                    Code::MissingClause,
                    open,
                    "an audit with clauses needs a name",
                    "write `audit name: theory against scope { ... }`",
                )));
            }
            while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                let start = self.current().span;
                let (key, node) = if self.eat_word("fix").is_some() {
                    let param = self.ident()?;
                    self.expect(TokenKind::Eq, "`=`")?;
                    (
                        format!("parameter `{}`", param.text),
                        ExperimentClause::Fix(param, Box::new(self.expr()?)),
                    )
                } else if self.eat_word("free").is_some() {
                    let param = self.ident()?;
                    (
                        format!("parameter `{}`", param.text),
                        ExperimentClause::Free(param),
                    )
                } else if self.eat_kw(Kw::Witness).is_some() {
                    self.expect_word("from")?;
                    let path = self.string()?;
                    self.expect_word("sha256")?;
                    let sha256 = self.string()?;
                    if sha256.value.len() != 64
                        || !sha256
                            .value
                            .bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                    {
                        return Err(Box::new(Diagnostic::syntax_error(
                            Code::InvalidDataArtifact,
                            sha256.span,
                            "invalid witness digest",
                            "use the 64 lowercase hexadecimal digits of the witness file's SHA-256",
                        )));
                    }
                    ("witness".into(), ExperimentClause::Witness { path, sha256 })
                } else if self.eat_word("published").is_some() {
                    self.expect_kw(Kw::Fit)?;
                    (
                        "published fit".into(),
                        ExperimentClause::Published(self.ident()?),
                    )
                } else {
                    return Err(self.expected("`fix`, `free`, `witness from` or `published fit`"));
                };
                if !seen.insert(key.clone()) {
                    return Err(Box::new(Diagnostic::syntax_error(
                        Code::DuplicateClause,
                        start,
                        format!("duplicate {key} in audit"),
                        "declare it once in the audit",
                    )));
                }
                clauses.push(Spanned {
                    node,
                    span: self.through(start),
                });
            }
            self.close(TokenKind::RBrace, "`}`", open)?;
        }
        Ok(ItemKind::Audit {
            theory,
            scope,
            experiment: name.map(|name| Experiment { name, clauses }),
        })
    }

    fn scope_cut(&mut self) -> Parsed<Expr> {
        self.reading_scope_cut = true;
        let result = self.expr();
        self.reading_scope_cut = false;
        result
    }

    fn follows_scope_cut(&self) -> bool {
        if !self.reading_scope_cut {
            return false;
        }
        let next = self.next().kind;
        match self.file.slice(self.current().span) {
            "share" => next == TokenKind::Kw(Kw::Witness),
            "allow" | "baseline" | "limit" | "backend" => next == TokenKind::Ident,
            "alpha" => next == TokenKind::Number,
            "note" => matches!(next, TokenKind::Ident | TokenKind::Str),
            _ => false,
        }
    }

    fn scope(&mut self) -> Parsed<ItemKind> {
        let name = self.path()?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut entries = Vec::new();
        let mut policies = Vec::new();
        loop {
            let start = self.current().span;
            let mut add_policy = |policy: ScopePolicy, span| -> Parsed<()> {
                let backend = match &policy {
                    ScopePolicy::Backend(name) => Some(name.clone()),
                    _ => None,
                };
                let tag = (std::mem::discriminant(&policy), backend);
                if policies.contains(&tag) {
                    let (message, help) = match policy {
                        ScopePolicy::QDmap(_) => (
                            "duplicate `accept q_dmap` policy",
                            "declare one `accept q_dmap <= ...` threshold per scope",
                        ),
                        _ => ("duplicate scope policy", "declare each policy once"),
                    };
                    return Err(Box::new(Diagnostic::syntax_error(
                        Code::DuplicateClause,
                        span,
                        message,
                        help,
                    )));
                }
                policies.push(tag);
                entries.push(Spanned {
                    node: ScopeEntry::Policy(policy),
                    span,
                });
                Ok(())
            };
            if self.eat_word("limit").is_some() {
                let mut first = true;
                loop {
                    let key = self.ident()?;
                    if !matches!(key.text.as_str(), "free_parameters" | "price") {
                        return Err(Box::new(Diagnostic::syntax_error(
                            Code::UnexpectedToken,
                            key.span,
                            "expected free_parameters or price",
                            "use `free_parameters <= N` or `price <= N`",
                        )));
                    }
                    self.expect(TokenKind::Le, "`<=`")?;
                    let (num_span, text) = self.integer_text()?;
                    let n = text.parse().map_err(|_| {
                        Box::new(Diagnostic::syntax_error(
                            Code::UnexpectedToken,
                            num_span,
                            "expected a representable count",
                            "use a nonnegative integer limit",
                        ))
                    })?;
                    let policy = match key.text.as_str() {
                        "free_parameters" => ScopePolicy::FreeParameters(n),
                        "price" => ScopePolicy::Price(n),
                        _ => unreachable!(),
                    };
                    let span = self.through(if first { start } else { key.span });
                    first = false;
                    add_policy(policy, span)?;
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                continue;
            }
            let policy = if self.eat_word("backend").is_some() {
                Some(ScopePolicy::Backend(self.ident()?.text))
            } else if self.eat_word("baseline").is_some() {
                Some(ScopePolicy::Baseline(self.path()?))
            } else if self.eat_word("allow").is_some() {
                Some(ScopePolicy::Allow(self.list(Self::path)?))
            } else if self.eat_word("share").is_some() {
                self.expect_kw(Kw::Witness)?;
                self.expect_word("with")?;
                Some(ScopePolicy::ShareWitness(self.list(Self::path)?))
            } else if self.eat_kw(Kw::Accept).is_some() {
                self.expect_word("q_dmap")?;
                self.expect(TokenKind::Le, "`<=`")?;
                let negative = self.eat(TokenKind::Minus).is_some();
                let number = |p: &mut Self| {
                    let span = p.expect(TokenKind::Number, "a q_dmap threshold")?;
                    decimal(p.file.slice(span)).ok_or_else(|| {
                        Box::new(Diagnostic::syntax_error(
                            Code::UnexpectedToken,
                            span,
                            "invalid q_dmap threshold",
                            "provide a nonnegative number",
                        ))
                    })
                };
                let numerator = number(self)?;
                let sign = if negative && numerator.digits != "0" {
                    "-"
                } else {
                    ""
                };
                let mut value = format!("{sign}{}", format::decimal_text(&numerator));
                if self.eat(TokenKind::Slash).is_some() {
                    value.push('/');
                    value.push_str(&format::decimal_text(&number(self)?));
                }
                Some(ScopePolicy::QDmap(value))
            } else if self.eat_word("alpha").is_some() {
                let span = self.expect(TokenKind::Number, "a probability")?;
                let d = decimal(self.file.slice(span))
                    .filter(|d| d.digits != "0" && d.digits.len() as i64 + i64::from(d.exp10) <= 0)
                    .ok_or_else(|| {
                        Box::new(Diagnostic::syntax_error(
                            Code::UnexpectedToken,
                            span,
                            "expected alpha strictly between zero and one",
                            "provide a decimal probability in (0, 1), such as `0.05`",
                        ))
                    })?;
                Some(ScopePolicy::Alpha(format::decimal_text(&d)))
            } else {
                None
            };
            if let Some(policy) = policy {
                add_policy(policy, self.through(start))?;
                continue;
            }
            if self.eat_word("note").is_some() {
                let name = if matches!(self.current().kind, TokenKind::Str) {
                    None
                } else {
                    Some(self.path()?)
                };
                let text = self.string()?;
                entries.push(Spanned {
                    node: ScopeEntry::Note { name, text },
                    span: self.through(start),
                });
                continue;
            }
            let TokenKind::Kw(kw @ (Kw::Check | Kw::Open)) = self.current().kind else {
                break;
            };
            self.advance();
            let path = self.path()?;
            let node = match kw {
                Kw::Check if self.eat(TokenKind::Colon).is_some() => {
                    let [name] = path.segments.as_slice() else {
                        return Err(self.error(
                            Code::UnexpectedToken,
                            "expected a local block name",
                            "give the audit block a single identifier",
                        ));
                    };
                    let observed = self.list(Self::path)?;
                    let (accept, replacements) = if self.eat_kw(Kw::By).is_some() {
                        let method = self.ident()?;
                        if method.text != "exclusion_contour" || observed.len() != 1 {
                            return Err(Box::new(Diagnostic::syntax_error(
                                Code::UnexpectedToken,
                                method.span,
                                "a published endpoint block requires one observation and exclusion_contour",
                                "write `check name: observation by exclusion_contour`",
                            )));
                        }
                        if let Some(when_span) = self.eat_word("when") {
                            return Err(Box::new(Diagnostic::syntax_error(
                                Code::UnexpectedToken,
                                when_span,
                                "a published endpoint block cannot declare replacement budgets",
                                "remove `when ...` or supply an `accept` budget for a Gaussian block",
                            )));
                        }
                        (Vec::new(), Vec::new())
                    } else {
                        self.expect_kw(Kw::Accept)?;
                        let mut accept = self.list(Self::scope_cut)?;
                        while self.at(TokenKind::Kw(Kw::Accept))
                            && !(self.file.slice(self.next().span) == "q_dmap"
                                && self
                                    .lexed
                                    .tokens
                                    .get(self.cursor + 2)
                                    .is_some_and(|token| token.kind == TokenKind::Le))
                        {
                            self.advance();
                            accept.extend(self.list(Self::scope_cut)?);
                        }
                        let mut replacements = Vec::new();
                        while self.eat_word("when").is_some() {
                            let observed = self.list(Self::path)?;
                            self.expect_kw(Kw::Accept)?;
                            let accept = self.scope_cut()?;
                            if !matches!(&accept.kind, ExprKind::Chain { first, links }
                                if matches!(&first.kind, ExprKind::Name(p) if p.dotted() == "chi2")
                                && matches!(links.as_slice(), [(CmpOp::Lt | CmpOp::Le, Expr { kind: ExprKind::Number(_), .. })]))
                            {
                                return Err(Box::new(Diagnostic::syntax_error(
                                    Code::InvalidSupersession,
                                    accept.span,
                                    "a replacement budget requires a fixed upper cut on the block's chi2",
                                    "use `when observation accept chi2 <= 4` with a nonnegative, dimensionless number",
                                )));
                            }
                            replacements.push(ReplacementBudget { observed, accept });
                        }
                        (accept, replacements)
                    };
                    ScopeEntry::AuditBlock {
                        name: name.clone(),
                        observed,
                        accept,
                        replacements,
                        after: self.after()?,
                    }
                }
                Kw::Check => ScopeEntry::Obligation {
                    target: path,
                    after: self.after()?,
                },
                _ => {
                    let response = if self.eat(TokenKind::Colon).is_some() {
                        use plumb_domain::goals::ResponseKind;
                        let kind = if self.eat_word("physical").is_some() {
                            ResponseKind::Physical
                        } else if self.eat_kw(Kw::Measurement).is_some() {
                            ResponseKind::Measurement
                        } else {
                            return Err(self.expected(
                                "`physical` or `measurement` before the response inputs",
                            ));
                        };
                        let start = self.expect(TokenKind::LParen, "`(`")?;
                        let inputs = self.list(Self::path)?;
                        self.close(TokenKind::RParen, "`)`", start)?;
                        self.expect(TokenKind::Arrow, "`->`")?;
                        let output = self.path()?;
                        let requires = self.optional_paths(Kw::Requires)?;
                        Some(Box::new(OpenResponse {
                            kind,
                            inputs,
                            output,
                            requires,
                        }))
                    } else {
                        None
                    };
                    ScopeEntry::Open {
                        name: path,
                        response,
                        phenomenon: self.string()?,
                    }
                }
            };
            entries.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(ItemKind::Scope { name, entries })
    }

    fn after(&mut self) -> Parsed<Vec<Path>> {
        if self.eat_word("after").is_some() {
            self.list(Self::path)
        } else {
            Ok(Vec::new())
        }
    }

    fn fit(&mut self, start: Span) -> Parsed<ItemKind> {
        let name = self.ident()?;
        self.expect(TokenKind::Colon, "`:`")?;
        let observed = self.list(Self::path)?;
        self.expect(TokenKind::Tilde, "`~`")?;
        let linear = self.eat_word("linear").is_some();
        let (model, offset) = if linear {
            let open = self.expect(TokenKind::LParen, "`(`")?;
            let design = self.path()?;
            self.close(TokenKind::RParen, "`)`", open)?;
            let offset = self.eat(TokenKind::Plus).map(|_| self.expr()).transpose()?;
            (design, offset)
        } else {
            (self.path()?, None)
        };
        let binder = self.eat_kw(Kw::As).map(|_| self.ident()).transpose()?;
        let mut judges = Vec::new();
        let mut clauses = Vec::new();
        loop {
            let at = self.current().span;
            let clause = if self.eat_word("emit").is_some() {
                let open = self.expect(TokenKind::LParen, "`(`")?;
                let items = self.list(|p| {
                    let label = p.ident()?;
                    p.expect(TokenKind::Colon, "`:`")?;
                    let role = p.path()?;
                    p.expect(TokenKind::Eq, "`=`")?;
                    Ok(Emission {
                        label,
                        role,
                        expr: p.expr()?,
                    })
                })?;
                self.close(TokenKind::RParen, "`)`", open)?;
                FitClause::Emit(items)
            } else if self.eat_word("view").is_some() {
                let id = self.ident()?;
                let open = self.expect(TokenKind::LParen, "`(`")?;
                let ids = self.list(Self::ident)?;
                self.close(TokenKind::RParen, "`)`", open)?;
                FitClause::View(id, ids)
            } else if self.eat_word("pin").is_some() {
                let ids = if let Some(open) = self.eat(TokenKind::LParen) {
                    let ids = self.list(Self::ident)?;
                    self.close(TokenKind::RParen, "`)`", open)?;
                    ids
                } else {
                    vec![self.ident()?]
                };
                self.expect_word("from")?;
                FitClause::Pin(ids, self.path()?)
            } else if self.eat_word("free").is_some() {
                let id = self.ident()?;
                let bounds = if self.eat_kw(Kw::In).is_some() {
                    Some(self.interval_bounds()?)
                } else {
                    None
                };
                FitClause::Free(id, bounds)
            } else if self.eat_kw(Kw::Valid).is_some() {
                let id = self.ident()?;
                self.expect(TokenKind::Kw(Kw::In), "`in`")?;
                FitClause::Valid(id, self.interval_bounds()?)
            } else if self.eat_word("defect").is_some() {
                self.expect(TokenKind::Le, "`<=`")?;
                FitClause::Defect(self.expr()?)
            } else if self.eat_word("projected").is_some() {
                self.expect(TokenKind::Kw(Kw::By), "`by`")?;
                let basis = self.path()?;
                let discard_contrasts = self.eat_word("discard").is_some();
                if discard_contrasts {
                    self.expect_word("contrasts")?;
                }
                let rounding = if self.eat_word("rounding").is_some() {
                    self.expect(TokenKind::Le, "`<=`")?;
                    Some(self.expr()?)
                } else {
                    None
                };
                FitClause::Projected {
                    basis,
                    rounding,
                    discard_contrasts,
                }
            } else {
                let more = self.judges()?;
                if more.is_empty() {
                    break;
                }
                judges.extend(more);
                continue;
            };
            clauses.push(Spanned {
                node: clause,
                span: self.through(at),
            });
        }
        let method = self.method(self.through(start), "end the fit with `by validated_gls`")?;
        Ok(ItemKind::Fit(Box::new(FitDecl {
            name,
            observed,
            linear,
            model,
            offset,
            binder,
            clauses,
            judges,
            method,
        })))
    }

    fn judges(&mut self) -> Parsed<Vec<Spanned<Judge>>> {
        let mut judges = Vec::new();
        while let TokenKind::Kw(
            kw @ (Kw::At | Kw::Witness | Kw::Accept | Kw::Assuming | Kw::Expect),
        ) = self.current().kind
        {
            let start = self.advance();
            let node = match kw {
                Kw::At => Judge::At(self.list(|parser| parser.binding(true))?),
                Kw::Witness => Judge::Witness(self.list(|parser| parser.binding(false))?),
                Kw::Accept => {
                    for (i, expr) in self.list(Self::expr)?.into_iter().enumerate() {
                        let span = if i == 0 {
                            start.merge(expr.span)
                        } else {
                            expr.span
                        };
                        judges.push(Spanned {
                            node: Judge::Accept(expr),
                            span,
                        });
                    }
                    continue;
                }
                Kw::Assuming => Judge::Assuming(self.list(Self::path)?),
                _ => Judge::Expect {
                    class: self.ident()?,
                    detail: (self.at(TokenKind::Ident)
                        && !matches!(self.file.slice(self.current().span), "from" | "discharges")
                        && !self.current().newline_before)
                        .then(|| self.ident())
                        .transpose()?,
                    by: if self.eat_word("from").is_some() {
                        self.list(Self::path)?
                    } else {
                        Vec::new()
                    },
                },
            };
            judges.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        Ok(judges)
    }

    fn interval_bounds(&mut self) -> Parsed<(Expr, Expr)> {
        let open = self.expect(TokenKind::LBracket, "`[`")?;
        let mut lo = self.expr()?;
        self.expect(TokenKind::Comma, "`,`")?;
        let mut hi = self.expr()?;
        self.close(TokenKind::RBracket, "`]`", open)?;
        if !self.current().newline_before
            && self.units.contains(self.file.slice(self.current().span))
        {
            let symbol = self.unit_or_ident()?;
            let unit = self.unit(symbol, None)?;
            if has_quantity_unit(&lo) || has_quantity_unit(&hi) {
                return Err(Box::new(Diagnostic::syntax_error(
                    Code::UnexpectedToken,
                    unit.span,
                    "duplicate unit on interval binding",
                    "write either `[lo, hi] Unit` or `[lo Unit, hi Unit]`, not both",
                )));
            }
            lo = apply_unit(lo, &unit);
            hi = apply_unit(hi, &unit);
        }
        Ok((lo, hi))
    }

    fn binding(&mut self, interval: bool) -> Parsed<Binding> {
        let name = self.ident()?;
        if interval && self.eat_kw(Kw::In).is_some() {
            let (lo, hi) = self.interval_bounds()?;
            return Ok(Binding {
                name,
                value: BindingValue::Interval { lo, hi },
            });
        }
        let spelling = if interval { "`=` or `in`" } else { "`=`" };
        self.expect(TokenKind::Eq, spelling)?;
        Ok(Binding {
            name,
            value: BindingValue::Exact(self.expr()?),
        })
    }

    fn optional_method(&mut self, header: Span) -> Parsed<Option<Method>> {
        if self.at_item_boundary() {
            return Ok(None);
        }
        self.method(header, "end the declaration with `by method`")
            .map(Some)
    }

    fn method(&mut self, header: Span, help: &str) -> Parsed<Method> {
        let start = self.eat_kw(Kw::By).ok_or_else(|| {
            Box::new(Diagnostic::syntax_error(
                Code::MissingClause,
                header,
                "missing verification method",
                help,
            ))
        })?;
        let name = self.ident()?;
        let arg = if self.current().newline_before {
            None
        } else {
            let refute = name.text == "lean" && self.eat_word("refute").is_some();
            if name.text == "lean" && self.eat_word("theorem").is_some() {
                let theorem = self.ascii_path()?;
                self.expect_word("from")?;
                self.expect_word("lake")?;
                let project = self.string()?;
                self.expect_word("module")?;
                Some(MethodArg::Lake {
                    theorem,
                    project,
                    module: self.ascii_path()?,
                    refute,
                })
            } else if refute {
                Some(MethodArg::LeanRefute(self.string()?))
            } else if self.at(TokenKind::Str) {
                Some(MethodArg::Str(self.string()?))
            } else {
                None
            }
        };
        Ok(Method {
            name,
            arg,
            span: self.through(start),
        })
    }

    fn goal(&mut self) -> Parsed<Goal> {
        let prop = self.prop()?;
        let verb = match self.current().kind {
            TokenKind::Kw(Kw::Supports) => Verb::Supports,
            TokenKind::Kw(Kw::Conflicts) => Verb::Conflicts,
            _ => return Ok(Goal::Prop(prop)),
        };
        let Prop::Holds(
            subject @ Expr {
                kind: ExprKind::Name(_) | ExprKind::Call { .. },
                ..
            },
        ) = prop
        else {
            return Err(self.error(
                Code::MalformedGoal,
                "a relation goal requires a name or application as its subject",
                "write `theory supports condition` or `theory(args) conflicts condition`",
            ));
        };
        self.advance();
        Ok(Goal::Relation {
            subject,
            verb,
            condition: self.expr()?,
        })
    }

    fn prop(&mut self) -> Parsed<Prop> {
        match self.current().kind {
            TokenKind::Kw(kw @ (Kw::Forall | Kw::Exists)) => {
                self.advance();
                let var = self.ident()?;
                self.expect_kw(Kw::In)?;
                let domain = self.domain()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let body = Box::new(self.nested(Self::prop)?);
                if kw == Kw::Forall {
                    Ok(Prop::Forall { var, domain, body })
                } else {
                    Ok(Prop::Exists { var, domain, body })
                }
            }
            TokenKind::Kw(Kw::As) => {
                self.advance();
                let var = self.ident()?;
                self.expect(TokenKind::Arrow, "`->`")?;
                let to = self.expr()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let lhs = self.expr()?;
                self.expect(TokenKind::Arrow, "`->`")?;
                let rhs = self.expr()?;
                Ok(Prop::Limit { var, to, lhs, rhs })
            }
            TokenKind::Kw(Kw::Invariant) => {
                self.advance();
                let target = self.path()?;
                self.expect_kw(Kw::Under)?;
                let open = self.expect(TokenKind::LParen, "`(`")?;
                let vars = self.list(Self::ident)?;
                self.close(TokenKind::RParen, "`)`", open)?;
                self.expect(TokenKind::Arrow, "`->`")?;
                let images_start = self.expect(TokenKind::LParen, "`(`")?;
                let images = self.list(Self::expr)?;
                let end = self.close(TokenKind::RParen, "`)`", images_start)?;
                if vars.len() != images.len() {
                    return Err(Box::new(Diagnostic::syntax_error(
                        Code::UnexpectedToken,
                        images_start.merge(end),
                        format!(
                            "invariant maps {} variables to {} images",
                            vars.len(),
                            images.len()
                        ),
                        "supply one image per variable",
                    )));
                }
                Ok(Prop::Invariant {
                    target,
                    vars,
                    images,
                })
            }
            TokenKind::Ident if self.at_word("ode") && self.next().kind == TokenKind::Ident => {
                self.advance();
                self.ode().map(|ode| Prop::Ode(Box::new(ode)))
            }
            _ => self.expr().map(Prop::Holds),
        }
    }

    fn ode(&mut self) -> Parsed<Ode> {
        let var = self.ident()?;
        self.expect_kw(Kw::In)?;
        let domain = self.domain()?;
        if !matches!(domain, Domain::Interval { .. }) {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::MalformedGoal,
                var.span,
                "an `ode` runs over an interval",
                "write `ode t in [t0, t1] { ... }`",
            )));
        }
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut inline = Vec::new();
        let equations = self.list(|p| {
            let state = p.ident()?;
            p.expect(TokenKind::Prime, "`'`")?;
            p.expect(TokenKind::Eq, "`=`")?;
            let rhs = p.expr()?;
            p.eat_word("from").ok_or_else(|| p.expected("`from`"))?;
            let initial = p.expr()?;
            let within = p.eat_word("within").map(|_| p.expr()).transpose()?;
            if p.eat_word("approx").is_some() {
                let value = p.expr()?;
                let bounds = p.ode_bounds()?;
                inline.push(OdeSurrogate {
                    state: state.clone(),
                    value,
                    bounds,
                });
            }
            Ok(OdeEquation {
                state,
                rhs,
                initial,
                within,
            })
        })?;
        self.close(TokenKind::RBrace, "`}`", open)?;
        let pieces = if inline.is_empty() {
            if !self.at_word("on") {
                return Err(self.expected("`on [a, b] { ... }` surrogate pieces"));
            }
            let mut pieces = Vec::new();
            while let Some(on) = self.eat_word("on") {
                let open = self.expect(TokenKind::LBracket, "`[`")?;
                let lo = self.expr()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let hi = self.expr()?;
                self.close(TokenKind::RBracket, "`]`", open)?;
                let open = self.expect(TokenKind::LBrace, "`{`")?;
                let surrogates = self.list(|p| {
                    let state = p.ident()?;
                    p.eat_word("approx").ok_or_else(|| p.expected("`approx`"))?;
                    let value = p.expr()?;
                    let bounds = p.ode_bounds()?;
                    Ok(OdeSurrogate {
                        state,
                        value,
                        bounds,
                    })
                })?;
                self.close(TokenKind::RBrace, "`}`", open)?;
                let bounds = self.ode_bounds()?;
                pieces.push(OdePiece {
                    on: Some(OdeSpan { lo, hi, span: on }),
                    surrogates,
                    bounds,
                });
            }
            pieces
        } else if inline.len() < equations.len() {
            let missing = equations
                .iter()
                .find(|eq| !inline.iter().any(|s| s.state.text == eq.state.text))
                .map_or(var.span, |eq| eq.state.span);
            return Err(Box::new(Diagnostic::syntax_error(
                Code::MalformedGoal,
                missing,
                "give every equation a surrogate with `approx`, or none and list the surrogates in `on [a, b] { ... }` pieces",
                "write `y' = F from y0 approx s` for each state",
            )));
        } else {
            let bounds = self.ode_bounds()?;
            if let Some(on) = self.eat_word("on") {
                return Err(Box::new(Diagnostic::syntax_error(
                    Code::MalformedGoal,
                    on,
                    "cannot combine inline `approx` surrogates with piecewise `on [a, b]` clauses",
                    "supply surrogates either inline on every equation or in `on [a, b] { ... }` pieces after `}`",
                )));
            }
            vec![OdePiece {
                on: None,
                surrogates: inline,
                bounds,
            }]
        };
        Ok(Ode {
            var,
            domain,
            equations,
            pieces,
        })
    }

    /// An optional `residual <= eps, error <= delta`.
    fn ode_bounds(&mut self) -> Parsed<Option<OdeBounds>> {
        if self.eat_word("residual").is_none() {
            return Ok(None);
        }
        self.expect(TokenKind::Le, "`<=`")?;
        let residual = self.expr()?;
        self.expect(TokenKind::Comma, "`,`")?;
        self.eat_word("error")
            .ok_or_else(|| self.expected("`error`"))?;
        self.expect(TokenKind::Le, "`<=`")?;
        let error = self.expr()?;
        Ok(Some(OdeBounds { residual, error }))
    }

    fn domain(&mut self) -> Parsed<Domain> {
        let lo_closed = match self.current().kind {
            TokenKind::LBracket => true,
            TokenKind::LParen => false,
            _ => return self.path().map(Domain::Family),
        };
        let open = self.advance();
        let lo = self.expr()?;
        self.expect(TokenKind::Comma, "`,`")?;
        let hi = self.expr()?;
        let hi_closed = match self.current().kind {
            TokenKind::RBracket => true,
            TokenKind::RParen => false,
            _ => return Err(self.unclosed("`]` or `)`", open)),
        };
        self.advance();
        Ok(Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        })
    }

    fn ty(&mut self) -> Parsed<Type> {
        self.ty_in(false)
    }

    fn ty_in(&mut self, artifact: bool) -> Parsed<Type> {
        if self.at_scaled_unit(false) {
            return Err(self.scaled_unit(false)?.1);
        }
        let head = self.unit_or_ident()?;
        if let Some(open) = self.eat(TokenKind::LBracket) {
            let element =
                artifact && matches!(head.text.as_str(), "Table" | "CSV" | "FITS" | "Matrix");
            let args = self.list(|parser| parser.type_arg_in(element))?;
            let end = self.close(TokenKind::RBracket, "`]`", open)?;
            let span = head.span.merge(end);
            return Ok(Type::Named {
                name: head,
                args,
                span,
            });
        }
        if self.is_unit_head(&head) {
            return self.unit(head, None).map(Type::Unit);
        }
        let span = head.span;
        Ok(Type::Named {
            name: head,
            args: Vec::new(),
            span,
        })
    }

    fn type_arg(&mut self) -> Parsed<TypeArg> {
        self.type_arg_in(false)
    }

    fn type_arg_in(&mut self, element: bool) -> Parsed<TypeArg> {
        if self.at_scaled_unit(element) {
            return match self.scaled_unit(element)? {
                (scaled, _) if element => Ok(TypeArg::Scaled(scaled)),
                (_, misplaced) => Err(misplaced),
            };
        }
        let head = self.unit_or_ident()?;
        if !self.at(TokenKind::Dot) && self.is_unit_head(&head) {
            self.unit(head, None).map(TypeArg::Unit)
        } else {
            self.path_tail(head).map(TypeArg::Name)
        }
    }

    fn at_scaled_unit(&self, element: bool) -> bool {
        let (number, after) = match self.current().kind {
            TokenKind::Minus if self.next().kind == TokenKind::Number => {
                (self.next(), self.lexed.tokens.get(self.cursor + 2))
            }
            TokenKind::Number => (self.current(), Some(self.next())),
            _ => return false,
        };
        (element && self.file.slice(number.span) != "1")
            || after.is_some_and(|after| {
                let word = self.file.slice(after.span);
                after.span.start != number.span.end
                    && !after.newline_before
                    && match after.kind {
                        TokenKind::Ident => word == "Dimensionless" || self.units.contains(word),
                        TokenKind::Number => word == "1",
                        _ => false,
                    }
            })
    }

    /// Parses `<scale> <unit>` and returns it with the diagnostic for a scale outside an artifact element type.
    fn scaled_unit(&mut self, element: bool) -> Parsed<(ScaledUnit, Box<Diagnostic>)> {
        let refuse = |span: Span, message: String, help: &str| {
            Box::new(Diagnostic::syntax_error(
                Code::InvalidScaledUnit,
                span,
                message,
                help,
            ))
        };
        let minus = self.eat(TokenKind::Minus);
        let number = self.advance();
        if let Some(error) = self.lexical_error_at(number.end, Code::MalformedNumber) {
            return Err(error);
        }
        let text = self.file.slice(number);
        let scale = decimal(text).ok_or_else(|| {
            Box::new(Diagnostic::syntax_error(
                Code::MalformedNumber,
                number,
                "decimal exponent is out of range",
                "use a decimal whose normalized exponent fits in a signed 32-bit integer",
            ))
        })?;
        let shown = minus.map_or(number, |minus| minus.merge(number));
        let shown_text = self.file.slice(shown).to_owned();
        if element && (minus.is_some() || scale.digits == "0") {
            return Err(refuse(
                shown,
                format!("a column scale must be positive, found `{shown_text}`"),
                "write the positive factor printed in the source, such as `1e-8 erg/cm^2/s`",
            ));
        }
        if self.at(TokenKind::Star) {
            let star = self.current().span;
            let mut error = refuse(
                star,
                format!("unexpected `*` after the scale `{shown_text}`"),
                "write a scaled unit as the scale, a space and the unit, as in `1e-8 erg/cm^2/s`",
            );
            error.fix = Some(Fix {
                span: Span::new(star.file, number.end, self.next().span.start),
                replacement: " ".into(),
                machine_applicable: true,
            });
            return Err(error);
        }
        let current = self.current();
        let unit_follows = !current.newline_before
            && current.span.start != number.end
            && (current.kind == TokenKind::Ident
                || (current.kind == TokenKind::Number
                    && self.file.slice(current.span) == "1"
                    && self.next().kind == TokenKind::Slash
                    && self.next().span.start == current.span.end));
        if !unit_follows {
            return Err(refuse(
                number,
                format!("expected a unit or `Dimensionless` after the scale `{shown_text}`"),
                "write `1e-9 Dimensionless` for a scaled dimensionless column or `1e-8 erg/cm^2/s` for a unitful one",
            ));
        }
        let unit = if self.file.slice(current.span) == "Dimensionless" {
            self.advance();
            None
        } else {
            let head = self.unit_or_ident()?;
            Some(self.unit(head, None)?)
        };
        let span = self.through(shown);
        let plain = unit
            .as_ref()
            .map_or_else(|| "Dimensionless".to_owned(), format::unit_text);
        let misplaced = refuse(
            span,
            "a scaled unit is allowed only in a `Table`, `CSV`, `FITS` or `Matrix` artifact's element types".into(),
            &format!("use `{plain}` here; a scaled artifact column converts to it when read"),
        );
        Ok((ScaledUnit { scale, unit, span }, misplaced))
    }

    fn unit_or_ident(&mut self) -> Parsed<Ident> {
        if self.at(TokenKind::Number) && self.file.slice(self.current().span) == "1" {
            Ok(self.word())
        } else {
            self.ident()
        }
    }

    fn is_unit_head(&self, head: &Ident) -> bool {
        self.units.contains(&head.text)
            || self.at(TokenKind::Caret)
            || self.unit_operator(head.span).is_some()
    }

    fn unit_operator(&self, last: Span) -> Option<bool> {
        let current = self.current();
        let next = self.next();
        if current.span.start != last.end
            || next.span.start != current.span.end
            || next.kind != TokenKind::Ident
        {
            return None;
        }
        match current.kind {
            TokenKind::Star => Some(false),
            TokenKind::Slash => Some(true),
            _ => None,
        }
    }

    fn unit(&mut self, first: Ident, quantity: Option<Span>) -> Parsed<UnitExpr> {
        let start = first.span;
        let first = self.unit_factor(first, false, quantity)?;
        self.unit_tail(start, first)
    }

    fn unit_tail(&mut self, start: Span, first: (Ident, i8)) -> Parsed<UnitExpr> {
        let mut factors = vec![first];
        while let Some(dividing) = self.unit_operator(self.through(start)) {
            self.advance();
            let factor = self.word();
            factors.push(self.unit_factor(factor, dividing, None)?);
        }
        Ok(UnitExpr {
            factors,
            span: self.through(start),
        })
    }

    fn unit_factor(
        &mut self,
        symbol: Ident,
        dividing: bool,
        quantity: Option<Span>,
    ) -> Parsed<(Ident, i8)> {
        if !self.units.contains(&symbol.text) {
            let mut error = Diagnostic::syntax_error(
                Code::UnknownUnit,
                symbol.span,
                format!("unknown unit `{}`", symbol.text),
                match symbol.text.as_str() {
                    "Ω" => "write `Ohm` for the unit of resistance or insert `*` to multiply by the variable `Ω`",
                    "μ" => "use `u` in a unit such as `um` or insert `*` to multiply by the variable `μ`",
                    _ => "run `plumb list units` or `plumb doc language` to see the selected library’s units. If this is a variable, insert `*` to multiply by it",
                },
            ).with_suggestion(&symbol.text, self.units.0.iter().map(String::as_str));
            if let Some(number) = quantity {
                error.fix = Some(Fix {
                    span: Span::new(number.file, number.end, symbol.span.start),
                    replacement: " * ".into(),
                    machine_applicable: false,
                });
            }
            return Err(Box::new(error));
        }
        if let Some(uses) = &mut self.unit_uses
            && !UnitSymbols::default().contains(&symbol.text)
        {
            uses.entry(self.file.slice(symbol.span))
                .or_insert_with(|| symbol.clone());
        }
        let mut exponent = 1;
        if self.at(TokenKind::Caret) {
            self.require_touching(symbol.span)?;
            let caret = self.advance();
            self.require_touching(caret)?;
            let minus = self.eat(TokenKind::Minus);
            if let Some(minus) = minus {
                self.require_touching(minus)?;
            }
            let (span, text) = self.integer_text()?;
            let parsed = text
                .parse::<i16>()
                .ok()
                .map(|n| if minus.is_some() { -n } else { n });
            let parsed = parsed.map(|n| if dividing { -n } else { n });
            exponent = parsed.and_then(|n| i8::try_from(n).ok()).ok_or_else(|| {
                Box::new(Diagnostic::syntax_error(
                    Code::MalformedNumber,
                    span,
                    "unit exponent is out of range",
                    "use a signed unit exponent between -128 and 127 after applying division",
                ))
            })?;
        } else if dividing {
            exponent = -1;
        }
        Ok((symbol, exponent))
    }

    fn require_touching(&self, previous: Span) -> Parsed<()> {
        let next = self.current().span;
        if previous.end == next.start {
            return Ok(());
        }
        let mut error = self.error(
            Code::LooseUnit,
            "spaces separate a unit from its exponent",
            "write `2 kpc^2` for a unit exponent or `(2 kpc)^2` to raise the quantity to a power",
        );
        let gap = Span::new(next.file, previous.end, next.start);
        if self.file.slice(gap).chars().all(char::is_whitespace) {
            error.fix = Some(Fix {
                span: gap,
                replacement: String::new(),
                machine_applicable: false,
            });
        }
        Err(error)
    }

    fn expr(&mut self) -> Parsed<Expr> {
        Ok(self.expr_bp(0)?.expr)
    }

    fn expr_bp(&mut self, min_bp: u8) -> Parsed<ExprTree> {
        self.nested(|parser| parser.pratt(min_bp))
    }

    fn pratt(&mut self, min_bp: u8) -> Parsed<ExprTree> {
        let mut lhs = match self.current().kind {
            TokenKind::Kw(Kw::If) => {
                let start = self.advance();
                let guard = self.expr_bp(0)?;
                self.expect_kw(Kw::Then)?;
                let yes = self.expr_bp(0)?;
                self.expect_kw(Kw::Else)?;
                let no = self.expr_bp(0)?;
                let span = start.merge(no.expr.span);
                self.tree(
                    ExprKind::If {
                        guard: Box::new(guard.expr),
                        yes: Box::new(yes.expr),
                        no: Box::new(no.expr),
                    },
                    span,
                    1 + guard.height.max(yes.height).max(no.height),
                )?
            }
            TokenKind::Kw(Kw::Let) => {
                let start = self.advance();
                let var = self.ident()?;
                self.expect(TokenKind::Eq, "`=`")?;
                let value = self.expr_bp(0)?;
                self.expect_kw(Kw::In)?;
                let body = self.expr_bp(0)?;
                let span = start.merge(body.expr.span);
                self.tree(
                    ExprKind::Let {
                        var,
                        value: Box::new(value.expr),
                        body: Box::new(body.expr),
                    },
                    span,
                    1 + value.height.max(body.height),
                )?
            }
            TokenKind::Minus => self.unary(UnOp::Neg)?,
            TokenKind::Kw(Kw::Not) => self.unary(UnOp::Not)?,
            _ => self.postfix()?,
        };
        loop {
            if min_bp <= CMP_BP && comparison(self.current().kind).is_some() {
                lhs = self.chain(lhs)?;
                continue;
            }
            let Some(op) = infix(self.current().kind) else {
                break;
            };
            let (_, left_bp, right_bp) = binary_spec(op);
            if left_bp < min_bp {
                break;
            }
            self.advance();
            let rhs = self.expr_bp(right_bp)?;
            let span = lhs.expr.span.merge(rhs.expr.span);
            lhs = self.tree(
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs.expr),
                    rhs: Box::new(rhs.expr),
                },
                span,
                lhs.height.max(rhs.height) + 1,
            )?;
        }
        Ok(lhs)
    }

    fn unary(&mut self, op: UnOp) -> Parsed<ExprTree> {
        let start = self.advance();
        let operand = self.expr_bp(unary_spec(op).1)?;
        let span = start.merge(operand.expr.span);
        self.tree(
            ExprKind::Unary {
                op,
                operand: Box::new(operand.expr),
            },
            span,
            operand.height + 1,
        )
    }

    fn chain(&mut self, first: ExprTree) -> Parsed<ExprTree> {
        let mut links = Vec::new();
        let mut span = first.expr.span;
        let mut height = first.height;
        let mut direction: Option<(bool, Span)> = None;
        while let Some(op) = comparison(self.current().kind) {
            if let Some(ascending) = cmp_direction(op) {
                if let Some((first_ascending, first_op)) = direction
                    && first_ascending != ascending
                {
                    let mut error = self.error(
                        Code::MixedChain,
                        "comparison chain changes direction",
                        "write an ascending or descending chain, or separate comparisons with `and`",
                    );
                    error.secondary.push(Label {
                        span: first_op,
                        text: "direction established here".into(),
                    });
                    return Err(error);
                }
                direction.get_or_insert((ascending, self.current().span));
            }
            self.advance();
            let rhs = self.expr_bp(CMP_BP + 1)?;
            span = span.merge(rhs.expr.span);
            height = height.max(rhs.height);
            links.push((op, rhs.expr));
        }
        self.tree(
            ExprKind::Chain {
                first: Box::new(first.expr),
                links,
            },
            span,
            height + 1,
        )
    }

    fn postfix(&mut self) -> Parsed<ExprTree> {
        let mut base = self.atom()?;
        while let Some(open) = self.eat(TokenKind::LBracket) {
            if self.at(TokenKind::Str) {
                let column = self.string()?;
                if let ExprKind::Subscript { base: table, index } = base.expr.kind {
                    base.expr.kind = ExprKind::RowIndex { table, index };
                }
                let end = self.close(TokenKind::RBracket, "`]`", open)?;
                let span = base.expr.span.merge(end);
                base = self.tree(
                    ExprKind::Index {
                        base: Box::new(base.expr),
                        column,
                    },
                    span,
                    base.height + 1,
                )?;
                continue;
            }
            let index = self.expr_bp(0)?;
            let end = self.close(TokenKind::RBracket, "`]`", open)?;
            let span = base.expr.span.merge(end);
            base = self.tree(
                ExprKind::Subscript {
                    base: Box::new(base.expr),
                    index: Box::new(index.expr),
                },
                span,
                base.height.max(index.height) + 1,
            )?;
        }
        Ok(base)
    }

    fn atom(&mut self) -> Parsed<ExprTree> {
        match self.current().kind {
            TokenKind::Hole => {
                let span = self.advance();
                self.holes.push(span);
                Ok(ExprTree::leaf(ExprKind::Hole(span), span))
            }
            TokenKind::Number => self.number(),
            TokenKind::LBracket => {
                let open = self.advance();
                let mut height = 0;
                let items = if self.at(TokenKind::RBracket) {
                    Vec::new()
                } else {
                    self.list(|parser| {
                        let item = parser.expr_bp(0)?;
                        height = height.max(item.height);
                        Ok(item.expr)
                    })?
                };
                let end = self.close(TokenKind::RBracket, "`]`", open)?;
                self.tree(ExprKind::Array(items), open.merge(end), height + 1)
            }
            TokenKind::Str => {
                let StrLit { value, span } = self.string()?;
                Ok(ExprTree::leaf(ExprKind::Str(value), span))
            }
            TokenKind::Ident => {
                let path = self.path()?;
                if let Some(open) = self.eat(TokenKind::LParen) {
                    self.call(path, open)
                } else {
                    let span = path.span;
                    Ok(ExprTree::leaf(ExprKind::Name(path), span))
                }
            }
            TokenKind::LParen => {
                let open = self.advance();
                let mut expr = self.expr_bp(0)?;
                let end = self.close(TokenKind::RParen, "`)`", open)?;
                expr.expr.span = open.merge(end);
                Ok(expr)
            }
            _ => Err(self.expected("an expression")),
        }
    }

    fn call(&mut self, callee: Path, open: Span) -> Parsed<ExprTree> {
        let start = callee.span;
        if callee.dotted() == "deriv" {
            let id = self.ident()?;
            let var = Path {
                declaration: false,
                span: id.span,
                segments: vec![id],
            };
            self.expect(TokenKind::Comma, "`,`")?;
            let body = self.expr_bp(0)?;
            let end = self.close(TokenKind::RParen, "`)`", open)?;
            return self.tree(
                ExprKind::Deriv {
                    var,
                    body: Box::new(body.expr),
                },
                start.merge(end),
                1 + body.height,
            );
        }
        let (kind, height) =
            if self.at(TokenKind::Ident) && self.next().kind == TokenKind::Kw(Kw::In) {
                let var = self.ident()?;
                self.expect_kw(Kw::In)?;
                let over = self.expr_bp(0)?;
                if callee.dotted() == "lookup" {
                    self.expect_word("where")?;
                    let predicate = self.expr_bp(0)?;
                    self.expect(TokenKind::Comma, "`,`")?;
                    let body = self.expr_bp(0)?;
                    let end = self.close(TokenKind::RParen, "`)`", open)?;
                    return self.tree(
                        ExprKind::Lookup {
                            var,
                            table: Box::new(over.expr),
                            predicate: Box::new(predicate.expr),
                            body: Box::new(body.expr),
                        },
                        start.merge(end),
                        over.height.max(predicate.height).max(body.height) + 1,
                    );
                }
                self.expect(TokenKind::Comma, "`,`")?;
                let body = self.expr_bp(0)?;
                (
                    ExprKind::Fold {
                        op: callee,
                        var,
                        over: Box::new(over.expr),
                        body: Box::new(body.expr),
                    },
                    over.height.max(body.height),
                )
            } else {
                let mut height = 0;
                let args = if self.at(TokenKind::RParen) {
                    Vec::new()
                } else {
                    self.list(|parser| {
                        let name =
                            if parser.at(TokenKind::Ident) && parser.next().kind == TokenKind::Eq {
                                let name = parser.ident()?;
                                parser.advance();
                                Some(name)
                            } else {
                                None
                            };
                        let value = parser.expr_bp(0)?;
                        height = height.max(value.height);
                        Ok(Arg {
                            name,
                            value: value.expr,
                        })
                    })?
                };
                (ExprKind::Call { callee, args }, height)
            };
        let span = start.merge(self.close(TokenKind::RParen, "`)`", open)?);
        self.tree(kind, span, height + 1)
    }

    fn tree(&self, kind: ExprKind, span: Span, height: u16) -> Parsed<ExprTree> {
        if height > 192 {
            return Err(Box::new(Diagnostic::syntax_error(
                Code::UnexpectedToken,
                span,
                "expression nesting limit exceeded",
                "split this expression into named definitions",
            )));
        }
        Ok(ExprTree {
            expr: Expr { kind, span },
            height,
        })
    }

    fn reciprocal_suffix(&self, number: Span) -> bool {
        let start = self.current();
        if start.newline_before || start.span.start == number.end {
            return false;
        }
        let explicit_one = start.kind == TokenKind::Number && self.file.slice(start.span) == "1";
        let offset = self.cursor + usize::from(explicit_one);
        let [slash, symbol, after, ..] = &self.lexed.tokens[offset..] else {
            return false;
        };
        slash.kind == TokenKind::Slash
            && (!explicit_one || start.span.end == slash.span.start)
            && slash.span.end == symbol.span.start
            && symbol.kind == TokenKind::Ident
            && self.units.contains(self.file.slice(symbol.span))
            && !matches!(
                after.kind,
                TokenKind::Dot | TokenKind::LParen | TokenKind::LBracket
            )
    }

    fn number(&mut self) -> Parsed<ExprTree> {
        let start = self.advance();
        if let Some(error) = self.lexical_error_at(start.end, Code::MalformedNumber) {
            return Err(error);
        }
        let value = decimal(self.file.slice(start)).ok_or_else(|| {
            Box::new(Diagnostic::syntax_error(
                Code::MalformedNumber,
                start,
                "decimal exponent is out of range",
                "use a decimal whose normalized exponent fits in a signed 32-bit integer",
            ))
        })?;
        if self.reading_sigma {
            return Ok(ExprTree::leaf(ExprKind::Number(value), start));
        }
        if self.reciprocal_suffix(start) {
            let unit_start = self.current().span;
            self.eat(TokenKind::Number);
            self.advance(); // slash
            let symbol = self.word();
            let first = self.unit_factor(symbol, true, None)?;
            let unit = self.unit_tail(unit_start, first)?;
            let span = start.merge(unit.span);
            return Ok(ExprTree::leaf(ExprKind::Quantity { value, unit }, span));
        }
        if !self.at(TokenKind::Ident)
            || self.current().newline_before
            || self.at_benchmark()
            || self.follows_scope_cut()
            || follows_number(self.file.slice(self.current().span))
        {
            return Ok(ExprTree::leaf(ExprKind::Number(value), start));
        }

        let symbol = self.ident()?;
        if self.at(TokenKind::LParen) {
            let mut error = Diagnostic::syntax_error(
                Code::Juxtaposition,
                symbol.span,
                "a number cannot be followed directly by a function application",
                "insert `*` between the number and the call",
            );
            error.fix = Some(Fix {
                span: Span::new(start.file, start.end, symbol.span.start),
                replacement: " * ".into(),
                machine_applicable: true,
            });
            return Err(Box::new(error));
        }
        let unit = self.unit(symbol, Some(start))?;
        let span = start.merge(unit.span);
        Ok(ExprTree::leaf(ExprKind::Quantity { value, unit }, span))
    }
}

fn is_unitless_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Number(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => is_unitless_literal(operand),
        _ => false,
    }
}

fn has_quantity_unit(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Quantity { .. } => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => has_quantity_unit(operand),
        _ => false,
    }
}

fn apply_unit(mut expr: Expr, unit: &UnitExpr) -> Expr {
    expr.kind = match expr.kind {
        ExprKind::Number(value) => ExprKind::Quantity {
            value,
            unit: unit.clone(),
        },
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => ExprKind::Unary {
            op: UnOp::Neg,
            operand: Box::new(apply_unit(*operand, unit)),
        },
        _ => {
            let one = Expr {
                kind: ExprKind::Quantity {
                    value: decimal("1").unwrap(),
                    unit: unit.clone(),
                },
                span: unit.span,
            };
            return Expr {
                span: expr.span,
                kind: ExprKind::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(expr),
                    rhs: Box::new(one),
                },
            };
        }
    };
    expr
}

struct ExprTree {
    expr: Expr,
    height: u16,
}

impl ExprTree {
    fn leaf(kind: ExprKind, span: Span) -> Self {
        Self {
            expr: Expr { kind, span },
            height: 1,
        }
    }
}

pub(crate) fn decimal(text: &str) -> Option<Decimal> {
    let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{fraction}");
    let significant = digits.trim_start_matches('0');
    if significant.is_empty() {
        return Some(Decimal {
            scientific: text.contains(['e', 'E']).then(|| text.into()),
            digits: "0".into(),
            exp10: 0,
        });
    }
    let trimmed = significant.trim_end_matches('0');
    let trailing = (significant.len() - trimmed.len()) as i64;
    let exp10 = exponent
        .parse::<i64>()
        .ok()?
        .checked_add(trailing - fraction.len() as i64)?
        .try_into()
        .ok()?;
    Some(Decimal {
        scientific: text.contains(['e', 'E']).then(|| text.into()),
        digits: trimmed.into(),
        exp10,
    })
}

const CMP_BP: u8 = 40;
const POSTFIX_BP: u8 = 90;

fn binary_spec(op: BinOp) -> (&'static str, u8, u8) {
    match op {
        BinOp::Or => ("or", 10, 11),
        BinOp::And => ("and", 20, 21),
        BinOp::Add => ("+", 50, 51),
        BinOp::Sub => ("-", 50, 51),
        BinOp::Mul => ("*", 60, 61),
        BinOp::Div => ("/", 60, 61),
        BinOp::Pow => ("^", 80, 79),
    }
}

fn unary_spec(op: UnOp) -> (&'static str, u8) {
    match op {
        UnOp::Neg => ("neg", 70),
        UnOp::Not => ("not", 30),
    }
}

fn infix(token: TokenKind) -> Option<BinOp> {
    Some(match token {
        TokenKind::Kw(Kw::Or) => BinOp::Or,
        TokenKind::Kw(Kw::And) => BinOp::And,
        TokenKind::Plus => BinOp::Add,
        TokenKind::Minus => BinOp::Sub,
        TokenKind::Star => BinOp::Mul,
        TokenKind::Slash => BinOp::Div,
        TokenKind::Caret => BinOp::Pow,
        _ => return None,
    })
}

fn comparison(token: TokenKind) -> Option<CmpOp> {
    Some(match token {
        TokenKind::EqEq => CmpOp::Eq,
        TokenKind::NotEq => CmpOp::Ne,
        TokenKind::Lt => CmpOp::Lt,
        TokenKind::Le => CmpOp::Le,
        TokenKind::Gt => CmpOp::Gt,
        TokenKind::Ge => CmpOp::Ge,
        _ => return None,
    })
}

fn cmp_spelling(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

fn cmp_direction(op: CmpOp) -> Option<bool> {
    match op {
        CmpOp::Lt | CmpOp::Le => Some(true),
        CmpOp::Gt | CmpOp::Ge => Some(false),
        CmpOp::Eq | CmpOp::Ne => None,
    }
}
