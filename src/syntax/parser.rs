use crate::domain::units::is_known_unit;
use crate::syntax::ast::*;
use crate::syntax::diag::{Code, Diagnostic, Fix, Label};
use crate::syntax::lexer::{Kw, Lexed, Token, TokenKind, lex};
use crate::syntax::span::{SourceFile, Span, Spanned};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parse {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn parse(file: &SourceFile) -> Parse {
    let mut parser = Parser::new(file);
    let mut imports = Vec::new();
    let mut items = Vec::new();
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
            parser.group(&mut children).map(Some)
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
            groups,
            imports,
            items,
            comments: parser.lexed.comments,
        },
        diagnostics,
    }
}

pub fn parse_expr(file: &SourceFile) -> (Expr, Vec<Diagnostic>) {
    let mut parser = Parser::new(file);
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
    (expr, parser.finish_diagnostics())
}

type Parsed<T> = Result<T, Box<Diagnostic>>;

struct Parser<'a> {
    file: &'a SourceFile,
    lexed: Lexed,
    errors: Vec<Diagnostic>,
    cursor: usize,
    nesting: usize,
    reading_sigma: bool,
}

impl<'a> Parser<'a> {
    fn new(file: &'a SourceFile) -> Self {
        Self {
            file,
            lexed: lex(file),
            errors: Vec::new(),
            cursor: 0,
            nesting: 0,
            reading_sigma: false,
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

    fn eat_word(&mut self, word: &str) -> Option<Span> {
        (self.at(TokenKind::Ident) && self.file.slice(self.current().span) == word)
            .then(|| self.advance())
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
        Ok(Path { segments, span })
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
        let path = self.path()?;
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
        let kind = self.current().kind;
        if !matches!(kind, TokenKind::Kw(kw) if kw.starts_item() && kw != Kw::Import) {
            return Err(self.expected_item());
        }
        let start = self.advance();
        match kind {
            TokenKind::Kw(Kw::Assumption) => {
                let name = self.path()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let kind = self.ident()?;
                let statement = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                let discharge = if self.eat_word("states").is_some() {
                    let states = self.prop()?;
                    self.expect_word("discharged")?;
                    self.expect_kw(Kw::By)?;
                    Some(Box::new(Discharge {
                        states,
                        claim: self.path()?,
                    }))
                } else {
                    None
                };
                Ok(ItemKind::Assumption {
                    discharge,
                    name,
                    kind,
                    statement,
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
            TokenKind::Kw(Kw::Prediction) => self.observable(Layer::Prediction),
            TokenKind::Kw(Kw::Theory) => self.theory(children),
            TokenKind::Kw(Kw::Def) => self.def().map(ItemKind::Def),
            TokenKind::Kw(Kw::Audit) => {
                let theory = self.path()?;
                self.expect_kw(Kw::Against)?;
                Ok(ItemKind::Audit {
                    theory,
                    scope: self.path()?,
                })
            }
            TokenKind::Kw(Kw::Condition) => {
                let name = self.ident()?;
                let params = self.params()?;
                self.expect(TokenKind::Eq, "`=`")?;
                let body = self.prop()?;
                Ok(ItemKind::Condition { name, params, body })
            }
            TokenKind::Kw(Kw::Claim) => {
                let name = self.ident()?;
                self.expect(TokenKind::Colon, "`:`")?;
                let goal = self.goal()?;
                let header = self.through(start);
                let judges = self.judges()?;
                let method = self.method(header)?;
                Ok(ItemKind::Claim {
                    name,
                    goal,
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
                let method = self.method(header)?;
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
                let ty = self.optional_type(name.span)?;
                let doc = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                Ok(ItemKind::Role { name, ty, doc })
            }
            TokenKind::Kw(Kw::Rule) => self.rule(),
            _ => Err(self.expected_item()),
        }
    }

    fn group(&mut self, items: &mut Vec<Item>) -> Parsed<String> {
        let roles = self.eat_kw(Kw::Roles).is_some();
        let prefix = if roles {
            self.path()?
        } else {
            self.expect_kw(Kw::Assumptions)?;
            let kind = self.ident()?;
            Path {
                span: kind.span,
                segments: vec![kind],
            }
        };
        let header = format!(
            "{} {}",
            if roles { "roles" } else { "assumptions" },
            prefix.dotted()
        );
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let start = self.current().span;
            let kind = if roles {
                let entry = self.ident()?;
                let ty = self.optional_type(entry.span)?;
                let mut segments = prefix.segments.clone();
                segments.push(entry);
                let doc = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                ItemKind::Role {
                    name: Path {
                        segments,
                        span: start,
                    },
                    ty,
                    doc,
                }
            } else {
                let name = self.path()?;
                let statement = self.at(TokenKind::Str).then(|| self.string()).transpose()?;
                ItemKind::Assumption {
                    name,
                    kind: prefix.segments[0].clone(),
                    statement,
                    discharge: None,
                }
            };
            items.push(Item {
                kind,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(header)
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
        let (name, ty) = self.typed_name()?;
        let mut pins = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        loop {
            let tag = if self.at(TokenKind::Ident) && self.file.slice(self.current().span) == "from"
            {
                "from"
            } else {
                match self.current().kind {
                    TokenKind::Kw(Kw::Axes) => "axes",
                    TokenKind::Kw(Kw::Rows) => "rows",
                    TokenKind::Kw(Kw::Includes) => "includes",
                    _ => break,
                }
            };
            if !seen.insert(tag) {
                return Err(self.error(
                    Code::DuplicateClause,
                    format!("duplicate `{tag}` pin"),
                    "keep one pin of each kind on this artifact",
                ));
            }
            let start = self.advance();
            let node = match tag {
                "from" => Pin::From(self.string()?),
                "axes" => Pin::Axes(self.path()?),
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
            | Kw::Assuming),
        ) = self.current().kind
        {
            if open.is_none() && (kw != Kw::Assuming || stages.len() > 2) {
                break;
            }
            let start = self.advance();
            let node = match kw {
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
            "use `mask covariate`, `censor`, `truncate observed`, or `truncate latent`",
        ))
    }

    fn theory(&mut self, predictions: &mut Vec<Item>) -> Parsed<ItemKind> {
        let name = self.ident()?;
        let extends = self.eat_kw(Kw::Extends).map(|_| self.path()).transpose()?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let start = self.current().span;
            let node = if self.eat_kw(Kw::Predict).is_some() {
                let kind = self.predict(&name)?;
                predictions.push(Item {
                    kind,
                    span: self.through(start),
                });
                continue;
            } else if self.eat_kw(Kw::Assume).is_some() {
                Member::Assume(self.list(Self::path)?)
            } else if self.eat_kw(Kw::Def).is_some() {
                Member::Def(self.def()?)
            } else {
                let name = self.ident()?;
                let typed = self.at(TokenKind::Colon);
                let mut ty = self.optional_type(name.span)?;
                let bounds = if self.eat_kw(Kw::In).is_some() {
                    let bracket = self.expect(TokenKind::LBracket, "`[`")?;
                    let mut lo = self.expr()?;
                    self.expect(TokenKind::Comma, "`,`")?;
                    let mut hi = self.expr()?;
                    self.close(TokenKind::RBracket, "`]`", bracket)?;
                    let trailing = !typed
                        && !self.current().newline_before
                        && is_known_unit(self.file.slice(self.current().span));
                    if trailing {
                        let symbol = self.unit_or_ident()?;
                        ty = Type::Unit(self.unit(symbol, None)?);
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
                Member::Param(Param { name, ty, bounds })
            };
            members.push(Spanned {
                node,
                span: self.through(start),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(ItemKind::Theory {
            name,
            extends,
            members,
        })
    }

    fn def(&mut self) -> Parsed<Def> {
        let name = self.ident()?;
        let params = self.params()?;
        let ty = self.eat(TokenKind::Colon).map(|_| self.ty()).transpose()?;
        self.expect(TokenKind::Eq, "`=`")?;
        let body = self.expr()?;
        Ok(Def {
            name,
            params,
            ty,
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
                    bounds: None,
                })
            })?
        };
        self.close(TokenKind::RParen, "`)`", open)?;
        Ok(params)
    }

    fn arm(&mut self, label: Path) -> Parsed<Arm> {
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
        Ok(Arm {
            label,
            binders,
            body,
            span: self.through(start),
        })
    }

    fn arms(&mut self) -> Parsed<Vec<Arm>> {
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        loop {
            let label = self.path()?;
            arms.push(self.arm(label)?);
            if self.at(TokenKind::Eof) || self.at(TokenKind::RBrace) {
                break;
            }
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(arms)
    }

    fn predict(&mut self, theory: &Ident) -> Parsed<ItemKind> {
        let head = self.at(TokenKind::Ident).then(|| self.path()).transpose()?;
        let grouped = self.at(TokenKind::Kw(Kw::Assuming)) || self.at(TokenKind::LBrace);
        let (arms, grants, id) = if grouped {
            let grants = self.assumption_clause(Kw::Assuming)?;
            let arms = self.arms()?;
            let id = head.unwrap_or_else(|| arms[0].label.clone());
            (arms, grants, id)
        } else {
            let label = head.ok_or_else(|| self.expected("a prediction role"))?;
            let arm = self.arm(label.clone())?;
            (vec![arm], self.assumption_clause(Kw::Assuming)?, label)
        };
        let name = Ident {
            text: format!("{}.{}", theory.text, id.dotted()),
            span: id.span,
        };
        Ok(ItemKind::Predict {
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
        let arms = if self.at(TokenKind::Eq) {
            let [target] = targets.as_slice() else {
                return Err(self.expected("a braced body for multiple targets"));
            };
            let start = self.current().span;
            let mut arm = self.arm(target.clone())?;
            arm.span = self.through(start);
            vec![arm]
        } else {
            self.arms()?
        };
        Ok(ItemKind::Rule {
            name,
            inputs,
            targets,
            requires,
            grants,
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

    fn scope(&mut self) -> Parsed<ItemKind> {
        let name = self.path()?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut entries = Vec::new();
        while let TokenKind::Kw(kw @ (Kw::Check | Kw::Open)) = self.current().kind {
            let start = self.advance();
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
                    self.expect_kw(Kw::Accept)?;
                    let mut accept = self.list(Self::expr)?;
                    while self.eat_kw(Kw::Accept).is_some() {
                        accept.extend(self.list(Self::expr)?);
                    }
                    ScopeEntry::AuditBlock {
                        name: name.clone(),
                        observed,
                        accept,
                        after: self.after()?,
                    }
                }
                Kw::Check => ScopeEntry::Obligation {
                    target: path,
                    after: self.after()?,
                },
                _ => ScopeEntry::Open {
                    name: path,
                    phenomenon: self.string()?,
                },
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
                        && self.file.slice(self.current().span) != "from"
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

    fn binding(&mut self, interval: bool) -> Parsed<Binding> {
        let name = self.ident()?;
        if interval && self.eat_kw(Kw::In).is_some() {
            let open = self.expect(TokenKind::LBracket, "`[`")?;
            let lo = self.expr()?;
            self.expect(TokenKind::Comma, "`,`")?;
            let hi = self.expr()?;
            self.close(TokenKind::RBracket, "`]`", open)?;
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

    fn method(&mut self, header: Span) -> Parsed<Method> {
        let start = self.eat_kw(Kw::By).ok_or_else(|| {
            Box::new(Diagnostic::syntax_error(
                Code::MissingClause,
                header,
                "missing verification method",
                "end the declaration with `by method`",
            ))
        })?;
        let name = self.ident()?;
        let arg = if self.current().newline_before {
            None
        } else {
            match self.current().kind {
                TokenKind::Ident
                    if name.text == "lean" && self.file.slice(self.current().span) == "theorem" =>
                {
                    self.advance();
                    let theorem = self.path()?;
                    self.expect_word("from")?;
                    self.expect_word("lake")?;
                    let project = self.string()?;
                    self.expect_word("module")?;
                    Some(MethodArg::Lake {
                        theorem,
                        project,
                        module: self.path()?,
                    })
                }
                TokenKind::Ident => Some(MethodArg::Path(self.path()?)),
                TokenKind::Str => Some(MethodArg::Str(self.string()?)),
                _ => None,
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
            _ => self.expr().map(Prop::Holds),
        }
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
        let head = self.unit_or_ident()?;
        if let Some(open) = self.eat(TokenKind::LBracket) {
            let args = self.list(Self::type_arg)?;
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
        let head = self.unit_or_ident()?;
        if !self.at(TokenKind::Dot) && self.is_unit_head(&head) {
            self.unit(head, None).map(TypeArg::Unit)
        } else {
            self.path_tail(head).map(TypeArg::Name)
        }
    }

    fn unit_or_ident(&mut self) -> Parsed<Ident> {
        if self.at(TokenKind::Number) && self.file.slice(self.current().span) == "1" {
            Ok(self.word())
        } else {
            self.ident()
        }
    }

    fn is_unit_head(&self, head: &Ident) -> bool {
        is_known_unit(&head.text)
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
        if !is_known_unit(&symbol.text) {
            let mut error = Diagnostic::syntax_error(
                Code::UnknownUnit,
                symbol.span,
                format!("unknown unit `{}`", symbol.text),
                "use a known unit symbol or insert `*` to multiply by a variable",
            );
            if let Some(number) = quantity {
                error.fix = Some(Fix {
                    span: Span::new(number.file, number.end, symbol.span.start),
                    replacement: " * ".into(),
                    machine_applicable: false,
                });
            }
            return Err(Box::new(error));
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
            let column = self.string()?;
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
        }
        Ok(base)
    }

    fn atom(&mut self) -> Parsed<ExprTree> {
        match self.current().kind {
            TokenKind::Number => self.number(),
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
            && is_known_unit(self.file.slice(symbol.span))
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
            || self.file.slice(self.current().span) == "after"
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

fn decimal(text: &str) -> Option<Decimal> {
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

pub fn dump(module: &Module) -> String {
    sexpr(
        "module",
        module
            .imports
            .iter()
            .map(dump_import)
            .chain(module.items.iter().map(|item| dump_item(&item.kind))),
    )
}

fn dump_import(import: &Import) -> String {
    sexpr(
        "import",
        std::iter::once(import.path.dotted()).chain((!import.items.is_empty()).then(|| {
            sexpr(
                "items",
                import.items.iter().map(|item| match &item.alias {
                    Some(alias) => sexpr("as", [item.name.text.clone(), alias.text.clone()]),
                    None => item.name.text.clone(),
                }),
            )
        })),
    )
}

pub fn dump_binding(binding: &Binding) -> String {
    match &binding.value {
        BindingValue::Exact(value) => sexpr("=", [binding.name.text.clone(), dump_expr(value)]),
        BindingValue::Interval { lo, hi } => sexpr(
            "in",
            [binding.name.text.clone(), dump_expr(lo), dump_expr(hi)],
        ),
    }
}

pub fn dump_expr(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Number(decimal) => decimal_text(decimal),
        ExprKind::Quantity { value, unit } => sexpr("qty", [decimal_text(value), unit_text(unit)]),
        ExprKind::Deriv { var, body } => sexpr("deriv", [var.dotted(), dump_expr(body)]),
        ExprKind::If { guard, yes, no } => {
            sexpr("if", [dump_expr(guard), dump_expr(yes), dump_expr(no)])
        }
        ExprKind::Let { var, value, body } => {
            sexpr("let", [var.text.clone(), dump_expr(value), dump_expr(body)])
        }
        ExprKind::Str(text) => quoted(text),
        ExprKind::Name(path) => path.dotted(),
        ExprKind::Unary { op, operand } => sexpr(unary_spec(*op).0, [dump_expr(operand)]),
        ExprKind::Binary { op, lhs, rhs } => {
            sexpr(binary_spec(*op).0, [dump_expr(lhs), dump_expr(rhs)])
        }
        ExprKind::Chain { first, links } => sexpr(
            "chain",
            std::iter::once(dump_expr(first)).chain(
                links
                    .iter()
                    .flat_map(|(op, rhs)| [cmp_spelling(*op).into(), dump_expr(rhs)]),
            ),
        ),
        ExprKind::Call { callee, args } => sexpr(
            "call",
            std::iter::once(callee.dotted()).chain(args.iter().map(|arg| {
                arg.name.as_ref().map_or_else(
                    || dump_expr(&arg.value),
                    |name| sexpr("=", [name.text.clone(), dump_expr(&arg.value)]),
                )
            })),
        ),
        ExprKind::Fold {
            op,
            var,
            over,
            body,
        } => sexpr(
            "fold",
            [
                op.dotted(),
                var.text.clone(),
                dump_expr(over),
                dump_expr(body),
            ],
        ),
        ExprKind::Index { base, column } => {
            sexpr("index", [dump_expr(base), quoted(&column.value)])
        }
        ExprKind::Error => "(error)".into(),
    }
}

fn sexpr(tag: &str, fields: impl IntoIterator<Item = String>) -> String {
    let mut out = String::from("(");
    out.push_str(tag);
    for field in fields {
        out.push(' ');
        out.push_str(&field);
    }
    out.push(')');
    out
}

fn dump_item(item: &ItemKind) -> String {
    match item {
        ItemKind::Assumption {
            name,
            kind,
            statement,
            discharge,
        } => sexpr(
            "assumption",
            [name.dotted(), kind.text.clone()]
                .into_iter()
                .chain(statement.iter().map(|s| quoted(&s.value)))
                .chain(
                    discharge
                        .iter()
                        .map(|d| sexpr("discharge", [dump_prop(&d.states), d.claim.dotted()])),
                ),
        ),
        ItemKind::Artifact { name, ty, pins } => sexpr(
            "artifact",
            [name.text.clone(), dump_type(ty)]
                .into_iter()
                .chain(pins.iter().map(|pin| dump_pin(&pin.node))),
        ),
        ItemKind::Table {
            name,
            columns,
            rows,
        } => sexpr(
            "table",
            [name.text.clone(), dump_idents("columns", columns)]
                .into_iter()
                .chain(rows.iter().map(|row| {
                    sexpr(
                        "row",
                        std::iter::once(row.label.text.clone())
                            .chain(row.cells.iter().map(dump_expr)),
                    )
                })),
        ),
        ItemKind::Nuisance {
            name,
            ty,
            prior,
            assuming,
        } => sexpr(
            "nuisance",
            [name.text.clone(), dump_type(ty), dump_expr(prior)]
                .into_iter()
                .chain(dump_optional_paths("assuming", assuming)),
        ),
        ItemKind::Convention {
            name,
            ty,
            value,
            authority,
        } => sexpr(
            "convention",
            [name.text.clone(), dump_type(ty), dump_expr(value)]
                .into_iter()
                .chain(authority.iter().map(|s| quoted(&s.value))),
        ),
        ItemKind::Bounded {
            name,
            bound,
            assuming,
        } => sexpr(
            "bounded",
            [name.text.clone(), dump_expr(bound)]
                .into_iter()
                .chain(dump_optional_paths("assuming", assuming)),
        ),
        ItemKind::Observable {
            layer,
            name,
            ty,
            stages,
            ..
        } => sexpr(
            layer_spelling(*layer),
            [name.text.clone(), dump_type(ty)]
                .into_iter()
                .chain(stages.iter().map(|stage| dump_stage(&stage.node))),
        ),
        ItemKind::Role { name, ty, doc } => sexpr(
            "role",
            [name.dotted(), dump_type(ty)]
                .into_iter()
                .chain(doc.iter().map(|s| quoted(&s.value))),
        ),
        ItemKind::Theory {
            name,
            extends,
            members,
        } => sexpr(
            "theory",
            std::iter::once(name.text.clone())
                .chain(
                    extends
                        .iter()
                        .map(|parent| sexpr("extends", [parent.dotted()])),
                )
                .chain(members.iter().map(|member| match &member.node {
                    Member::Param(param) => dump_param(param),
                    Member::Assume(paths) => dump_paths("grants", paths),
                    Member::Def(def) => dump_def(def),
                })),
        ),
        ItemKind::Def(def) => dump_def(def),
        ItemKind::Predict {
            name,
            theory,
            targets,
            grants,
            arms,
        } => sexpr(
            "bridge",
            [
                name.text.clone(),
                theory.dotted(),
                dump_paths("targets", targets),
            ]
            .into_iter()
            .chain(grants.as_ref().map(|g| dump_paths("grants", &g.node)))
            .chain(arms.iter().map(dump_arm)),
        ),
        ItemKind::Rule {
            name,
            inputs,
            targets,
            requires,
            grants,
            arms,
        } => sexpr(
            "reduction",
            [
                name.text.clone(),
                dump_paths("inputs", inputs),
                dump_paths("targets", targets),
            ]
            .into_iter()
            .chain(requires.as_ref().map(|r| dump_paths("requires", &r.node)))
            .chain(grants.as_ref().map(|g| dump_paths("grants", &g.node)))
            .chain(arms.iter().map(dump_arm)),
        ),
        ItemKind::Condition { name, params, body } => sexpr(
            "condition",
            [name.text.clone(), dump_params(params), dump_prop(body)],
        ),
        ItemKind::Claim {
            name,
            goal,
            judges,
            method,
        } => {
            let goal = match goal {
                Goal::Prop(prop) => dump_prop(prop),
                Goal::Relation {
                    subject,
                    verb,
                    condition,
                } => sexpr(
                    verb_spelling(*verb),
                    [dump_expr(subject), dump_expr(condition)],
                ),
            };
            dump_obligation("claim", [name.text.clone(), goal], judges, method)
        }
        ItemKind::Compare {
            name,
            observed,
            model,
            judges,
            method,
        } => dump_obligation(
            "compare",
            [
                name.text.clone(),
                dump_paths("observed", observed),
                dump_expr(model),
            ],
            judges,
            method,
        ),
        ItemKind::Scope { name, entries } => sexpr(
            "scope",
            std::iter::once(name.dotted()).chain(entries.iter().map(|entry| {
                match &entry.node {
                    ScopeEntry::AuditBlock {
                        name,
                        observed,
                        accept,
                        after,
                    } => sexpr(
                        "audit_block",
                        [
                            name.text.clone(),
                            dump_paths("observed", observed),
                            sexpr("accept", accept.iter().map(dump_expr)),
                        ]
                        .into_iter()
                        .chain(dump_optional_paths("after", after)),
                    ),
                    ScopeEntry::Obligation { target, after } => sexpr(
                        "obligation",
                        std::iter::once(target.dotted()).chain(dump_optional_paths("after", after)),
                    ),
                    ScopeEntry::Open { name, phenomenon } => {
                        sexpr("open", [name.dotted(), quoted(&phenomenon.value)])
                    }
                }
            })),
        ),
        ItemKind::Audit { theory, scope } => sexpr("audit", [theory.dotted(), scope.dotted()]),
        ItemKind::Error => "(error)".into(),
    }
}

fn dump_arm(arm: &Arm) -> String {
    sexpr(
        "arm",
        [
            arm.label.dotted(),
            dump_idents("binders", &arm.binders),
            dump_expr(&arm.body),
        ],
    )
}

fn dump_obligation(
    tag: &str,
    header: impl IntoIterator<Item = String>,
    judges: &[Spanned<Judge>],
    method: &Method,
) -> String {
    sexpr(
        tag,
        header
            .into_iter()
            .chain(judges.iter().map(|judge| dump_judge(&judge.node)))
            .chain(std::iter::once(sexpr(
                "by",
                std::iter::once(method.name.text.clone())
                    .chain(method.arg.iter().map(method_arg_text)),
            ))),
    )
}

fn dump_judge(judge: &Judge) -> String {
    match judge {
        Judge::At(bindings) | Judge::Witness(bindings) => {
            let tag = if matches!(judge, Judge::At(_)) {
                "at"
            } else {
                "witness"
            };
            sexpr(tag, bindings.iter().map(dump_binding))
        }
        Judge::Accept(expr) => sexpr("accept", [dump_expr(expr)]),
        Judge::Assuming(paths) => dump_paths("assuming", paths),
        Judge::Expect { class, detail, by } => sexpr(
            "expect",
            std::iter::once(class.text.clone())
                .chain(detail.iter().map(|ident| ident.text.clone()))
                .chain(dump_optional_paths("by", by)),
        ),
    }
}

fn dump_pin(pin: &Pin) -> String {
    match pin {
        Pin::From(path) => sexpr("from", [quoted(&path.value)]),
        Pin::Axes(path) => sexpr("axes", [path.dotted()]),
        Pin::Rows(count) => sexpr("rows", [count.to_string()]),
        Pin::Includes(paths) => dump_paths("includes", paths),
    }
}

fn dump_stage(stage: &Stage) -> String {
    match stage {
        Stage::Value(expr) => sexpr("value", [dump_expr(expr)]),
        Stage::Transform { var, body } => sexpr("transform", [var.text.clone(), dump_expr(body)]),
        Stage::Shared { nuisance, along } => sexpr("shared", [nuisance.dotted(), dump_expr(along)]),
        Stage::Bounded { name, bound, along } => sexpr(
            "bounded",
            [name.text.clone(), dump_expr(bound), dump_expr(along)],
        ),
        Stage::Noise { model, assuming } => sexpr(
            "noise",
            std::iter::once(dump_expr(model)).chain(dump_optional_paths("assuming", assuming)),
        ),
        Stage::Select { mode, predicate } => sexpr(
            "select",
            select_spelling(*mode)
                .split_whitespace()
                .map(str::to_owned)
                .chain([dump_expr(predicate)]),
        ),
        Stage::Conditioned {
            on,
            requires,
            valid_when,
        } => sexpr(
            "conditioned",
            [on.text.clone(), dump_paths("requires", requires)]
                .into_iter()
                .chain(
                    valid_when
                        .iter()
                        .map(|expr| sexpr("valid-when", [dump_expr(expr)])),
                ),
        ),
        Stage::DerivedFrom(paths) => dump_paths("derived-from", paths),
        Stage::Assuming(paths) => dump_paths("assuming", paths),
    }
}

fn dump_prop(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => sexpr(
            quantifier_spelling(prop),
            [var.text.clone(), dump_domain(domain), dump_prop(body)],
        ),
        Prop::Limit { var, to, lhs, rhs } => sexpr(
            "limit",
            [
                var.text.clone(),
                dump_expr(to),
                dump_expr(lhs),
                dump_expr(rhs),
            ],
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => sexpr(
            "invariant",
            [
                target.dotted(),
                dump_idents("vars", vars),
                sexpr("images", images.iter().map(dump_expr)),
            ],
        ),
        Prop::Holds(expr) => dump_expr(expr),
    }
}

fn dump_domain(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => sexpr(
            "interval",
            [
                if *lo_closed { "closed" } else { "open" }.into(),
                dump_expr(lo),
                dump_expr(hi),
                if *hi_closed { "closed" } else { "open" }.into(),
            ],
        ),
        Domain::Family(path) => sexpr("family", [path.dotted()]),
    }
}

fn dump_def(def: &Def) -> String {
    sexpr(
        "def",
        [def.name.text.clone(), dump_params(&def.params)]
            .into_iter()
            .chain(def.ty.as_ref().map(|ty| sexpr("returns", [dump_type(ty)])))
            .chain([dump_expr(&def.body)]),
    )
}

fn dump_params(params: &[Param]) -> String {
    sexpr("params", params.iter().map(dump_param))
}

fn dump_param(param: &Param) -> String {
    sexpr(
        "param",
        [param.name.text.clone(), dump_type(&param.ty)]
            .into_iter()
            .chain(
                param
                    .bounds
                    .iter()
                    .map(|(lo, hi)| sexpr("in", [dump_expr(lo), dump_expr(hi)])),
            ),
    )
}

fn dump_type(ty: &Type) -> String {
    match ty {
        Type::Named { name, args, .. } => sexpr(
            "type",
            std::iter::once(name.text.clone()).chain(args.iter().map(|arg| match arg {
                TypeArg::Name(path) => path.dotted(),
                TypeArg::Unit(unit) => sexpr("unit", [unit_text(unit)]),
            })),
        ),
        Type::Unit(unit) => sexpr("unit", [unit_text(unit)]),
    }
}

fn dump_idents(tag: &str, idents: &[Ident]) -> String {
    sexpr(tag, idents.iter().map(|ident| ident.text.clone()))
}

fn dump_paths(tag: &str, paths: &[Path]) -> String {
    sexpr(tag, paths.iter().map(Path::dotted))
}

fn dump_optional_paths(tag: &str, paths: &[Path]) -> Option<String> {
    (!paths.is_empty()).then(|| dump_paths(tag, paths))
}

fn layer_spelling(layer: Layer) -> &'static str {
    match layer {
        Layer::Measurement => "measurement",
        Layer::Inference => "inference",
        Layer::Prediction => "prediction",
    }
}

fn select_spelling(mode: SelectMode) -> &'static str {
    match mode {
        SelectMode::MaskCovariate => "mask covariate",
        SelectMode::Censor => "censor",
        SelectMode::TruncateObserved => "truncate observed",
        SelectMode::TruncateLatent => "truncate latent",
    }
}

fn quantifier_spelling(prop: &Prop) -> &'static str {
    if matches!(prop, Prop::Forall { .. }) {
        "forall"
    } else {
        "exists"
    }
}

fn verb_spelling(verb: Verb) -> &'static str {
    match verb {
        Verb::Supports => "supports",
        Verb::Conflicts => "conflicts",
    }
}

fn method_arg_text(arg: &MethodArg) -> String {
    match arg {
        MethodArg::Path(path) => path.dotted(),
        MethodArg::Str(text) => quoted(&text.value),
        MethodArg::Lake {
            theorem,
            project,
            module,
        } => format!(
            "theorem {} from lake {} module {}",
            theorem.dotted(),
            quoted(&project.value),
            module.dotted()
        ),
    }
}

fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

fn decimal_text(value: &Decimal) -> String {
    let digits = &value.digits;
    if value.exp10 == 0 {
        return digits.clone();
    }
    let point = digits.len() as i64 + i64::from(value.exp10);
    if (-4..=0).contains(&point) {
        format!("0.{}{digits}", "0".repeat((-point) as usize))
    } else if point > 0 && point < digits.len() as i64 {
        let (whole, fraction) = digits.split_at(point as usize);
        format!("{whole}.{fraction}")
    } else if (1..=16).contains(&point) {
        format!("{digits}{}", "0".repeat(point as usize - digits.len()))
    } else {
        let exponent = point - 1;
        if digits.len() > 1 {
            let (leading, rest) = digits.split_at(1);
            format!("{leading}.{rest}e{exponent}")
        } else {
            format!("{digits}e{exponent}")
        }
    }
}

fn unit_text(unit: &UnitExpr) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for (index, (factor, power)) in unit.factors.iter().enumerate() {
        let mut exponent = i16::from(*power);
        if index > 0 {
            if exponent < 0 {
                out.push('/');
                exponent = -exponent;
            } else {
                out.push('*');
            }
        }
        out.push_str(&factor.text);
        if exponent != 1 {
            let _ = write!(out, "^{exponent}");
        }
    }
    out
}

pub fn format(module: &Module, file: &SourceFile) -> String {
    if module
        .items
        .iter()
        .any(|item| matches!(item.kind, ItemKind::Error))
    {
        return file.text.clone();
    }

    let lexed = lex(file);
    let mut formatter = Formatter {
        file,
        tokens: &lexed.tokens,
        comments: module.comments.iter().copied().peekable(),
        previous: None,
        output: String::new(),
    };
    for import in &module.imports {
        let mut text = format!("import {}", import.path.dotted());
        if !import.items.is_empty() {
            let items = join(import.items.iter().map(|item| match &item.alias {
                Some(alias) => format!("{} as {}", item.name.text, alias.text),
                None => item.name.text.clone(),
            }));
            text.push_str(&format!(" ({items})"));
        }
        formatter.line(import.span, 0, false, text);
    }
    let mut index = 0;
    let mut groups = module.groups.iter().peekable();
    while index < module.items.len() || groups.peek().is_some() {
        if let Some(group) = groups.next_if(|g| g.first == index) {
            let entries = &module.items[index..index + group.count];
            formatter.header(
                group.span,
                entries.first().map(|i| i.span),
                format!("{} {{", group.header),
            );
            for item in entries {
                let (mut text, doc) = match &item.kind {
                    ItemKind::Role { name, ty, doc } => {
                        (typed_label(role_leaf(&name.dotted()), ty), doc)
                    }
                    ItemKind::Assumption {
                        name, statement, ..
                    } => (name.dotted(), statement),
                    _ => unreachable!(),
                };
                if let Some(doc) = doc {
                    append_phrase(&mut text, &quoted(&doc.value));
                }
                formatter.clause(item.span, text);
            }
            formatter.close_block(group.span, 0);
            index += group.count;
        } else {
            let item = &module.items[index];
            index += 1;
            let start = index;
            if matches!(item.kind, ItemKind::Theory { .. }) {
                while module
                    .items
                    .get(index)
                    .is_some_and(|it| matches!(it.kind, ItemKind::Predict { .. }))
                {
                    index += 1;
                }
            }
            formatter.item(item, &module.items[start..index]);
        }
    }
    formatter.trailing_comment(u32::MAX);
    while let Some(span) = formatter.comments.next() {
        formatter.comment(span, 0);
    }
    if !formatter.output.is_empty() {
        formatter.output.push('\n');
    }
    formatter.output
}

struct Formatter<'a> {
    file: &'a SourceFile,
    tokens: &'a [Token],
    comments: std::iter::Peekable<std::iter::Copied<std::slice::Iter<'a, Span>>>,
    previous: Option<Span>,
    output: String,
}

impl Formatter<'_> {
    fn line(&mut self, span: Span, indent: usize, section: bool, text: String) {
        self.trailing_comment(span.start);
        if section && !self.output.is_empty() {
            self.output.push('\n');
        }
        while let Some(comment) = self.comments.next_if(|comment| comment.start < span.end) {
            self.comment(comment, indent);
        }
        self.push_line(indent, &text);
        self.previous = Some(span);
    }

    fn trailing_comment(&mut self, before: u32) {
        let Some(previous) = self.previous else {
            return;
        };
        let line = self.file.line_col(previous.end).0;
        if let Some(comment) = self.comments.next_if(|comment| {
            comment.start >= previous.end
                && comment.start < before
                && self.file.line_col(comment.start).0 == line
        }) {
            self.output.push(' ');
            self.output.push_str(self.file.slice(comment).trim_end());
        }
    }

    fn comment(&mut self, span: Span, indent: usize) {
        self.push_line(indent, self.file.slice(span).trim_end());
    }

    fn push_line(&mut self, indent: usize, text: &str) {
        if !self.output.is_empty() {
            self.output.push('\n');
        }
        self.output.push_str(&" ".repeat(indent));
        self.output.push_str(text);
    }

    fn header(&mut self, item: Span, first_child: Option<Span>, text: String) {
        let mut span = item;
        if let Some(child) = first_child {
            let at = self
                .tokens
                .partition_point(|token| token.span.start < child.start);
            if let Some(previous) = at.checked_sub(1).and_then(|index| self.tokens.get(index)) {
                span.end = previous.span.end;
            }
        }
        self.line(span, 0, true, text);
    }

    fn clause(&mut self, span: Span, text: String) {
        self.line(span, 2, false, text);
    }

    fn block_open(&self, span: Span) -> Span {
        let first = self.tokens.partition_point(|t| t.span.start < span.start);
        self.tokens[first..]
            .iter()
            .find(|t| t.kind == TokenKind::LBrace)
            .expect("parsed block")
            .span
    }

    fn close_block(&mut self, span: Span, indent: usize) {
        self.line(
            Span::new(span.file, span.end - 1, span.end),
            indent,
            false,
            "}".into(),
        );
    }

    fn item(&mut self, item: &Item, predictions: &[Item]) {
        let span = item.span;
        match &item.kind {
            ItemKind::Assumption {
                name,
                kind,
                statement,
                discharge,
            } => {
                let mut text = format!("assumption {}: {}", name.dotted(), kind.text);
                if let Some(statement) = statement {
                    append_phrase(&mut text, &quoted(&statement.value));
                }
                self.header(span, None, text);
                if let Some(d) = discharge {
                    self.clause(span, format!("states {}", prop_text(&d.states)));
                    self.clause(d.claim.span, format!("discharged by {}", d.claim.dotted()));
                }
            }
            ItemKind::Artifact { name, ty, pins } => {
                self.header(
                    span,
                    pins.first().map(|pin| pin.span),
                    format!("artifact {}: {}", name.text, type_text(ty)),
                );
                for pin in pins {
                    let text = match &pin.node {
                        Pin::From(path) => format!("from {}", quoted(&path.value)),
                        Pin::Axes(path) => format!("axes {}", path.dotted()),
                        Pin::Rows(count) => format!("rows {count}"),
                        Pin::Includes(paths) => format!("includes {}", paths_text(paths)),
                    };
                    self.clause(pin.span, text);
                }
            }
            ItemKind::Table {
                name,
                columns,
                rows,
            } => {
                self.header(
                    span,
                    rows.first().map(|row| row.span),
                    format!("table {}({})", name.text, idents_text(columns)),
                );
                for row in rows {
                    self.clause(
                        row.span,
                        format!("| {} => {}", row.label.text, exprs_text(&row.cells)),
                    );
                }
            }
            ItemKind::Nuisance {
                name,
                ty,
                prior,
                assuming,
            } => {
                let mut text = format!(
                    "nuisance {}: {} ~ {}",
                    name.text,
                    type_text(ty),
                    expr_text(prior, 0)
                );
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, text);
            }
            ItemKind::Convention {
                name,
                ty,
                value,
                authority,
            } => {
                let mut text = format!(
                    "convention {}: {} = {}",
                    name.text,
                    type_text(ty),
                    expr_text(value, 0)
                );
                if let Some(authority) = authority {
                    append_phrase(&mut text, &quoted(&authority.value));
                }
                self.header(span, None, text);
            }
            ItemKind::Bounded {
                name,
                bound,
                assuming,
            } => {
                let mut text = format!("bounded {}: {}", name.text, expr_text(bound, 0));
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, text);
            }
            ItemKind::Observable {
                layer,
                name,
                ty,
                stages,
                reading,
            } => {
                let mut header = format!(
                    "{} {}: {}",
                    layer_spelling(*layer),
                    name.text,
                    observable_type_text(ty)
                );
                let tail = if let Some(reading) = reading {
                    header.push_str(&format!(
                        " = {} +- {}",
                        expr_text(&reading.center, 0),
                        expr_text(&reading.sigma, 0)
                    ));
                    if let Some(unit) = &reading.unit {
                        append_phrase(&mut header, &unit_text(unit));
                    }
                    &stages[2..]
                } else {
                    stages.as_slice()
                };
                let braced = reading.is_none()
                    || !matches!(
                        tail,
                        [] | [Spanned {
                            node: Stage::Assuming(_),
                            ..
                        }]
                    );
                if braced {
                    header.push_str(" {");
                }
                self.header(span, tail.first().map(|s| s.span), header);
                for stage in tail {
                    self.clause(stage.span, stage_text(&stage.node));
                }
                if braced {
                    self.close_block(span, 0);
                }
            }
            ItemKind::Role { name, ty, doc } => {
                let mut text = format!("role {}", typed_label(&name.dotted(), ty));
                if let Some(doc) = doc {
                    append_phrase(&mut text, &quoted(&doc.value));
                }
                self.header(span, None, text);
            }
            ItemKind::Theory {
                name,
                extends,
                members,
            } => {
                let mut text = format!("theory {}", name.text);
                if let Some(parent) = extends {
                    append_phrase(&mut text, "extends");
                    append_phrase(&mut text, &parent.dotted());
                }
                text.push_str(" {");
                let mut predictions = predictions.iter().peekable();
                let mut members = members.iter().peekable();
                let first = members
                    .peek()
                    .map(|m| m.span)
                    .into_iter()
                    .chain(predictions.peek().map(|p| p.span))
                    .min();
                self.header(span, first, text);
                while members.peek().is_some() || predictions.peek().is_some() {
                    if let Some(member) = members.next_if(|m| {
                        predictions
                            .peek()
                            .is_none_or(|p| m.span.start < p.span.start)
                    }) {
                        let text = match &member.node {
                            Member::Param(p) => param_text(p),
                            Member::Assume(paths) => format!("assume {}", paths_text(paths)),
                            Member::Def(def) => def_text(def),
                        };
                        self.clause(member.span, text);
                    } else if let Some(prediction) = predictions.next() {
                        self.prediction(prediction);
                    }
                }
                self.close_block(span, 0);
            }
            ItemKind::Def(def) => self.header(span, None, def_text(def)),
            ItemKind::Predict { .. } => unreachable!("predictions belong to a theory"),
            ItemKind::Rule {
                name,
                inputs,
                targets,
                requires,
                grants,
                arms,
            } => {
                let text = format!(
                    "rule {}: ({}) -> {}",
                    name.text,
                    paths_text(inputs),
                    paths_text(targets)
                );
                self.mapping(span, text, targets, requires, grants, arms);
            }
            ItemKind::Condition { name, params, body } => {
                self.header(
                    span,
                    None,
                    format!(
                        "condition {}{} = {}",
                        name.text,
                        params_text(params),
                        prop_text(body)
                    ),
                );
            }
            ItemKind::Claim {
                name,
                goal,
                judges,
                method,
            } => {
                let goal = match goal {
                    Goal::Prop(prop) => prop_text(prop),
                    Goal::Relation {
                        subject,
                        verb,
                        condition,
                    } => format!(
                        "{} {} {}",
                        expr_text(subject, 0),
                        verb_spelling(*verb),
                        expr_text(condition, 0)
                    ),
                };
                self.obligation(span, format!("claim {}: {goal}", name.text), judges, method);
            }
            ItemKind::Compare {
                name,
                observed,
                model,
                judges,
                method,
            } => {
                self.obligation(
                    span,
                    format!(
                        "compare {}: {} ~ {}",
                        name.text,
                        paths_text(observed),
                        expr_text(model, 0)
                    ),
                    judges,
                    method,
                );
            }
            ItemKind::Scope { name, entries } => {
                self.header(
                    span,
                    entries.first().map(|entry| entry.span),
                    format!("scope {} {{", name.dotted()),
                );
                for entry in entries {
                    let text = match &entry.node {
                        ScopeEntry::AuditBlock {
                            name,
                            observed,
                            accept,
                            after,
                        } => {
                            let mut text = format!(
                                "check {}: {} accept {}",
                                name.text,
                                paths_text(observed),
                                exprs_text(accept)
                            );
                            append_paths(&mut text, "after", after);
                            text
                        }
                        ScopeEntry::Obligation { target, after } => {
                            let mut text = format!("check {}", target.dotted());
                            append_paths(&mut text, "after", after);
                            text
                        }
                        ScopeEntry::Open { name, phenomenon } => {
                            format!("open {} {}", name.dotted(), quoted(&phenomenon.value))
                        }
                    };
                    self.clause(entry.span, text);
                }
                self.close_block(span, 0);
            }
            ItemKind::Audit { theory, scope } => self.header(
                span,
                None,
                format!("audit {} against {}", theory.dotted(), scope.dotted()),
            ),
            ItemKind::Error => {}
        }
    }

    fn prediction(&mut self, item: &Item) {
        let ItemKind::Predict {
            name,
            theory,
            arms,
            grants,
            ..
        } = &item.kind
        else {
            unreachable!()
        };
        let id = &name.text[theory.dotted().len() + 1..];
        if let [arm] = arms.as_slice()
            && !self.file.slice(item.span).ends_with('}')
            && id == arm.label.dotted()
        {
            self.clause(
                Span::new(item.span.file, item.span.start, arm.span.end),
                format!("predict {}", arm_text(arm)),
            );
            if let Some(g) = grants {
                self.line(
                    g.span,
                    4,
                    false,
                    format!("assuming {}", paths_text(&g.node)),
                );
            }
        } else {
            let mut header = if name.span == arms[0].label.span {
                "predict".into()
            } else {
                format!("predict {id}")
            };
            if let Some(g) = grants {
                append_paths(&mut header, "assuming", &g.node);
            }
            header.push_str(" {");
            let open = self.block_open(item.span);
            self.line(
                Span::new(item.span.file, item.span.start, open.end),
                2,
                false,
                header,
            );
            for arm in arms {
                self.line(arm.span, 4, false, arm_text(arm));
            }
            self.close_block(item.span, 2);
        }
    }

    fn mapping(
        &mut self,
        span: Span,
        header: String,
        targets: &[Path],
        requires: &AssumptionClause,
        grants: &AssumptionClause,
        arms: &[Arm],
    ) {
        let first = requires
            .as_ref()
            .or(grants.as_ref())
            .map(|g| g.span)
            .or_else(|| arms.first().map(|arm| arm.span));
        self.header(span, first, header);
        if let Some(requirement) = requires {
            self.clause(
                requirement.span,
                format!("requires {}", paths_text(&requirement.node)),
            );
        }
        if let Some(grants) = grants {
            self.clause(grants.span, format!("grants {}", paths_text(&grants.node)));
        }
        let shorthand = matches!(
            (targets, arms),
            ([target], [arm]) if arm.binders.is_empty() && arm.label.dotted() == target.dotted()
        );
        if shorthand {
            let arm = &arms[0];
            self.clause(arm.body.span, format!("= {}", expr_text(&arm.body, 0)));
        } else {
            let open = self.block_open(span);
            self.clause(open, "{".into());
            for arm in arms {
                self.line(arm.span, 4, false, arm_text(arm));
            }
            self.close_block(span, 2);
        }
    }

    fn obligation(&mut self, span: Span, text: String, judges: &[Spanned<Judge>], method: &Method) {
        self.header(
            span,
            Some(judges.first().map_or(method.span, |judge| judge.span)),
            text,
        );
        for judge in judges {
            self.clause(judge.span, judge_text(&judge.node));
        }
        let mut text = format!("by {}", method.name.text);
        if let Some(arg) = &method.arg {
            append_phrase(&mut text, &method_arg_text(arg));
        }
        self.clause(method.span, text);
    }
}

fn typed_label(name: &str, ty: &Type) -> String {
    let ty = type_text(ty);
    if ty == "Dimensionless" {
        name.into()
    } else {
        format!("{name}: {ty}")
    }
}

fn arm_text(arm: &Arm) -> String {
    let mut text = arm.label.dotted();
    if !arm.binders.is_empty() {
        text.push_str(&format!("({})", idents_text(&arm.binders)));
    }
    format!("{text} = {}", expr_text(&arm.body, 0))
}

fn observable_type_text(ty: &Type) -> String {
    if let Type::Named { name, args, .. } = ty
        && name.text == "Scalar"
        && let [TypeArg::Name(role), rest @ ..] = args.as_slice()
    {
        let mut text = role.dotted();
        match rest {
            [TypeArg::Unit(unit)] => text.push_str(&format!(" as {}", unit_text(unit))),
            [TypeArg::Name(unit)] => text.push_str(&format!(" as {}", unit.dotted())),
            _ => {}
        }
        text
    } else {
        type_text(ty)
    }
}

fn literal_text(value: &Decimal) -> String {
    value
        .scientific
        .as_deref()
        .map(str::to_owned)
        .unwrap_or_else(|| decimal_text(value))
}

fn expr_text(expr: &Expr, min_bp: u8) -> String {
    let (text, bp) = match &expr.kind {
        ExprKind::Number(value) => (literal_text(value), u8::MAX),
        ExprKind::Quantity { value, unit } => (
            format!("{} {}", literal_text(value), unit_text(unit)),
            u8::MAX,
        ),
        ExprKind::Deriv { var, body } => (
            format!("deriv({}, {})", var.dotted(), expr_text(body, 0)),
            u8::MAX,
        ),
        ExprKind::If { guard, yes, no } => (
            format!(
                "if {} then {} else {}",
                expr_text(guard, 0),
                expr_text(yes, 0),
                expr_text(no, 0)
            ),
            0,
        ),
        ExprKind::Let { var, value, body } => (
            format!(
                "let {} = {} in {}",
                var.text,
                expr_text(value, 0),
                expr_text(body, 0)
            ),
            0,
        ),
        ExprKind::Str(text) => (quoted(text), u8::MAX),
        ExprKind::Name(path) => (path.dotted(), u8::MAX),
        ExprKind::Unary { op, operand } => {
            let (_, bp) = unary_spec(*op);
            let operand = expr_text(operand, bp);
            let prefix = match op {
                UnOp::Neg if operand.starts_with('-') => "- ",
                UnOp::Neg => "-",
                UnOp::Not => "not ",
            };
            (format!("{prefix}{operand}"), bp)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (spelling, lbp, rbp) = binary_spec(*op);
            let (left, right) = if *op == BinOp::Pow {
                let left = expr_text(lhs, lbp + 1);
                let left = if matches!(lhs.kind, ExprKind::Quantity { .. }) {
                    format!("({left})")
                } else {
                    left
                };
                let right_bp = if matches!(rhs.kind, ExprKind::Unary { op: UnOp::Neg, .. }) {
                    unary_spec(UnOp::Neg).1
                } else {
                    rbp
                };
                (left, expr_text(rhs, right_bp))
            } else {
                (expr_text(lhs, lbp), expr_text(rhs, rbp))
            };
            (
                if *op == BinOp::Pow {
                    format!("{left}^{right}")
                } else {
                    format!("{left} {spelling} {right}")
                },
                lbp,
            )
        }
        ExprKind::Chain { first, links } => {
            let mut text = expr_text(first, CMP_BP + 1);
            for (op, rhs) in links {
                append_phrase(&mut text, cmp_spelling(*op));
                append_phrase(&mut text, &expr_text(rhs, CMP_BP + 1));
            }
            (text, CMP_BP)
        }
        ExprKind::Call { callee, args } => (
            format!(
                "{}({})",
                callee.dotted(),
                join(args.iter().map(|arg| {
                    let value = expr_text(&arg.value, 0);
                    match &arg.name {
                        Some(name) => format!("{} = {value}", name.text),
                        None => value,
                    }
                }))
            ),
            u8::MAX,
        ),
        ExprKind::Fold {
            op,
            var,
            over,
            body,
        } => (
            format!(
                "{}({} in {}, {})",
                op.dotted(),
                var.text,
                expr_text(over, 0),
                expr_text(body, 0)
            ),
            u8::MAX,
        ),
        ExprKind::Index { base, column } => (
            format!("{}[{}]", expr_text(base, POSTFIX_BP), quoted(&column.value)),
            POSTFIX_BP,
        ),
        ExprKind::Error => ("?".into(), u8::MAX),
    };
    if bp < min_bp {
        format!("({text})")
    } else {
        text
    }
}

fn stage_text(stage: &Stage) -> String {
    match stage {
        Stage::Value(expr) => format!("value {}", expr_text(expr, 0)),
        Stage::Transform { var, body } => {
            format!("transform {} => {}", var.text, expr_text(body, 0))
        }
        Stage::Shared { nuisance, along } => {
            format!("shared {} along {}", nuisance.dotted(), expr_text(along, 0))
        }
        Stage::Bounded { name, bound, along } => format!(
            "bounded {}: {} along {}",
            name.text,
            expr_text(bound, 0),
            expr_text(along, 0)
        ),
        Stage::Noise { model, assuming } => {
            let mut text = format!("noise {}", expr_text(model, 0));
            append_paths(&mut text, "assuming", assuming);
            text
        }
        Stage::Select { mode, predicate } => format!(
            "select {} {}",
            select_spelling(*mode),
            expr_text(predicate, 0)
        ),
        Stage::Conditioned {
            on,
            requires,
            valid_when,
        } => {
            let mut text = format!(
                "conditioned on {} requires {}",
                on.text,
                paths_text(requires)
            );
            if let Some(expr) = valid_when {
                append_phrase(&mut text, "valid when");
                append_phrase(&mut text, &expr_text(expr, 0));
            }
            text
        }
        Stage::DerivedFrom(paths) => format!("derived from {}", paths_text(paths)),
        Stage::Assuming(paths) => format!("assuming {}", paths_text(paths)),
    }
}

fn judge_text(judge: &Judge) -> String {
    match judge {
        Judge::At(bindings) => format!("at {}", bindings_text(bindings)),
        Judge::Witness(bindings) => format!("witness {}", bindings_text(bindings)),
        Judge::Accept(expr) => format!("accept {}", expr_text(expr, 0)),
        Judge::Assuming(paths) => format!("assuming {}", paths_text(paths)),
        Judge::Expect { class, detail, by } => {
            let mut text = format!("expect {}", class.text);
            if let Some(detail) = detail {
                append_phrase(&mut text, &detail.text);
            }
            append_paths(&mut text, "from", by);
            text
        }
    }
}

fn prop_text(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
            format!(
                "{} {} in {}, {}",
                quantifier_spelling(prop),
                var.text,
                domain_text(domain),
                prop_text(body)
            )
        }
        Prop::Limit { var, to, lhs, rhs } => format!(
            "as {} -> {}, {} -> {}",
            var.text,
            expr_text(to, 0),
            expr_text(lhs, 0),
            expr_text(rhs, 0)
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => format!(
            "invariant {} under ({}) -> ({})",
            target.dotted(),
            idents_text(vars),
            exprs_text(images)
        ),
        Prop::Holds(expr) => expr_text(expr, 0),
    }
}

fn domain_text(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => format!(
            "{}{}, {}{}",
            if *lo_closed { '[' } else { '(' },
            expr_text(lo, 0),
            expr_text(hi, 0),
            if *hi_closed { ']' } else { ')' },
        ),
        Domain::Family(path) => path.dotted(),
    }
}

pub(crate) fn type_text(ty: &Type) -> String {
    match ty {
        Type::Named { name, args, .. } if args.is_empty() => name.text.clone(),
        Type::Named { name, args, .. } => format!(
            "{}[{}]",
            name.text,
            join(args.iter().map(|arg| match arg {
                TypeArg::Name(path) => path.dotted(),
                TypeArg::Unit(unit) => unit_text(unit),
            }))
        ),
        Type::Unit(unit) => unit_text(unit),
    }
}

fn def_text(def: &Def) -> String {
    let mut text = format!("def {}{}", def.name.text, params_text(&def.params));
    if let Some(ty) = &def.ty {
        text.push_str(": ");
        text.push_str(&type_text(ty));
    }
    append_phrase(&mut text, "=");
    append_phrase(&mut text, &expr_text(&def.body, 0));
    text
}

fn bound_magnitude(expr: &Expr, unit: &UnitExpr) -> Option<String> {
    match &expr.kind {
        ExprKind::Quantity {
            value,
            unit: actual,
        } if unit_text(actual) == unit_text(unit) => Some(literal_text(value)),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => Some(format!("-{}", bound_magnitude(operand, unit)?)),
        _ => None,
    }
}

fn param_text(param: &Param) -> String {
    let mut text = typed_label(&param.name.text, &param.ty);
    if let Some((lo, hi)) = &param.bounds {
        if let Type::Unit(unit) = &param.ty
            && let (Some(low), Some(high)) = (bound_magnitude(lo, unit), bound_magnitude(hi, unit))
        {
            return format!("{} in [{low}, {high}] {}", param.name.text, unit_text(unit));
        }
        text.push_str(&format!(" in [{}, {}]", expr_text(lo, 0), expr_text(hi, 0)));
    }
    text
}

fn params_text(params: &[Param]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("({})", join(params.iter().map(param_text)))
    }
}

fn append_phrase(output: &mut String, phrase: &str) {
    output.push(' ');
    output.push_str(phrase);
}

fn append_paths(output: &mut String, keyword: &str, paths: &[Path]) {
    if !paths.is_empty() {
        append_phrase(output, keyword);
        append_phrase(output, &paths_text(paths));
    }
}

pub(crate) fn bindings_text(bindings: &[Binding]) -> String {
    join(bindings.iter().map(|b| match &b.value {
        BindingValue::Exact(value) => format!("{} = {}", b.name.text, expr_text(value, 0)),
        BindingValue::Interval { lo, hi } => format!(
            "{} in [{}, {}]",
            b.name.text,
            expr_text(lo, 0),
            expr_text(hi, 0)
        ),
    }))
}

fn idents_text(idents: &[Ident]) -> String {
    join(idents.iter().map(|ident| ident.text.as_str()))
}

fn paths_text(paths: &[Path]) -> String {
    join(paths.iter().map(Path::dotted))
}

fn exprs_text(exprs: &[Expr]) -> String {
    join(exprs.iter().map(|expr| expr_text(expr, 0)))
}

fn join<S: AsRef<str>>(parts: impl IntoIterator<Item = S>) -> String {
    let mut out = String::new();
    for (i, part) in parts.into_iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(part.as_ref());
    }
    out
}

#[cfg(test)]
mod reciprocal_tests {
    use super::*;

    #[test]
    fn reciprocal_quantity_suffixes_round_trip_and_leave_division_unambiguous() {
        for (expr, canonical) in [
            ("1.8e-19 /yr", "1.8e-19 yr^-1"),
            ("1.8e-19 1/yr", "1.8e-19 yr^-1"),
            ("2 /m^2/s", "2 m^-2/s"),
            ("2 / yr", "2 / yr"),
            ("2/yr", "2 / yr"),
            ("a /yr", "a / yr"),
            ("2 /x", "2 / x"),
            ("2 /yr.factor", "2 / yr.factor"),
            ("2 /yr(x)", "2 / yr(x)"),
        ] {
            let file = SourceFile::new("entry", format!("def rate = {expr}"));
            let parsed = parse(&file);
            assert!(
                parsed.diagnostics.is_empty(),
                "{expr}: {:?}",
                parsed.diagnostics
            );
            let formatted = format(&parsed.module, &file);
            assert_eq!(formatted, format!("def rate = {canonical}\n"));
            let canonical = SourceFile::new("formatted", formatted);
            let again = parse(&canonical);
            assert!(again.diagnostics.is_empty());
            assert_eq!(dump(&again.module), dump(&parsed.module));
        }
        for expr in ["2 1/furlong", "2 1/ yr", "2 /yr^1280"] {
            assert!(!parse_expr(&SourceFile::new("invalid", expr)).1.is_empty());
        }
    }
}
