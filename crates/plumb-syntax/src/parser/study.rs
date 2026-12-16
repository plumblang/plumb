use super::{Kw, Parsed, Parser, Span, Spanned, StrLit, Study, StudyEntry, TokenKind};

use crate::ast::{Correlation, ForecastClause, ForecastPlan};

impl Parser<'_> {
    pub(super) fn study(&mut self, start: Span) -> Parsed<Study> {
        let name = self.ident()?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut entries = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let first = self.current().span;
            let node = if self.eat_word("datasets").is_some() {
                StudyEntry::Datasets(self.study_datasets(false)?)
            } else if self.eat_word("source").is_some() {
                let name = self.ident()?;
                self.expect_word("pin")?;
                StudyEntry::Source {
                    name,
                    pin: self.string()?,
                }
            } else if self.eat_kw(Kw::Fit).is_some() {
                let name = self.ident()?;
                self.expect_word("from")?;
                let source = self.ident()?;
                self.expect_word("uses")?;
                StudyEntry::Fit {
                    name,
                    source,
                    datasets: self.study_datasets(false)?,
                }
            } else if self.eat_word("identity").is_some() {
                let key = self.path()?;
                self.expect(TokenKind::Eq, "`=`")?;
                StudyEntry::Identity {
                    key,
                    datasets: self.study_datasets(true)?,
                }
            } else if self.eat_word("forecast").is_some() {
                StudyEntry::Forecast(Box::new(self.forecast_plan()?))
            } else if self.eat_word("reviewed").is_some() {
                StudyEntry::Reviewed(self.path()?)
            } else {
                return Err(self.expected(
                    "`datasets`, `source`, `fit`, `identity`, `reviewed` or `forecast`",
                ));
            };
            entries.push(Spanned {
                node,
                span: self.through(first),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        let span = self.through(start);
        self.expect(TokenKind::Eof, "the end of the standalone study file")?;
        Ok(Study {
            name,
            entries,
            span,
        })
    }

    fn forecast_plan(&mut self) -> Parsed<ForecastPlan> {
        let role = self.path()?;
        let minus = self
            .eat(TokenKind::Minus)
            .map(|_| self.path())
            .transpose()?;
        self.expect_kw(Kw::Against)?;
        let scope = self.path()?;
        let open = self.expect(TokenKind::LBrace, "`{`")?;
        let mut clauses = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let first = self.current().span;
            let node = if self.eat_word("null").is_some() {
                ForecastClause::Null(self.ident()?)
            } else if self.eat_word("alternative").is_some() {
                ForecastClause::Alternative(self.ident()?)
            } else if self.eat_word("unit").is_some() {
                ForecastClause::Unit(self.string()?)
            } else if self.eat_word("sample").is_some() {
                let release = self.string()?;
                self.expect_word("uses")?;
                ForecastClause::Sample {
                    release,
                    datasets: self.study_datasets(false)?,
                }
            } else if self.eat_word("selection").is_some() {
                ForecastClause::Selection(self.string()?)
            } else if self.eat_word("row").is_some() {
                let label = self.string()?;
                self.expect_word("weight")?;
                ForecastClause::Row {
                    label,
                    weight: self.ratio()?,
                }
            } else if self.eat_word("constraint").is_some() {
                let label = self.string()?;
                self.expect_kw(Kw::Along)?;
                let coefficients = self.ratios()?;
                self.expect(TokenKind::Eq, "`=`")?;
                ForecastClause::Constraint {
                    label,
                    coefficients,
                    target: self.ratio()?,
                    multiplier: self
                        .eat_word("multiplier")
                        .map(|_| self.ratio())
                        .transpose()?,
                }
            } else if self.eat_word("bias").is_some() {
                ForecastClause::Bias(self.ratio()?)
            } else if self.eat_word("effect").is_some() {
                let label = self.string()?;
                self.expect_word("bound")?;
                let bound = self.ratio()?;
                self.expect_kw(Kw::Along)?;
                ForecastClause::Effect {
                    label,
                    bound,
                    responses: self.ratios()?,
                }
            } else if self.eat_word("gaussian").is_some() {
                let correlation = if self.eat_word("independent").is_some() {
                    Correlation::Independent
                } else if self.eat_word("arbitrary").is_some() {
                    Correlation::Arbitrary
                } else {
                    self.expect_word("correlation")?;
                    let start = self.expect(TokenKind::LBracket, "`[`")?;
                    let matrix = self.list(Self::ratios)?;
                    self.close(TokenKind::RBracket, "`]`", start)?;
                    Correlation::Matrix(matrix)
                };
                self.expect_word("sigma")?;
                let sigma = self.ratio()?;
                self.expect_word("repeats")?;
                ForecastClause::Gaussian {
                    correlation,
                    sigma,
                    repeats: self.ratio()?,
                }
            } else if self.eat_word("size").is_some() {
                let size = self.ratio()?;
                self.expect_word("power")?;
                ForecastClause::Test {
                    size,
                    power: self.ratio()?,
                }
            } else {
                return Err(self.expected("a forecast clause (`null`, `alternative`, `unit`, `sample`, `selection`, `row`, `constraint`, `bias`, `effect`, `gaussian` or `size`)"));
            };
            clauses.push(Spanned {
                node,
                span: self.through(first),
            });
        }
        self.close(TokenKind::RBrace, "`}`", open)?;
        Ok(ForecastPlan {
            role,
            minus,
            scope,
            clauses,
        })
    }

    fn ratio(&mut self) -> Parsed<String> {
        let negative = self.eat(TokenKind::Minus).is_some();
        let numerator = self.expect(TokenKind::Number, "an exact decimal or fraction")?;
        let mut s = self.file.slice(numerator).to_string();
        if negative {
            s.insert(0, '-');
        }
        if self.eat(TokenKind::Slash).is_some() {
            let denominator = self.expect(TokenKind::Number, "a denominator")?;
            s.push('/');
            s.push_str(self.file.slice(denominator));
        }
        Ok(s)
    }

    fn ratios(&mut self) -> Parsed<Vec<String>> {
        let start = self.expect(TokenKind::LBracket, "`[`")?;
        let values = self.list(Self::ratio)?;
        self.close(TokenKind::RBracket, "`]`", start)?;
        Ok(values)
    }

    fn study_datasets(&mut self, allow_empty: bool) -> Parsed<Vec<StrLit>> {
        let open = self.expect(TokenKind::LBracket, "`[`")?;
        let values = if allow_empty && self.at(TokenKind::RBracket) {
            Vec::new()
        } else {
            self.list(Self::string)?
        };
        self.close(TokenKind::RBracket, "`]`", open)?;
        Ok(values)
    }
}
