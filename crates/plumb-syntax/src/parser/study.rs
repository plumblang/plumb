use super::{Kw, Parsed, Parser, Span, Spanned, StrLit, Study, StudyEntry, TokenKind};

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
            } else if self.eat_word("reviewed").is_some() {
                StudyEntry::Reviewed(self.path()?)
            } else {
                return Err(self.expected("`datasets`, `source`, `fit`, `identity` or `reviewed`"));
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
