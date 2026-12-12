use plumb::syntax::diag::Code;
use plumb::syntax::lexer::{Kw, Token, TokenKind, lex};
use plumb::syntax::span::{FileId, SourceFile, Span};

fn spelling<'a>(file: &'a SourceFile, token: &Token) -> &'a str {
    &file.text[token.span.start as usize..token.span.end as usize]
}

#[test]
fn all_reserved_keywords_and_contextual_identifiers() {
    let keywords = "import assumption assumptions catalogue release artifact table nuisance convention measurement inference prediction theory audit against condition def claim compare scope role roles fit correlated rule extends axes rows includes value noise transform shared bounded select conditioned derived supersedes assuming assume predict grants at witness accept expect check open requires valid along forall exists let if then else in as and or not by under invariant supports conflicts";
    let contextual = "on when from after mask covariate censor truncate observed latent inf cov pin emit view free projected linear";
    let file = SourceFile::new(
        "keywords",
        format!("{keywords} {contextual} _name Z9 measurement2"),
    );
    let lexed = lex(&file);
    assert!(lexed.diagnostics.is_empty());
    assert_eq!(Kw::ALL.len(), keywords.split_whitespace().count());
    for ((token, word), kw) in lexed
        .tokens
        .iter()
        .zip(keywords.split_whitespace())
        .zip(Kw::ALL)
    {
        assert_eq!(token.kind, TokenKind::Kw(*kw));
        assert_eq!(spelling(&file, token), word);
        assert_eq!(kw.as_str(), word);
    }
    assert!(
        lexed.tokens[Kw::ALL.len()..lexed.tokens.len() - 1]
            .iter()
            .all(|t| t.kind == TokenKind::Ident)
    );
}

#[test]
fn punctuation_and_aliases_share_token_kinds() {
    use TokenKind::*;
    let file = SourceFile::with_id(
        FileId(8),
        "operators",
        "( ) [ ] , . : | ~ = +- { } => -> + - * / ^ == != < <= > >= ≤ ≥ ≠ → ⇒ ∀ ∃ ∈ ∞",
    );
    let lexed = lex(&file);
    let expected = [
        LParen,
        RParen,
        LBracket,
        RBracket,
        Comma,
        Dot,
        Colon,
        Pipe,
        Tilde,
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
        Le,
        Ge,
        NotEq,
        Arrow,
        FatArrow,
        Kw(plumb::syntax::lexer::Kw::Forall),
        Kw(plumb::syntax::lexer::Kw::Exists),
        Kw(plumb::syntax::lexer::Kw::In),
        Ident,
        Eof,
    ];
    assert!(lexed.diagnostics.is_empty());
    assert_eq!(
        lexed
            .tokens
            .iter()
            .map(|token| token.kind)
            .collect::<Vec<_>>(),
        expected
    );
    let infinity = &lexed.tokens[expected.len() - 2];
    assert_eq!(spelling(&file, infinity), "∞");
    assert_eq!(infinity.span.file, FileId(8));
    assert_eq!(infinity.span.end - infinity.span.start, 3);
}

#[test]
fn decimal_boundaries_and_touching_unit() {
    use TokenKind::*;
    let file = SourceFile::new("numbers", "00 12.3 5e0 6E+24 7e-04 8. .9 1eV");
    let lexed = lex(&file);
    assert!(lexed.diagnostics.is_empty());
    assert_eq!(
        lexed
            .tokens
            .iter()
            .map(|t| (t.kind, spelling(&file, t)))
            .collect::<Vec<_>>(),
        [
            (Number, "00"),
            (Number, "12.3"),
            (Number, "5e0"),
            (Number, "6E+24"),
            (Number, "7e-04"),
            (Number, "8"),
            (Dot, "."),
            (Dot, "."),
            (Number, "9"),
            (Number, "1"),
            (Ident, "eV"),
            (Eof, ""),
        ],
    );
}

#[test]
fn missing_exponent_digits_leave_following_tokens() {
    let file = SourceFile::new("exponent", "1e+ 2E- 3e");
    let lexed = lex(&file);
    assert_eq!(
        lexed
            .tokens
            .iter()
            .map(|t| spelling(&file, t))
            .collect::<Vec<_>>(),
        ["1", "e", "+", "2", "E", "-", "3", "e", ""]
    );
    assert_eq!(
        lexed
            .diagnostics
            .iter()
            .map(|d| (
                d.code,
                &file.text[d.primary.span.start as usize..d.primary.span.end as usize]
            ))
            .collect::<Vec<_>>(),
        [
            (Code::MalformedNumber, "e+"),
            (Code::MalformedNumber, "E-"),
            (Code::MalformedNumber, "e")
        ]
    );
}

#[test]
fn comments_do_not_reset_newline_before() {
    let file = SourceFile::new("comments", "  a -- α\r\n-- two\n\tb c\r d\n -- last");
    let lexed = lex(&file);
    assert_eq!(
        lexed
            .comments
            .iter()
            .map(|s| &file.text[s.start as usize..s.end as usize])
            .collect::<Vec<_>>(),
        ["-- α", "-- two", "-- last"],
    );
    assert_eq!(
        lexed
            .tokens
            .iter()
            .map(|t| (spelling(&file, t), t.newline_before))
            .collect::<Vec<_>>(),
        [
            ("a", false),
            ("b", true),
            ("c", false),
            ("d", true),
            ("", true)
        ]
    );
}

#[test]
fn escaped_strings_do_not_start_comments() {
    let literal = r#""quotes \" slashes \\ newlines \n tabs \t -- café""#;
    let file = SourceFile::new("strings", format!("{literal}-- comment"));
    let lexed = lex(&file);
    assert!(lexed.diagnostics.is_empty());
    assert_eq!(lexed.tokens[0].kind, TokenKind::Str);
    assert_eq!(spelling(&file, &lexed.tokens[0]), literal);
    assert_eq!(
        lexed.comments,
        [Span::new(
            FileId(0),
            literal.len() as u32,
            file.text.len() as u32
        )]
    );
    assert!(!lexed.tokens[1].newline_before);
}

#[test]
fn broken_strings_and_unknown_characters_have_byte_spans() {
    let file = SourceFile::with_id(FileId(5), "bad", "\"a\\q\né\n~");
    let lexed = lex(&file);
    assert_eq!(lexed.tokens[0].kind, TokenKind::Str);
    assert_eq!(lexed.tokens[1].kind, TokenKind::Unknown);
    assert_eq!(lexed.tokens[1].span, Span::new(FileId(5), 5, 7));
    assert!(lexed.tokens[1].newline_before);
    assert_eq!(lexed.tokens[2].kind, TokenKind::Tilde);
    assert_eq!(
        lexed.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
        [
            Code::UnterminatedString,
            Code::UnexpectedChar,
            Code::UnexpectedChar
        ],
    );
}

#[test]
fn empty_source_has_one_eof_token() {
    let file = SourceFile::with_id(FileId(9), "empty", "");
    let lexed = lex(&file);
    assert_eq!(
        lexed.tokens,
        [Token {
            kind: TokenKind::Eof,
            span: Span::new(FileId(9), 0, 0),
            newline_before: false,
        }]
    );
    assert!(lexed.diagnostics.is_empty());
    assert!(lexed.comments.is_empty());
}

#[test]
fn question_mark_is_an_expression_hole() {
    let lexed = lex(&SourceFile::new("question", "?"));
    assert!(lexed.diagnostics.is_empty());
    assert_eq!(lexed.tokens[0].kind, TokenKind::Hole);
}
