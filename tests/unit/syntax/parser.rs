mod endpoint_scope_tests {
    use plumb::syntax::diag::Code;
    use plumb::syntax::parser::*;
    use plumb::syntax::span::SourceFile;

    #[test]
    fn endpoint_block_requires_the_contour_checker_and_one_observation() {
        for block in [
            "check endpoint: edge by gaussian_ldlt",
            "check endpoint: edge, other by exclusion_contour",
        ] {
            let file = SourceFile::new("entry.plumb", format!("scope frozen {{ {block} }}"));
            let parsed = parse(&file);
            assert_eq!(parsed.diagnostics.len(), 1, "{block}: {parsed:?}");
            let diagnostic = &parsed.diagnostics[0];
            assert_eq!(diagnostic.code, Code::UnexpectedToken, "{block}");
            assert_eq!(
                file.slice(diagnostic.primary.span),
                block.rsplit_once(" by ").unwrap().1,
            );
        }
    }

    #[test]
    fn endpoint_scope_block_formats_and_round_trips() {
        let file = SourceFile::new(
            "entry.plumb",
            "scope frozen { check endpoint:edge by exclusion_contour }",
        );
        let parsed = parse(&file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let formatted = format(&parsed.module, &file);
        assert_eq!(
            formatted,
            "scope frozen {\n  check endpoint: edge by exclusion_contour\n}\n"
        );
        let canonical = SourceFile::new("formatted.plumb", &formatted);
        let again = parse(&canonical);
        assert!(again.diagnostics.is_empty(), "{:?}", again.diagnostics);
        assert_eq!(dump(&again.module), dump(&parsed.module));
        assert_eq!(format(&again.module, &canonical), formatted);
    }
}

mod reciprocal_tests {
    use plumb::syntax::parser::*;
    use plumb::syntax::span::SourceFile;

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

mod rule_validity_tests {
    use plumb::syntax::parser::*;
    use plumb::syntax::span::SourceFile;

    #[test]
    fn rule_validity_clauses_round_trip() {
        for body in ["= elapsed / 1 s", "{ demo.result = elapsed / 1 s }"] {
            let text = format!(
                "rule response: (demo.elapsed) -> demo.result\n valid when elapsed >= -1 s -- lower\n valid when 2 s > demo.elapsed\n {body}\n"
            );
            let file = SourceFile::new("entry", text);
            let parsed = parse(&file);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let formatted = format(&parsed.module, &file);
            assert!(formatted.contains("valid when elapsed >= -1 s -- lower"));
            assert!(formatted.contains("valid when 2 s > demo.elapsed"));
            let formatted = SourceFile::new("formatted", formatted);
            let again = parse(&formatted);
            assert!(again.diagnostics.is_empty());
            assert_eq!(dump(&again.module), dump(&parsed.module));
        }
    }

    #[test]
    fn rule_validity_requires_when_and_a_predicate() {
        for clause in ["valid elapsed > 0 s", "valid when", "valid when elapsed >"] {
            let file = SourceFile::new(
                "entry",
                format!("rule response: (demo.elapsed) -> demo.result {clause} = elapsed / 1 s"),
            );
            assert!(!parse(&file).diagnostics.is_empty(), "{clause}");
        }
    }
}
