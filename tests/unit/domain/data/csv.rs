mod tests {
    use plumb::domain::data::csv::*;
    #[test]
    fn table_and_matrix_fail_closed() {
        let cfg = Config::default();
        for text in [
            "a,a\n1,2",
            "a,b\n1",
            "a,b\nNaN,1",
            "a\r\n1\n",
            "a\n\n",
            "a,b\n1,",
            "\u{feff}a\n1",
        ] {
            assert!(decode(text.as_bytes(), &cfg).is_err(), "{text:?}");
        }
        let spaces = Config {
            delimiter: ' ',
            ..cfg.clone()
        };
        assert!(decode(b"a b\n1 2", &spaces).is_ok());
        assert!(decode(b"a b\n1  2", &spaces).is_err());
        let cfg = Config {
            layout: Layout::CountPrefixed,
            delimiter: ' ',
            ..cfg
        };
        assert!(decode(b"2\n1\n0\n0\n1", &cfg).is_ok());
        assert!(decode(b"3\n1 0\n0 1", &cfg).is_err());
    }
    #[test]
    fn quoted_fields_preserve_data_and_unescape_once() {
        let cfg = Config {
            labels: vec!["row,id".into()],
            objects: Some("object".into()),
            ..Config::default()
        };
        let bytes = concat!(
            r#""row,id",object,"flux""#,
            "\r\n",
            r#""NGC 4258, maser","name ""A""","1.25""#,
            "\r\n"
        )
        .as_bytes();
        let Data::Table(table) = decode(bytes, &cfg).unwrap() else {
            panic!("expected table");
        };
        assert_eq!(table.header, ["row,id", "object", "flux"]);
        assert_eq!(table.labels, ["NGC 4258, maser"]);
        assert_eq!(table.objects, ["name \"A\""]);
        assert_eq!(table.rows[0], ["NGC 4258, maser", "name \"A\"", "1.25"]);
    }

    #[test]
    fn quoted_matrices_preserve_lexemes_and_decimal_symmetry() {
        let cfg = Config {
            layout: Layout::Matrix,
            ..Config::default()
        };
        let Data::Dense(dense, asymmetric, lexemes) = decode(
            concat!(r#""2","1.0000000000000000001""#, "\n", r#"1,"2""#).as_bytes(),
            &cfg,
        )
        .unwrap() else {
            panic!("expected matrix");
        };
        assert_eq!(&*dense.data, &[2., 1., 1., 2.]);
        assert!(!dense.exact);
        assert_eq!(asymmetric, Some((1, 0)));
        assert_eq!(lexemes, ["2", "1.0000000000000000001", "1", "2"]);
        let cfg = Config {
            layout: Layout::CountPrefixed,
            delimiter: ' ',
            ..cfg
        };
        let Data::Dense(dense, None, _) = decode(
            concat!(r#""2""#, "\n", r#"1 "0""#, "\n", r#""0" 1"#).as_bytes(),
            &cfg,
        )
        .unwrap() else {
            panic!("expected symmetric count-prefixed matrix");
        };
        assert_eq!(dense.shape, [2, 2]);
    }

    #[test]
    fn refuses_bad_quoting_and_identity() {
        let cfg = Config {
            labels: vec!["id".into()],
            ..Config::default()
        };
        for (bytes, error) in [
            ("id,v\na,\"1", "CSV line 2, column 2: unclosed quote"),
            (
                "id,v\n\"a\nb\",1",
                "CSV line 2, column 1: unclosed quote; quoted fields must stay on one line",
            ),
            (
                "id,v\na,\"1\"q",
                "CSV line 2, column 2: unexpected character 'q' after closing quote",
            ),
            (
                "id,v\na,\"1\" ",
                "CSV line 2, column 2: unexpected character ' ' after closing quote",
            ),
            (
                "id,v\na, \"1\"",
                "CSV line 2, column 2: quote inside an unquoted field",
            ),
            (
                "id,v\na,1\"2",
                "CSV line 2, column 2: quote inside an unquoted field",
            ),
            (
                "id,v\na, 1",
                "CSV line 2, column 2: unquoted field has leading or trailing whitespace",
            ),
            (
                "id,v\na,\" 1\"",
                "CSV line 2, column `v`: invalid decimal ` 1`",
            ),
            (
                "id,v\na,\"NaN\"",
                "CSV line 2, column 2: empty or non-finite value",
            ),
            (
                "id,v\na,",
                "CSV line 2, column 2: empty or non-finite value",
            ),
            ("id,v\na", "CSV line 2 has 1 columns, expected 2"),
            (
                "id,\"id\"\na,1",
                "CSV line 1, column 2: duplicate table header `id`",
            ),
            ("v\n1", "CSV line 1: missing column `id`"),
            ("id,v\n\"a\",1\na,2", "CSV line 3: duplicate row label `a`"),
            ("id,v\r\na,1\nb,2", "CSV line 2: mixed line endings"),
            ("id,v\na,1\r", "CSV line 2: bare carriage return"),
            ("\u{feff}id,v\na,1", "byte order mark"),
            (
                "version https://git-lfs.github.com/spec/v1\n",
                "Git LFS pointer",
            ),
        ] {
            let detail = decode(bytes.as_bytes(), &cfg).unwrap_err().0;
            assert!(detail.contains(error), "{bytes:?}: {detail}");
        }
    }

    #[test]
    fn identifies_matrix_rows_and_columns_in_errors() {
        let cfg = Config {
            layout: Layout::Matrix,
            ..Config::default()
        };
        for (input, expected) in [
            ("1,2\r\n3", "CSV line 2 has 1 columns, expected 2"),
            (
                "1,2\r\n3,4x",
                "CSV matrix line 2, column 2: invalid decimal `4x`",
            ),
            (
                "1,2\n3,1e309",
                "CSV line 2, column 2: decimal `1e309` exceeds the normal binary64 range",
            ),
        ] {
            assert_eq!(decode(input.as_bytes(), &cfg).unwrap_err().0, expected);
        }
    }
}
