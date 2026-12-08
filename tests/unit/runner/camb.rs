mod tests {
    use plumb::runner::camb::lensed_column;
    use plumb::syntax::lower::SPECTRUM_BACKENDS;

    #[test]
    fn every_spectrum_binding_reads_its_own_lensed_column() {
        for name in SPECTRUM_BACKENDS {
            assert!(lensed_column(name).is_some(), "{name}");
        }
        for (name, column) in [
            ("camb.lensed_tt", Some(0)),
            ("camb.lensed_ee", Some(1)),
            ("camb.lensed_te", Some(3)),
            ("camb.lensed_bb", None),
        ] {
            assert_eq!(lensed_column(name), column, "{name}");
        }
    }
}
