mod tests {
    use plumb::runner::camb::{SpectrumFile, spectrum_column};
    use plumb::syntax::lower::SPECTRUM_BACKENDS;

    #[test]
    fn every_spectrum_binding_reads_its_own_column() {
        for name in SPECTRUM_BACKENDS {
            assert!(spectrum_column(name).is_some(), "{name}");
        }
        for (name, column) in [
            ("camb.lensed_tt", Some((SpectrumFile::Lensed, 0))),
            ("camb.lensed_ee", Some((SpectrumFile::Lensed, 1))),
            ("camb.lensed_te", Some((SpectrumFile::Lensed, 3))),
            (
                "camb.lens_potential_pp",
                Some((SpectrumFile::LensPotential, 4)),
            ),
            ("camb.lensed_bb", None),
            ("camb.lens_potential_tt", None),
        ] {
            assert_eq!(spectrum_column(name), column, "{name}");
        }
    }
}
