mod tests {
    use plumb::runner::BackendPin;
    use plumb::runner::class::*;
    use std::path::Path;

    #[test]
    fn reio_none_is_specific_to_public_class() {
        let pin = BackendPin {
            executable: Path::new("class"),
            sha256: None,
        };
        let class = ["0.672512", "0.02223208", "0.11984693", "2.0328", "1"].map(String::from);
        let ede = ["0.7087", "0.022606", "0.12736", "0.09", "3.54", "2.76"].map(String::from);
        let class = Solver::Class(pin).config(&class, false).unwrap();
        let ede = Solver::Ede(pin).config(&ede, false).unwrap();
        assert!(
            class
                .lines()
                .any(|line| line == "reio_parametrization = reio_none")
        );
        assert!(!ede.contains("reio_parametrization"));
    }
}
