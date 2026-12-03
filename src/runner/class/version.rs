pub(super) fn header(log: &str) -> Result<Option<&str>, &'static str> {
    let mut headers = log
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("Running CLASS version"))
        .filter(|suffix| suffix.is_empty() || suffix.starts_with(char::is_whitespace));
    let version = headers.next();
    if headers.next().is_some() {
        return Err("CLASS reported its version more than once");
    }
    Ok(version)
}
