use plumb::syntax::lexer::lex;
use plumb::syntax::parser::{Parse, dump, format, parse};
use plumb::syntax::span::SourceFile;
use std::fs;
use std::path::{Path, PathBuf};

const WIDTH: usize = 100;

fn plumb_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            plumb_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "plumb") {
            out.push(path);
        }
    }
}

fn corpus() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = Vec::new();
    for dir in ["std", "examples"] {
        plumb_files(&root.join(dir), &mut paths);
    }
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let name = path.strip_prefix(root).unwrap().display().to_string();
            (name, fs::read_to_string(path).unwrap())
        })
        .collect()
}

fn comments(file: &SourceFile, parsed: &Parse) -> Vec<String> {
    let mut texts: Vec<_> = parsed
        .module
        .comments
        .iter()
        .map(|span| file.slice(*span).trim_end().to_owned())
        .collect();
    texts.sort();
    texts
}

fn first_difference(left: &str, right: &str) -> String {
    left.lines()
        .zip(right.lines())
        .enumerate()
        .find(|(_, (a, b))| a != b)
        .map_or_else(
            || "line counts differ".into(),
            |(line, (a, b))| format!("line {}: `{a}` vs `{b}`", line + 1),
        )
}

fn round_trip(name: &str, source: &str) -> Result<String, String> {
    let file = SourceFile::new(name, source);
    let parsed = parse(&file);
    if !parsed.diagnostics.is_empty() {
        return Err(format!("{name}: source has {:?}", parsed.diagnostics[0]));
    }
    let once = format(&parsed.module, &file);
    let again = SourceFile::new(name, once.as_str());
    let reparsed = parse(&again);
    if !reparsed.diagnostics.is_empty() {
        return Err(format!(
            "{name}: formatted output has {:?}",
            reparsed.diagnostics[0]
        ));
    }
    if dump(&reparsed.module) != dump(&parsed.module) {
        return Err(format!("{name}: formatting changed the parse"));
    }
    if comments(&again, &reparsed) != comments(&file, &parsed) {
        return Err(format!("{name}: formatting lost or duplicated comments"));
    }
    let twice = format(&reparsed.module, &again);
    if twice != once {
        return Err(format!(
            "{name}: format is not idempotent at {}",
            first_difference(&once, &twice)
        ));
    }
    Ok(once)
}

fn canonical(source: &str) -> String {
    round_trip("layout.plumb", source).unwrap_or_else(|error| panic!("{error}"))
}

#[test]
fn layout_corpus_round_trips_and_is_idempotent() {
    let mut failures = Vec::new();
    let mut wide = 0;
    for (name, source) in corpus() {
        match round_trip(&name, &source) {
            Ok(formatted) => {
                wide += formatted
                    .lines()
                    .filter(|line| line.chars().count() > WIDTH)
                    .count();
            }
            Err(error) => failures.push(error),
        }
    }
    eprintln!("lines still wider than {WIDTH} columns after formatting: {wide}");
    assert!(
        failures.is_empty(),
        "{} files fail:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn layout_keeps_injected_comments_at_every_token_gap() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut failures = Vec::new();
    let mut checked = 0;
    for name in [
        "std/astronomy/supernovae/slsn_magnetar.plumb",
        "std/astronomy/supernovae/des_dovekie.plumb",
        "examples/cosmology/ode_surrogate/quintessence.plumb",
        "std/cosmology.plumb",
    ] {
        let source = fs::read_to_string(root.join(name)).unwrap();
        let file = SourceFile::new(name, source.as_str());
        let parsed = parse(&file);
        let mut kinds = Vec::new();
        for item in &parsed.module.items {
            let kind = std::mem::discriminant(&item.kind);
            let text = file.slice(item.span);
            let item_file = SourceFile::new(name, text);
            let item_parse = parse(&item_file);
            let tokens = lex(&item_file).tokens;
            if kinds.contains(&kind)
                || tokens.len() > 400
                || !item_parse.diagnostics.is_empty()
                || !item_parse.module.comments.is_empty()
            {
                continue;
            }
            kinds.push(kind);
            let base = dump(&item_parse.module);
            for token in &tokens[..tokens.len().saturating_sub(2)] {
                let at = token.span.end as usize;
                for comment in [" -- gap\n", "\n-- gap\n"] {
                    let case = format!("{}{comment}{}", &text[..at], &text[at..]);
                    let case_file = SourceFile::new(name, case.as_str());
                    let case_parse = parse(&case_file);
                    if !case_parse.diagnostics.is_empty() || dump(&case_parse.module) != base {
                        continue;
                    }
                    checked += 1;
                    let place = format!("{name} at byte {} of item {:?}", at, item.span);
                    match round_trip(name, &case) {
                        Ok(formatted) if formatted.matches("-- gap").count() == 1 => {}
                        Ok(formatted) => failures.push(format!("{place}: {formatted}")),
                        Err(error) => failures.push(format!("{place}: {error}")),
                    }
                }
            }
        }
    }
    assert!(checked > 200, "only {checked} comment placements checked");
    assert!(
        failures.is_empty(),
        "{} of {checked} placements fail:\n{}",
        failures.len(),
        failures
            .iter()
            .take(20)
            .map(|failure| failure.chars().take(600).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n---\n")
    );
}

#[test]
fn layout_breaks_let_chains_one_binding_per_line() {
    assert_eq!(
        canonical(
            "def grid(phase: d, lower: d, width: d): d = let g0 = lower in let g1 = if phase < g0 + width / 2 then g0 else g0 + width / 2 in let g2 = if phase < g1 + width / 4 then g1 else g1 + width / 4 in g2"
        ),
        "def grid(phase: d, lower: d, width: d): d =
    let g0 = lower in
    let g1 = if phase < g0 + width / 2 then g0 else g0 + width / 2 in
    let g2 = if phase < g1 + width / 4 then g1 else g1 + width / 4 in
    g2
"
    );
}

#[test]
fn layout_breaks_operators_before_calls() {
    assert_eq!(
        canonical(
            "def peak(energy: J, spin_time: s, diffusion: s, speed: km/s, floor: K): mag/d = slsn_400_ab_slope(diffusion, energy, spin_time, diffusion, speed, floor) + slsn_400_ab_slope(diffusion, energy, spin_time, diffusion, speed, floor)"
        ),
        "def peak(energy: J, spin_time: s, diffusion: s, speed: km/s, floor: K): mag/d =
    slsn_400_ab_slope(diffusion, energy, spin_time, diffusion, speed, floor)
        + slsn_400_ab_slope(diffusion, energy, spin_time, diffusion, speed, floor)
"
    );
    assert_eq!(
        canonical(
            "def total(x: m): m = combine(first_component_of(x), second_component_of(x), third_component_of(x), fourth_component_of(x))"
        ),
        "def total(x: m): m =
    combine(
        first_component_of(x),
        second_component_of(x),
        third_component_of(x),
        fourth_component_of(x)
    )
"
    );
}

#[test]
fn layout_hangs_long_lists_and_statements() {
    assert_eq!(
        canonical(
            "scope s {\n  allow regime.early_cmb_compression, ontology.standard_bbn_recombination, regime.single_momentum_neutrino, regime.hyrec_camb_epochs\n}"
        ),
        "scope s {
  allow regime.early_cmb_compression,
      ontology.standard_bbn_recombination,
      regime.single_momentum_neutrino,
      regime.hyrec_camb_epochs
}
"
    );
    assert_eq!(
        canonical(
            "assumption regime.long_named_assumption_for_layout: RegimeApproximation \"A statement that is long enough to push the declaration beyond the width.\""
        ),
        "assumption regime.long_named_assumption_for_layout: RegimeApproximation
    \"A statement that is long enough to push the declaration beyond the width.\"
"
    );
}

#[test]
fn layout_opens_ode_blocks_one_equation_per_line() {
    assert_eq!(
        canonical(
            "claim oscillator: ode t in [0, 1] { x' = v from 0 approx t - t^3 / 6 + t^5 / 120 - t^7 / 5040, v' = -x from 1 approx 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 } residual <= 0.00003, error <= 0.0001\n  by ode_residual"
        ),
        "claim oscillator: ode t in [0, 1] {
    x' = v from 0 approx t - t^3 / 6 + t^5 / 120 - t^7 / 5040,
    v' = -x from 1 approx 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320
} residual <= 0.00003, error <= 0.0001
  by ode_residual
"
    );
    assert_eq!(
        canonical(
            "claim decay: forall k in [0.5, 1], ode t in [0, 1] { y' = -k * y from 1 approx hat(t, k) } residual <= 0.00003, error <= 0.0001\n  by ode_residual"
        ),
        "claim decay: forall k in [0.5, 1],
    ode t in [0, 1] { y' = -k * y from 1 approx hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual
"
    );
    assert_eq!(
        canonical(
            "claim piecewise: ode t in [0, 2] { y' = -k * y from 1 within 0.001 } on [0, 1] { y approx s0(t, k) } residual <= 3e-5, error <= 1e-4 on [1, 2] { y approx s1(t, k) } residual <= 1e-4, error <= 1e-3\n  by ode_residual"
        ),
        "claim piecewise: ode t in [0, 2] {
    y' = -k * y from 1 within 0.001
}
on [0, 1] { y approx s0(t, k) } residual <= 3e-5, error <= 1e-4
on [1, 2] { y approx s1(t, k) } residual <= 1e-4, error <= 1e-3
  by ode_residual
"
    );
}

#[test]
fn layout_keeps_short_declarations_on_one_line() {
    let source = "def f(x: m): m = if x > 1 m then x else 2 * x\n";
    assert_eq!(canonical(source), source);
}

#[test]
fn layout_keeps_expression_comments_where_they_were_written() {
    assert_eq!(
        canonical(
            "def f(x: m): m =\n  -- leading part\n  first_component_of(x) -- the main term\n    + second_component_of(x)"
        ),
        "def f(x: m): m =
    -- leading part
    first_component_of(x) -- the main term
        + second_component_of(x)
"
    );
    assert_eq!(
        canonical(
            "def g(x: m): m = combine(\n  first_component_of(x), -- first\n  -- second follows\n  second_component_of(x)\n)"
        ),
        "def g(x: m): m =
    combine(
        first_component_of(x), -- first
        -- second follows
        second_component_of(x)
    )
"
    );
}

#[test]
fn layout_refuses_to_reflow_a_module_with_syntax_errors() {
    let source = "def broken( = 1\ndef fine = 1 + 2";
    let file = SourceFile::new("broken.plumb", source);
    let parsed = parse(&file);
    assert!(!parsed.diagnostics.is_empty());
    assert_eq!(format(&parsed.module, &file), source);
}

#[test]
fn coordinate_signatures_and_declared_axis_labels_keep_their_comments() {
    let source = r#"roles survey {
 radial_speed(
  radius: sky.projected_radius, -- at the adopted distance
  epoch: sky.observed_epoch
 ): km/s "Measured radial speed as a function of projected galactocentric radius and time."
}
role survey.temperature(radius: sky.projected_radius, epoch: sky.observed_epoch, channel: sky.spectroscopic_channel): K
artifact rings: Axes from "rings.json" rows 8
 coordinates (radius: sky.projected_radius from "R(kpc)",
 -- The release quotes observation times relative to the reference epoch.
 epoch: sky.observed_epoch from "t-t0")
"#;
    let formatted = canonical(source);
    assert!(formatted.contains("radius: sky.projected_radius from \"R(kpc)\""));
    assert!(formatted.contains("epoch: sky.observed_epoch from \"t-t0\""));
    assert!(
        formatted.lines().all(|line| line.len() <= WIDTH),
        "{formatted}"
    );
}
