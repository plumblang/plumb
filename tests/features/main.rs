mod authoring_diagnostics;
mod automatic_methods;
mod axioms;
mod backend_ranges;
mod bounded_offsets;
mod cli_ergonomics;
mod conflict_core_minimality;
mod def_guards;
mod derivation_towers;
mod experiments;
mod expression_holes;
mod fidelity_budgets;
mod gaussian_precision;
mod lineage;
mod lsp;
mod math_identifiers;
mod non_rect_and_multi_coord;
mod ode_surrogates;
mod open_goals;
mod overrides_and_hitting_sets;
mod quantified_quadrature;
mod role_coordinates;
mod scaled_columns;
mod scope_completeness;
mod selected_observations;
mod table_primitives;
mod taylor_escalation;
mod theory_composition;
mod vectors_and_interpolation;

fn cli(dir: &std::path::Path, args: &[&str]) -> std::process::Output {
    std::process::Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(dir)
        .env("PLUMB_CACHE_DIR", dir.join(".test-cache"))
        .args(args)
        .output()
        .unwrap()
}

fn ids(report: &serde_json::Value, bucket: &str) -> Vec<String> {
    report[bucket]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["id"].as_str().unwrap().to_owned())
        .collect()
}
