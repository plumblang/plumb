use super::{
    CheckCache, CliError, Out, RunOptions, default_std_root, emit_static_error, require_plumb_file,
};
use clap::Args;
use plumb::runner::inspect::{Request, run};
use serde::Deserialize;
use std::path::PathBuf;

mod render;

#[derive(Args, Deserialize)]
struct Options {
    /// Path to a .plumb module.
    #[arg(value_name = "FILE")]
    target: PathBuf,
    /// Use a verified local standard library.
    #[arg(long)]
    std: Option<PathBuf>,
    /// Require and verify the workspace lockfile.
    #[arg(long)]
    #[serde(default)]
    locked: bool,
    /// Bypass the private verification cache.
    #[arg(long)]
    #[serde(default)]
    no_cache: bool,
    #[arg(skip)]
    #[serde(default)]
    offline: bool,
}

#[derive(Args, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expand {
    #[command(flatten)]
    #[serde(flatten)]
    options: Options,
    /// Select a theory by name, alias or graph ID.
    #[arg(long, value_name = "NAME")]
    theory: Option<String>,
}

#[derive(Args, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Impact {
    #[command(flatten)]
    #[serde(flatten)]
    options: Options,
    /// Name, qualified member, alias or graph ID to trace.
    #[arg(long, value_name = "NAME")]
    symbol: String,
}

pub struct Query(Options, Request);

impl Query {
    pub fn cached(&self) -> bool {
        !self.0.no_cache
    }
}

impl From<Expand> for Query {
    fn from(args: Expand) -> Self {
        Self(args.options, Request::Expand(args.theory))
    }
}

impl From<Impact> for Query {
    fn from(args: Impact) -> Self {
        Self(args.options, Request::Impact(args.symbol))
    }
}

pub fn command(
    Query(args, request): Query,
    json: bool,
    offline: bool,
    out: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let std = args.std.or_else(default_std_root);
    let options = RunOptions {
        std_root: std.as_deref(),
        locked: args.locked,
        cache: !args.no_cache,
        offline: offline || args.offline,
        ..RunOptions::default()
    };
    let report = require_plumb_file(&args.target)
        .and_then(|_| run(&args.target, request, options, cache))
        .map_err(|error| emit_static_error(json, None, error, Some(&args.target), false, out))?;
    if json {
        out.json(&report)
    } else {
        render::show(&report);
        Ok(())
    }
}
