# Plumb

**Plumb is a formal verification language and strict referee for empirical and theoretical physics — built for physicists and their AI agents.**

Most serious mistakes in physics happen in the hidden plumbing: smuggling theory ontology into raw measurements, adding deterministic worst-case systematic bounds in quadrature with random noise, double-counting or failing to cancel shared calibration errors, circular calibration, treating correlated marginals as independent, or missing multi-step indirect contradictions.

Plumb makes all of that explicit in **`.plumb` files** stacked on top of a verified standard library (`std/`):
- **All scientific meaning lives in `.plumb`** (units, constants, assumptions, shared biases, declared roles, measurements, model-conditioned inferences, theories, predictions, rules, claims, comparisons, scopes) — with optional **Lean 4** `.lean` proofs (`by lean`) and local Lake projects for general formal mathematics, including inside `std/`.
- **Raw files hold data only** (strict JSON tables, covariance matrices, axis manifests), pinned by exact-byte SHA-256 in `plumb.lock` alongside referenced `.lean` proof sources.
- **Fast Rust core, bring-your-own MCMC & fitters** — verify exact fixed-point $\chi^2$ and Gaussian log-likelihood parity before sampling (`plumb parity`), then certify joint draws independently (`plumb audit --witness`).
- **Honest verdicts, never fake scores** — every obligation emits a clear algebraic disposition (`Compared`, `ConditionalResult`, `Conflict`, `NonIdentifiable`, `SystematicsLimited`, `Blocked`, `OutOfScope`, `Unassessed`, or `Unresolved`) in a tamper-evident `receipt.json`.

## A 15-Line Example

```plumb
import std.cosmology.hubble_ladder

-- Compare Planck 2018 H0 vs SH0ES 2022 H0 across a full parameter box:
-- Plumb certifies chi2 = 322624 / 13117 ~= 24.60 > 16 everywhere in [60, 80] km/s/Mpc.
compare planck_vs_shoes_h0 : planck_2018_h0, shoes_2022_h0 ~ flat_lcdm_hubble_network
  at     H0 in [60 km/s/Mpc, 80 km/s/Mpc], r_d = 147.09 Mpc, Omega_m = 0.3
  accept chi2 <= 16
  expect conflict certified_enclosure
  by consistency_graph
```

## Quickstart

Build or run Plumb directly with Cargo:

```sh
cargo run --locked --bin plumb -- doc                      # browse the built-in user guide
cargo run --locked --bin plumb -- validate                 # validate std/ and examples/
cargo run --locked --bin plumb -- check std/cosmology/hubble_ladder.plumb
cargo run --locked --bin plumb -- check examples/cosmology/desi_bao.plumb --out runs/demo
cargo run --locked --bin plumb -- trace runs/demo/receipt.json
```

For your own workspace:

```sh
plumb lock my_project                          # freeze module & JSON data hashes in plumb.lock
plumb check my_project/analysis.plumb          # run checks and inspect verdicts
plumb validate my_project                      # verify lockfile, strict JSON, and all `expect`s
```

## User Documentation (Humans & AI Agents)

Start with the live, website-ready user guide in [guide/](guide/SUMMARY.md) — or read it offline right from the CLI:

```sh
plumb doc                  # list all guide topics
plumb doc quickstart       # 5-minute walkthrough
plumb doc language         # complete .plumb syntax, units, and JSON data schemas
plumb doc biases           # statistical covariance vs deterministic bounds & cancellation
plumb doc ladders          # stacking modules, cycles, circular calibration & MUS
plumb doc --search "mus"   # search the entire guide
plumb doc --all            # export the full guide in one Markdown stream (great for AI agents)
```

AI agents working with Plumb can also start at [llms.txt](llms.txt).

### Guide Chapters

1. [Mental Model: How Plumb Thinks](guide/01-mental-model.md)
2. [Quickstart & Everyday Workflow](guide/02-quickstart.md)
3. [The `.plumb` Language Reference](guide/03-language.md)
4. [Uncertainties, Biases & Selection](guide/04-biases-and-errors.md)
5. [Stacking Modules, Lineage & Indirect Contradictions](guide/05-composition-and-ladders.md)
6. [Verdicts, Receipts & CLI Reference](guide/06-verdicts-and-receipts.md)
7. [Built-In Checkers & Diagnostics](guide/07-checkers-and-diagnostics.md)
8. [Standard Library (`std/`) Reference](guide/08-std-reference.md)

## Contributing to Plumb

For repository architecture, pure-core invariants, and review policy, see [AGENTS.md](AGENTS.md), [docs/architecture.md](docs/architecture.md), [docs/vocabulary.md](docs/vocabulary.md), and [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[BSD 3-Clause](LICENSE).
