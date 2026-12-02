# Plumb

**Plumb is a formal verification language for empirical and theoretical physics, built for physicists and their AI agents.**

Plumb checks how measurements, assumptions, and predictions fit together. It keeps bounded systematics outside statistical covariance, tracks shared calibration and data lineage, and tests whether one set of theory parameters can satisfy several observations.

- Write scientific declarations in `.plumb` files and import reusable definitions from `std`, with optional **Lean 4** proofs (`by lean`) for general formal mathematics.
- Store raw tables, covariance matrices, and axes in JSON. Pin their exact bytes (alongside referenced `.lean` sources) with `plumb lock`.
- Verify exact fixed-point $\chi^2$ and Gaussian log-likelihood parity before external MCMC or fitting (`plumb parity`), then certify draws independently (`plumb audit --witness`).
- Read the verdict and its assumptions for each check. Use `--out` to save a tamper-evident `receipt.json` and report.

Documentation and reference: **[plumb-lang.sh](https://plumb-lang.sh)**

## Install

**macOS and Linux:**

```sh
curl -LsSf https://plumb-lang.sh/install.sh | sh
```

**Windows (PowerShell):**

```powershell
irm https://plumb-lang.sh/install.ps1 | iex
```

Prebuilt archives, Windows `.msi` installers, SHA-256 checksums, and build attestations are also available on [GitHub Releases](https://github.com/sprajs/plumb/releases).

## Example

Save this as `h0_check.plumb` to compare the Planck 2018 and SH0ES 2022 Hubble constants.

```plumb
import std.cosmology.cmb.planck_2018
import std.astronomy.supernovae.shoes_2022

theory common_h0 {
  H0: km/s/Mpc
  assume ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity
  predict cosmo.hubble_constant = H0
    assuming calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography
}

compare h0_box_check: planck_2018_h0, shoes_2022_h0 ~ common_h0
  at H0 in [60 km/s/Mpc, 80 km/s/Mpc]
  accept chi2 <= 16
  expect conflict certified_enclosure
  by consistency_graph
```

With the `plumb` binary installed, run the check and inspect its assumption ledger.

```sh
plumb check h0_check.plumb --out runs/h0
plumb trace runs/h0/receipt.json h0_box_check
```

The best possible joint fit in the box has $\chi^2 \approx 24.60$, above the budget of 16. Plumb reports `conflict certified_enclosure`.

For a workspace with several modules or data files, pin the inputs and validate all checks.

```sh
plumb lock my_project
plumb validate my_project
```

## User Documentation (Humans & AI Agents)

The guide is available offline through the CLI. [Guide contents](guide/SUMMARY.md)

```sh
plumb doc                  # list all guide topics
plumb doc quickstart       # 5-minute walkthrough
plumb doc language         # complete .plumb syntax, units, and JSON data schemas
plumb doc biases           # statistical covariance vs deterministic bounds & cancellation
plumb doc ladders          # stacking modules, cycles, circular calibration & MUS
plumb doc --search "mus"   # search the entire guide
plumb doc --all            # export the full guide in one Markdown stream (great for AI agents)
```

For a compact language and CLI index, see [llms.txt](llms.txt).

### Guide Chapters

1. [Mental Model: How Plumb Thinks](guide/01-mental-model.md)
2. [Quickstart & Everyday Workflow](guide/02-quickstart.md)
3. [The `.plumb` Language Reference](guide/03-language.md)
4. [Uncertainties, Biases & Selection](guide/04-biases-and-errors.md)
5. [Stacking Modules, Lineage & Indirect Contradictions](guide/05-composition-and-ladders.md)
6. [Verdicts, Receipts & CLI Reference](guide/06-verdicts-and-receipts.md)
7. [Built-In Checkers & Diagnostics](guide/07-checkers-and-diagnostics.md)
8. [Standard Library (`std/`) Reference](guide/08-std-reference.md)

## License

[BSD 3-Clause](LICENSE).
