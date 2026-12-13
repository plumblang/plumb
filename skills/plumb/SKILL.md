---
name: plumb
description: Use the Plumb CLI to write, run or review .plumb physics analyses, test theories against observations, and explain verdicts, assumptions and missing evidence.
---

# Check a physics claim with Plumb

Identify the observable, units, data source, uncertainty model, parameter domain and acceptance criterion. Keep the researcher's inputs and thresholds fixed. Say which essential information is missing if the question cannot yet be tested.

Run `plumb --version`. If unavailable, point to https://plumb-lang.sh/download. Use the installed guide for exact syntax. `plumb doc quickstart` includes a CSV example, `plumb doc --search "conditioned on"` finds relevant sections and `plumb doc std.core` shows module source. Start in the researcher's workspace or a fresh directory. An ordinary check needs no lockfile.

## Make the prediction executable

A role identifies the physical quantity. A measurement and its prediction use the same role. Here is a complete illustrative `main.plumb` with a fixed test point.

```plumb
role lab.length: m "Gauge length."

measurement reading: lab.length {
  value 1.20 m
  noise gaussian(sigma = 0.02 m)
}

theory gauge {
  param length: m
  predict lab.length = length
}

compare test: reading ~ gauge
  at length = 1.23 m
  accept chi2 <= 4
  by gaussian_ldlt
```

Run `plumb check main.plumb --out result` and read the findings. Use a fresh output directory for each attempt. In this example `COMPARED(chi2=9/4)` means χ² = 9 ÷ 4 = 2.25, within the limit of 4. A conflict or a blocked check can also exit successfully. Use `plumb why result/receipt.json --obligation test` for the evidence and `plumb trace result/receipt.json` for assumptions and shared inputs. For a syntax error run `plumb explain CODE` with the reported code.

## Preserve the physics

- Match the actual quantity, coordinate, object and row order. For tabular data use the labelled CSV and axes pattern in `plumb doc quickstart`. Keep every required row.
- Use `measurement` for direct observations. For a derived result use `inference` with `derived from` for source identities. When two summaries use the same external observations with no local definition, give both the same opaque tag, e.g. `derived from benchmark.run_a`.
- Record model dependence with `conditioned on fit_name requires regime.premise`. If the proposed physics breaks that premise, find an earlier usable observation or report the gap. See `plumb doc ladders`.
- Use the supplied covariance. Declare each common Gaussian calibration once as a `nuisance` and each hard error limit as `bounded`. Attach the same symbol with the signed `shared … along …` response wherever it acts. Account for terms already included in covariance. Unknown overlap requires evidence before combining results. See `plumb doc biases`.
- Use `at` for specified values. A parameter's `in` interval is a default search range. Use `where` for a hard physical restriction. For a range, look up `plumb show consistency_graph`. Test jointly when one assignment must satisfy all observations. Passing separate checks may use incompatible values. Never refit a supplied point or loosen a cut to force agreement.

## Check against an existing study

Discover constraints with `plumb list scopes`, `plumb list modules --filter TERM` and `plumb requirements --scope SCOPE`. Inspect the relevant module with `plumb doc MODULE`. Preserve the study's observations, budgets and locks. Run `plumb audit candidate.plumb --scope SCOPE --theory THEORY --out run` or use `--case NAME` for a named experiment. For a workspace scope verify the supplied lock. For gaps inspect `body.open_goals` in the receipt and `plumb doc verdicts`.

## Report what the evidence supports

Return the source, reproduction command, receipt path or exact refusal, and a short physical interpretation. Match the finding to the requested point or range. Quote the actual verdict and full score, including any denominator or interval, before comparing it with the cut. Identify dependencies and untested observations. A point conflict excludes that point. A verified witness establishes feasibility. A missing premise blocks a check, an exhausted search is unresolved, and a bounded shift can make the answer systematics-limited. Report study admission separately. An accommodation can absorb an existing discrepancy without independent predictive success.
