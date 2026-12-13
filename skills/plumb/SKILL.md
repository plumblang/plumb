---
name: plumb
description: Use the Plumb CLI to write, run or review .plumb physics analyses, test theories against observations, and explain verdicts, assumptions and missing evidence.
---

# Check a physics claim with Plumb

Write a plain `.plumb` file. Start from the closest example below. Keep its keywords and punctuation. Replace the example's data with the researcher's observations, units, uncertainty model, parameter domain and threshold. Identify any missing evidence.

Run `plumb --version`. If unavailable, point to https://plumb-lang.sh/download. Use the installed guide for exact syntax. `plumb doc quickstart` includes a CSV example, `plumb doc --search "conditioned on"` finds relevant sections and `plumb doc std.core` shows module source. Start in the researcher's workspace or a fresh directory. An ordinary check needs no lockfile.

## Make the prediction executable

A role identifies the physical quantity. Use it after the measurement name and after `predict`. Write `theory name {` with no role in the header. Comments start with `--`. Here is a complete `main.plumb` for one fixed test point.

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

## Test derived results together

Put all results in one `compare` for a joint test. In this second complete example two independent experiments estimate a mass. The fixed prediction goes directly in the theory.

```plumb
role lab.mass: kg
inference fit_a: lab.mass = 9 +- 1 kg {
  derived from benchmark.trace_a
}
inference fit_b: lab.mass = 12 +- 2 kg {
  derived from benchmark.trace_b
}
theory scale {
  predict lab.mass = 10 kg
}
compare joint: fit_a, fit_b ~ scale
  accept chi2 <= 6
  by gaussian_ldlt
```

The joint χ² is 1 + 1 = 2. If both fits used the same raw trace, give both the same source tag. With no cross-covariance the joint check then reports `unknown_dataset_dependence`. Report the missing information. Never invent distinct sources to clear a block.

Before running, count the supplied results and check each against the file. Remove any copied example rows. Match each result to its actual raw source. Keep the `benchmark.` prefix on external tags. Check that exactly the right results share each tag. A wrong pair can produce the same refusal.

## Preserve the physics

- Match the actual quantity, coordinate, object and row order. For tabular data use the labelled CSV and axes pattern in `plumb doc quickstart`. Keep every required row.
- Use `measurement` for direct observations and `inference` for derived results. Use `benchmark.*` tags for external sources with no local definition.
- Record model dependence with `conditioned on fit_name requires regime.premise`. If the proposed physics breaks that premise, find an earlier usable observation or report the gap. See `plumb doc ladders`.
- Use the supplied covariance. Declare each common Gaussian calibration once as a `nuisance` and each hard error limit as `bounded`. Attach the same symbol with the signed `shared … along …` response wherever it acts. Account for terms already included in covariance. Unknown overlap requires evidence before combining results. See `plumb doc biases`.
- Use `at` for specified values. A parameter's `in` interval is a default search range. Use `where` for a hard physical restriction. For a range, look up `plumb show consistency_graph`. Test jointly when one assignment must satisfy all observations. Passing separate checks may use incompatible values. Never refit a supplied point or loosen a cut to force agreement.

## Check against an existing study

Discover constraints with `plumb list scopes`, `plumb list modules --filter TERM` and `plumb requirements --scope SCOPE`. Inspect the relevant module with `plumb doc MODULE`. Preserve the study's observations, budgets and locks. Run `plumb audit candidate.plumb --scope SCOPE --theory THEORY --out run` or use `--case NAME` for a named experiment. For a workspace scope verify the supplied lock. For gaps inspect `body.open_goals` in the receipt and `plumb doc verdicts`.

## Report what the evidence supports

Return the source, reproduction command, receipt path or exact refusal, and a short physical interpretation. Quote the actual verdict and full score, including any denominator or interval. A syntax error gives no scientific score. Check any `expect` clauses against the result. Two individual findings cannot establish a joint score. Identify dependencies and untested observations. A point conflict excludes that point. A verified witness establishes feasibility. A missing premise blocks a check, an exhausted search is unresolved, and a bounded shift can make the answer systematics-limited. Report study admission separately. An accommodation can absorb an existing discrepancy without independent predictive success.
