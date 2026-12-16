---
name: plumb
description: Use the Plumb CLI to write, run or review .plumb physics analyses, test theories against observations, and explain verdicts, assumptions and missing evidence.
---

# Check a physics claim with Plumb

First identify who supplies the evidence. For an existing study, keep its observations and write only the proposal. For a new analysis from raw inputs, start from the closest standalone example below. Preserve the units, uncertainty model, domain and acceptance criteria.

Run `plumb --version`. If unavailable, point to https://plumb-lang.sh/download. Use the installed guide for exact syntax. `plumb doc quickstart` includes a CSV example, `plumb doc --search "conditioned on"` finds relevant sections and `plumb doc std.core` shows module source. Start in the researcher's workspace or a fresh directory. An ordinary check needs no lockfile.

For a standard observation, fetch its data before going offline, for example `plumb data fetch std.gravity.cassini`. A regular `--out` run saves a receipt. For strict replay of your own analysis, first run `plumb lock .`, then `plumb check main.plumb --locked --out result` and `plumb replay result --target main.plumb`.

## Test against an existing study

Read the supplied files. Discover published studies with `plumb list scopes`, `plumb requirements --scope SCOPE` and `plumb doc MODULE`. A workspace scope must already be locked with its dependencies. Preserve the supplied lock. Omit `--locked` for a new proposal absent from that lock. The audit still checks the study's pins.

Suppose `observations.plumb` defines a scope called `weighing` that tests the role `lab.mass`. Your entire `candidate.plumb` can be this short.

```plumb
import observations
theory proposal {
  predict lab.mass = 10 kg
}
```

Run `plumb audit candidate.plumb --scope weighing --theory proposal --out result`. Use the actual module name without the `.plumb` suffix, the study's role and scope, and the proposed prediction. Use `--case NAME` for a named experiment. Inspect `body.open_goals` and `plumb doc verdicts` for gaps.

For a locked scope, stop at the theory's closing brace. Leave out `compare`, `audit`, roles, observations and cuts. An audit enforces which evidence the proposal must face. If given an observation module without a scope, import it and use its original names in your `compare`. A local definition can hide an import in an ordinary check.

## Find overlooked observations and test predictions

Run `plumb discover candidate.plumb --json` to search beyond imports. Check the catalogue, warnings, shared origins and premise statements. Use `matching_scopes` to find the whole test, including other observations. Read each candidate's `routes` separately. For each, look up the units and coordinates of `add_predictions`, check `review_premises` and follow `define_responses`. Report any `route_limits`. An open physical or measurement response needs a reviewed equation. Search results leave the original verdict unchanged. Keep sealed values out of the searched sources.

Use `plumb coverage candidate.plumb --scope SCOPE --json` to compare full audits. Read joint conflicts and their reported cores alongside individual checks. For a conflicting theory inspect `revision.alternatives` and the other observations in each prediction's `recheck` list. Report incomplete searches and untraced conflicts. Derive and justify any change, then rerun the entire scope. A suggested input can have no effect or break a passing check.

Add `--suggest` to search for discriminating measurements. Read `suggestions.shortlist` alongside `excluded`, `study_limits_exceeded`, `different_evidence` and `unseparated_pairs`. Check the routes and premises under `suggestions.roles`. Follow connected questions to `suggestions.open_responses`. Look for a common error that cancels in `suggestions.differences` and check `difference_search_limited`. Inspect the proposed pair with `--forecast ROLE --minus CONTROL`. Supply both `--size` and `--power` for a one-sided Gaussian precision target per pair. For a named role and two survivors use `--forecast ROLE`. Only a verified common point establishes overlap. Intersecting bounds can remain unresolved.

Try `plumb init timing --template laboratory` for the offline synthetic exercise in `plumb doc quickstart`. For a proposed experiment use `plumb doc forecast` and `plumb forecast candidate.plumb --study study.plumb --json`. Check sample reuse separately from precision and power. Before unblinding, record the commitment externally. Recompute it with `--verify` before scoring separate outcomes. Report when both explanations miss.

## Make a standalone prediction executable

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

For a shared fit, use the scores at the verified assignment. Values from separate fits may describe other points. Compare each score only with its own limit. A conflict core can omit observations. Its lower bound may differ from the full score.

## Report what the evidence supports

Return the source, reproduction command, receipt path or exact refusal, and a short physical interpretation. Quote the actual verdict and full score, including any denominator or interval. A syntax error gives no scientific score. Check any `expect` clauses against the result. Two individual findings cannot establish a joint score. Identify dependencies and untested observations. A point conflict excludes that point. A verified witness establishes feasibility. A missing premise blocks a check, an exhausted search is unresolved, and a bounded shift can make the answer systematics-limited. Report study admission separately. An accommodation can absorb an existing discrepancy without independent predictive success.
