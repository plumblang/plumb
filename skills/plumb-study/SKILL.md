---
name: plumb-study
description: Test a proposed theory against a locked Plumb study and report the decision supported by its receipt.
---

# Test a proposal in Plumb

Read the supplied study, then write only the theory. Keep observations, scope, limits, units, dependencies and lock intact. For a study in `observations.plumb`, the import is `import observations`.

## Fixed predictions

Convert units first. Write one `predict` line per distinct role, using the role after the colon in each measurement or inference. Even if several results estimate the same role, give it one prediction. Use literal values for a fixed point. This is a whole candidate file.

```plumb
import observations
theory proposal {
  predict lamp.bright = 20 W
  predict lamp.dim = 10 W
}
```

Replace the lamp roles and numbers. End the file at the closing brace. Leave out parameters, observations, tests and audit statements.

## One shared parameter

Only if asked to find a value in a range, declare it **inside** the theory. Use that one symbol in all the predictions. Here is a different complete candidate.

```plumb
import observations
theory proposal {
  param k in [0, 9]
  predict lamp.bright = k * 2 W
  predict lamp.dim = k * 1 W
}
```

## Audit once and use the evidence

Run `plumb audit candidate.plumb --scope SCOPE --theory proposal --out result` with the actual scope. An existing study's lock protects its observations. Test a new proposal without changing that lock. Quote the exact command and the saved receipt path. A compiler error leaves no usable score.

- Use the actual audit status and each stated limit. Equality passes a `<=` limit. A budget carries no confidence level.
- A fixed independent Gaussian measurement contributes the square of (prediction minus value) divided by the square of its error. Sum every contribution requested by a joint test. A conflict core can omit observations. Its lower bound may be smaller than the full score.
- Separate limits must each hold at one shared point. Never compare a total score with an individual limit. Separate best fits may use different values. Check every score at the shared setting. For a Gaussian test with limit 1, the prediction must lie within one standard error of its observation.
- With a shared source and missing cross-covariance, identify both estimates and that source. Their actual correlation is unknown. For a missing premise, name the condition and seek an earlier observation. Never add an unsupported assumption.

Report only the requested decision, the decisive evidence, the reproduction command and the receipt path. A successful comparison establishes agreement within the study's limits. Stop there.
