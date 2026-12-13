# 1. What Plumb Checks

Plumb checks whether a theory's predictions agree with measurements under stated
assumptions. It can also check mathematical claims and test whether one set of
parameters fits several observations at once.

A verdict applies to the observations, assumptions, parameter ranges and
acceptance budgets you declare. An unmet prerequisite can block a comparison
even when its arithmetic looks straightforward.

## What a comparison can establish

- **Model assumptions.** A summary derived under a model is an `inference`.
  Declare its requirements with `conditioned on ... requires ...`. A comparison
  can use it only if the theory or an evaluated prediction or rule grants them.
- **Random noise and worst-case bounds.** Use statistical covariance for random
  noise. Give a systematic with a known maximum shift its own `bounded` range.
- **Shared inputs.** Declare shared calibration once so its effects can add or
  cancel. Plumb refuses circular calibration and checks for overlapping data
  before treating observations as independent.
- **Joint agreement.** Two measurements can agree with different parameter
  values while ruling out every common value. A joint check tests for one
  parameter point that satisfies the declared budget.

For example, two magnitude readings may share a photometric zero point. Its
shift cancels in their difference if both respond equally. Declare the
calibration once and give each reading its response. Plumb then propagates
the resulting uncertainty on the difference.

## Where to put your inputs

Use `.plumb` for quantities, assumptions, error models, theories and checks.
Keep raw values and covariance matrices in data files when they are too large
to write inline. Import published measurements and definitions from `std`.

Use `plumb check` for your file's own checks and `plumb audit` to test a theory
against a library scope. For a supported claim with an existing Lean 4 proof,
use `by lean`. Use `plumb parity` to compare likelihoods at fixed points with an
external fitter, then `plumb audit --witness` to check a proposed point.
Ordinary checks read your current files. Use `plumb.lock` with `--locked`
to pin a study for archival or CI. A workspace scope used as an audit
referee must already be locked, including when the audit runs inside
`plumb check`. See the [quickstart](02-quickstart.md) for examples.

## Read the guide offline

```sh
plumb doc
plumb doc language
plumb doc --search "covariance"
plumb doc --all
plumb doc --llms
```

## Onboard your agent

Choose the instructions that match the work.

- **New analysis.** Run `plumb doc --skill` and give the agent your data,
  prediction, uncertainty model and acceptance criteria.
- **Existing locked study.** Run `plumb doc --skill study`. Supply the
  project, scope name and proposed predictions. Ask the agent to write
  only the candidate theory. Preserve the study's observations and limits.

Share the printed text or save it as `SKILL.md` in a new `plumb` or
`plumb-study` skill directory respectively. Ask for the source, exact
command, receipt or diagnostic, and the decisive evidence. Check that the
agent tested your prediction and interpreted the result correctly.
