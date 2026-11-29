# Contributing to Plumb

Pull requests from humans and AI agents are welcome. AI assistance is fine; it is not evidence of scientific review or independent reproduction.

## Review checklist

- **Scope & provenance:** Does the PR pin exact paper/release citations, equation numbers, units, frames, axis order, and dataset redistribution/license terms?
- **Epistemic honesty:** Are `PhysicalOntology` and `ModelConditionedInference` assumptions explicitly declared and propagated into the finding's `AssumptionLedger`?
- **Triad coverage:** Does every new check include intended pass, conflict, and refusal cases (e.g., row shuffle, missing bridge, incompatible conditioning, domain violation, non-SPD covariance)?
- **Golden integrity:** Any change to `schemas/`, `src/evaluate/`, `src/bridges/`, `catalogue/`, or `tests/benchmark/` requires domain-owner sign-off (`CODEOWNERS`).
- **Admission boundary:** A successful audit run never promotes a candidate output into a reference entry automatically; reference admission requires a separate review PR.
