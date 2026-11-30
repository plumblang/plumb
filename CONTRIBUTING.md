# Contributing to Plumb

Contributions from humans and AI agents are welcome. AI assistance is fine; it is not evidence of scientific review or independent reproduction.

## Review checklist

- **`.plumb` all the way up:** Are all semantic declarations (constants, assumptions, shared systematics, measurements, theories, bridges, scopes) authored in `.plumb` rather than ad-hoc JSON or hardcoded Rust registries, with external files limited to pinned raw data artifacts?
- **Scope & provenance:** Does the change pin exact paper/release citations, equation numbers, units, frames, axis order, upstream ladder/library dependencies, and dataset redistribution/license terms?
- **Epistemic honesty & acyclicity:** Are `PhysicalOntology` and `inference ... conditioned on` assumptions explicitly declared, propagated into the finding's `AssumptionLedger`, and free of circular calibration/derivation loops?
- **Triad coverage:** Does every new check or graph rule include intended pass, conflict, and refusal cases (e.g., row shuffle, missing bridge, incompatible conditioning, domain violation, non-SPD covariance, cycle/double-counting)?
- **Golden integrity:** Any change to `std/`, `src/evaluate/`, `src/syntax/`, `schemas/`, or `tests/` requires domain-owner sign-off (`CODEOWNERS`).
- **Admission boundary:** A successful check run never promotes a candidate output into `std/` automatically; standard-library admission requires a separate reviewed commit.
