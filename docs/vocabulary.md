# Vocabulary

| Term | Role in Plumb | Do not conflate with |
| --- | --- | --- |
| **Standard Library (`std`)** | Versioned, lockfile-pinned collection of independently verified `.plumb` modules (units, constants, canonical assumptions, shared systematics, established measurements & ladders, standard theories, reviewed bridges, scopes). | Unconditional "truths", hardcoded Rust registries, or opaque JSON cards. |
| **Artifact** | External raw bulk numeric data file (table, covariance matrix, axis manifest, Lean `.olean` certificate) referenced from `.plumb` by exact-byte SHA-256 pin. | Semantic physics declarations (which always live in `.plumb`). |
| **CorrespondenceCondition** | Theory-recovery obligation in a named limit or finite regime, with assumptions and an exact identity or error bound. | A measured number or a requirement on microscopic ontology. |
| **ObservationalConstraint** | Data-derived restriction (`measurement` or `inference`) tied to an observation operator, axis manifest, noise/covariance, forward-model bias stack, and conditioning. | An assertion that nature equals a central estimate. |
| **StructuralProperty** | Exact invariance, scaling degeneracy, positivity, or identifiability property of a bridge or observable. | Statistical lack of power or a failed fit. |
| **ObservableRole** | Semantic identity of a quantity (e.g., `bao.d_m_over_r_d`, `gravity.static_support_accel`). | Physical units alone (`D_M` and `D_L` share units but have different roles). |
| **QuantityOrigin** | Mandatory epistemic origin tag fixed by keyword: `convention`, `measurement`, `inference` (`ModelConditionedInference`), or `prediction` (`BenchmarkPrediction`, with mandatory `derived from`). | Unqualified "reference value". |
| **Assumption** | Typed premise tagged as `PhysicalOntology`, `RegimeApproximation`, `CalibrationAndInstrument`, `StatisticalModel`, or `MathematicalPremise`. Propagated transitively into every `Finding` and inspected via `plumb trace`. | Hidden prose footnote. |
| **BiasSpec / Bias Stage** | Composable ordered forward-model effect (`transform`, `shared` Gaussian nuisance, `bounded` deterministic systematic, `noise`, `select`, `conditioned on`). Shared symbols add coherently in combinations and cancel in differences. | Arbitrary variance added to a covariance diagonal. |
| **Bridge** | Reviewed `.plumb` mapping from a theory's parameters/definitions into an observable's space, carrying assumptions and domain rules. | Informal name matching or hardcoded Rust glue. |
| **Stacked Result** | A verified `claim`, `compare`, or derived `inference` exported by a `.plumb` module and consumed as a typed input or constraint by higher-level modules (e.g., rungs of the cosmic distance ladder). | Untracked copy-pasted numbers stripped of provenance. |
| **Epistemic / Derivation Cycle** | A loop in module imports, definitions, `derived from` lineage, or `conditioned on` calibration (e.g., testing or calibrating model $M$ with a measurement that already assumed $M$). Detected and rejected by the graph pass. | Legitimate mutual consistency checks between independent datasets. |
| **Indirect Contradiction / Conflict Core** | Incompatibility between two or more measurements or constraints connected only through a multi-step chain of bridges and shared parameters, isolated to a minimal conflicting subset and its assumptions. | A single pairwise residual mismatch. |
| **Scope** | Frozen set of obligations (including explicit `open` uncatalogued phenomena) written in `.plumb` and fixed before evaluating a candidate. | Cherry-picked outputs a candidate volunteers. |
| **Receipt** | Immutable attempt record splitting `AttemptEnvelope` from deterministic `AuditBody`. | Derived `report.md` projection. |
