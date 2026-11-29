# Vocabulary

| Term | Role in Plumb | Do not conflate with |
| --- | --- | --- |
| **Reference Catalogue** | Versioned collection of `ReferenceEntry` definitions under `catalogue/`. | Unconditional "truths" or "axioms". |
| **CorrespondenceCondition** | Theory-recovery obligation in a named limit or finite regime, with assumptions and an exact identity or error bound. | A measured number or a requirement on microscopic ontology. |
| **ObservationalConstraint** | Data-derived restriction (`observational` or `experimental`) tied to an observation operator, axis manifest, covariance/likelihood, and conditioning. | An assertion that nature equals a central estimate. |
| **StructuralProperty** | Exact invariance, scaling degeneracy, positivity, or identifiability property of a bridge or observable. | Statistical lack of power or a failed fit. |
| **ObservableRole** | Semantic identity of a quantity (e.g., `bao.d_m_over_r_d`, `gravity.static_support_accel`). | Physical units alone (`D_M` and `D_L` share units but have different roles). |
| **QuantityOrigin** | Mandatory epistemic origin tag: `Convention`, `Measurement`, `ModelConditionedInference`, `BenchmarkPrediction`, or `SyntheticFixture`. | Unqualified "reference value". |
| **Assumption** | Typed premise tagged as `PhysicalOntology`, `RegimeApproximation`, `CalibrationAndInstrument`, `StatisticalModel`, or `MathematicalPremise`. Propagated transitively into every `Finding` and inspected via `plumb trace`. | Hidden prose footnote. |
| **BiasSpec** | Composable observational effect (`Conditioning`, `AdditiveBounded`, `MultiplicativeCalibration`, `SharedNuisance`, `SelectionCut`) bound to observables and processing stage. | Arbitrary variance added to a covariance diagonal. |
| **Bridge** | Reviewed mapping from candidate parameters/outputs into a catalogue entry's observable space, carrying assumptions and domain rules. | Informal name matching. |
| **ScopeProfile** | Frozen set of `Obligation`s (`Single`, `Joint`, or `Uncatalogued`) fixed before evaluating a candidate. | Cherry-picked outputs a candidate volunteers. |
| **Receipt** | Immutable attempt record splitting `AttemptEnvelope` from deterministic `AuditBody`. | Derived `report.md` projection. |
