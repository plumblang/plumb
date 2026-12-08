use plumb::domain::{AssumptionKind, RefusalReason};

fn serde_name(value: impl serde::Serialize) -> String {
    serde_json::to_value(value)
        .unwrap()
        .as_str()
        .unwrap()
        .to_owned()
}

#[test]
fn assumption_kind_and_refusal_names_match_their_wire_names() {
    use AssumptionKind::*;
    for kind in [
        PhysicalOntology,
        RegimeApproximation,
        NumericalApproximation,
        CalibrationAndInstrument,
        StatisticalModel,
        MathematicalPremise,
        ParameterDomain,
    ] {
        assert_eq!(kind.as_str(), serde_name(kind));
    }
    use RefusalReason::*;
    for reason in [
        MissingBridge,
        MissingAsset,
        MissingAssumption,
        BackendUnavailable,
        Unsupported,
        DomainViolation,
        IncompatibleConditioning,
        UnknownDatasetDependence,
        UnspecifiedUncertainty,
        AxisMismatch,
        NonPositiveDefiniteCovariance,
        UnconsumedBias,
        BlockedByUpstream,
        CircularCalibration,
        AmbiguousBridge,
    ] {
        assert_eq!(reason.as_str(), serde_name(reason));
    }
}
