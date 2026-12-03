use super::*;
use crate::domain::{Factor, FactorAxis, FactorDomainBound, IntervalBound};
use crate::syntax::ast::{FitClause, FitDecl};

pub(super) fn bound(v: &Interval) -> IntervalBound {
    if v.is_point() {
        let q = q_canonical(&v.lo);
        return IntervalBound {
            lo: q.clone(),
            hi: q,
        };
    }
    IntervalBound {
        lo: report(&v.lo, false),
        hi: report(&v.hi, true),
    }
}
pub(super) fn interval(v: &IntervalBound) -> Run<Interval> {
    let parse =
        |s: &str| q_from_str(s).ok_or_else(|| Halt::Failed("invalid emitted interval".into()));
    let (lo, hi) = (parse(&v.lo)?, parse(&v.hi)?);
    if lo > hi {
        return failed("empty emitted interval");
    }
    Ok(Interval::new(lo, hi))
}

pub(super) fn gate_defect(name: &str, factor: &Factor) -> Run<Q> {
    if let Some(sym) = factor.residual_constrained_systematics.first() {
        return Err(systematics::constrained_error(sym));
    }
    if !factor.omitted_validity_coordinates.is_empty() {
        let axes = factor
            .omitted_validity_coordinates
            .iter()
            .map(|id| format!("`{id}`"))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(Halt::Blocked(
            RefusalReason::DomainViolation,
            Some(name.into()),
            format!(
                "factor `{name}` has no Gaussianity defect certificate because it drops restricted design coordinates {axes}. Use a view with an axis for each of these coordinates"
            ),
        ));
    }
    factor
        .gaussianity_defect_bound
        .as_ref()
        .and_then(|bound| interval(bound).ok())
        .filter(|bound| !bound.lo.is_negative())
        .map(|bound| bound.hi)
        .ok_or_else(|| {
            Halt::Blocked(
                RefusalReason::DomainViolation,
                Some(name.into()),
                format!("factor `{name}` has no valid certified Gaussianity defect bound"),
            )
        })
}

pub(super) fn with_defect(loss: Interval, defect: &Q) -> Interval {
    if defect.is_zero() {
        loss
    } else {
        Interval::new(loss.lo - defect, loss.hi + defect)
    }
}

pub(super) fn domain<'a>(
    name: &str,
    factor: &'a Factor,
) -> Run<BTreeMap<&'a str, (Interval, UnitScale)>> {
    factor
        .validity_domain
        .iter()
        .map(|(id, bound)| {
            let parsed = || {
                let axis = factor.axes.iter().find(|axis| &axis.id == id)?;
                let unit = super::forward::parse_unit_text(&bound.unit)?;
                // Emitted bounds use the native axis unit.
                if bound.unit != axis.unit {
                    return None;
                }
                let lo = q_from_str(&bound.lo)?;
                let hi = q_from_str(&bound.hi)?;
                (lo <= hi).then(|| (id.as_str(), (Interval::new(lo, hi), unit)))
            };
            parsed().ok_or_else(|| {
                Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(name.into()),
                    format!("factor `{name}` has an invalid validity bound for axis `{id}`"),
                )
            })
        })
        .collect()
}

pub(super) fn affine_range(range: &Interval, offset: &Q, slope: &Q) -> Interval {
    let lo = offset + slope * &range.lo;
    let hi = offset + slope * &range.hi;
    if lo <= hi {
        Interval::new(lo, hi)
    } else {
        Interval::new(hi, lo)
    }
}

pub(super) fn gate_domain(name: &str, axis: &str, value: &Interval, limit: &Interval) -> Run<()> {
    if value.hi < limit.lo || value.lo > limit.hi {
        return Err(Halt::Blocked(
            RefusalReason::DomainViolation,
            Some(name.into()),
            format!("evaluation is outside the validity domain of `{name}` on axis `{axis}`"),
        ));
    }
    if value.lo < limit.lo || value.hi > limit.hi {
        return Err(Halt::Unresolved(format!(
            "evaluation enclosure crosses the validity domain of `{name}` on axis `{axis}`"
        )));
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Sensitivities {
    pub gaussian: BTreeMap<String, Vec<Interval>>,
    pub bounded: BTreeMap<String, Vec<Interval>>,
    pub constrained: BTreeSet<String>,
}
pub(super) struct Solution<'a> {
    pub sensitivities: &'a Sensitivities,
    pub mean: &'a [Interval],
    pub cov: &'a [Vec<Interval>],
    pub loss: &'a Interval,
    pub dof: usize,
    pub validity: &'a BTreeMap<usize, Interval>,
    pub defect: &'a Q,
}

impl Kernel<'_> {
    pub(super) fn factor_defect<'a>(
        &self,
        run: &ObsRun,
        inputs: impl Iterator<Item = &'a ObsRun>,
    ) -> Run<Q> {
        let Some(factor) = self.factors.get(&run.name) else {
            return Ok(q_zero());
        };
        let defect = gate_defect(&run.name, factor)?;
        if let Some((other, covariance)) =
            inputs
                .filter(|other| other.name != run.name)
                .find_map(|other| {
                    crate::evaluate::graph::cross_covariance_source(
                        self.prog,
                        &run.name,
                        &other.name,
                    )
                    .map(|covariance| (other, covariance))
                })
        {
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                Some(run.name.clone()),
                format!(
                    "combining factor `{}` with `{}` requires propagating cross covariance `{covariance}`. Use the original joint observations",
                    run.name, other.name
                ),
            ));
        }
        Ok(defect)
    }

    pub(super) fn check_factor_predictions(&self, run: &ObsRun, predictions: &[Real]) -> Run<()> {
        let Some(factor) = self.factors.get(&run.name) else {
            return Ok(());
        };
        let bounds = domain(&run.name, factor)?;
        for (&i, prediction) in run.selected.iter().zip(predictions) {
            let axis = &factor.axes[i];
            if let Some((limit, unit)) = bounds.get(axis.id.as_str()) {
                let scale = unit_ratio(run.row_unit(i), unit)?;
                let value = prediction.scale(&scale).iv();
                gate_domain(&run.name, &axis.id, &value, limit)?;
            }
        }
        Ok(())
    }

    pub(super) fn emit_views(
        &self,
        f: &FitDecl,
        params: &[AxesItem],
        runs: &[ObsRun],
        solution: Solution<'_>,
    ) -> Run<Factors> {
        let labels: Vec<_> = f.emissions().collect();
        if labels.is_empty() {
            return Ok(Factors::new());
        }
        let mut axes = Vec::new();
        let mut means = Vec::new();
        let mut t = Vec::new();
        let mut offsets = Vec::new();
        for e in &labels {
            let (offset, weights) = super::fit::emission(self.prog, f, e, params)
                .ok_or_else(|| Halt::Failed("invalid affine emission".into()))?;
            let role = &self.p.roles[&e.role.dotted()];
            let unit = crate::syntax::parser::type_text(&role.ty);
            axes.push(FactorAxis {
                id: e.label.text.clone(),
                role: role.name.clone(),
                unit: if unit == "Dimensionless" {
                    "1".into()
                } else {
                    unit
                },
            });
            let mean = weights
                .iter()
                .zip(solution.mean)
                .filter(|(w, _)| !w.is_zero())
                .fold(Interval::point(offset.clone()), |s, (a, b)| {
                    s.add(&b.mul(&Interval::point(a.clone())))
                });
            means.push(bound(&mean));
            t.push(weights);
            offsets.push(offset);
        }
        let cross: Vec<_> = t
            .iter()
            .map(|r| {
                super::fit::mat_vec(
                    solution.cov,
                    &r.iter().cloned().map(Interval::point).collect::<Vec<_>>(),
                )
            })
            .collect();
        let cov: Vec<Vec<_>> = t
            .iter()
            .map(|row| {
                cross
                    .iter()
                    .map(|col| {
                        row.iter()
                            .zip(col)
                            .filter(|(a, _)| !a.is_zero())
                            .fold(Interval::from_int(0), |s, (a, b)| {
                                s.add(&Interval::point(a.clone()).mul(b))
                            })
                    })
                    .collect()
            })
            .collect();
        let mut views = vec![(String::new(), (0..axes.len()).collect::<Vec<_>>())];
        views.extend(
            axes.iter()
                .enumerate()
                .map(|(i, a)| (a.id.clone(), vec![i])),
        );
        for c in &f.clauses {
            if let FitClause::View(label, items) = &c.node {
                let ids = items
                    .iter()
                    .map(|id| {
                        axes.iter()
                            .position(|a| a.id == id.text)
                            .ok_or_else(|| Halt::Failed("unknown fit view axis".into()))
                    })
                    .collect::<Run<_>>()?;
                views.push((label.text.clone(), ids));
            }
        }
        let identity = crate::evaluate::graph::fit_identity(self.prog, &f.name.text);
        let inputs: BTreeMap<_, _> = self
            .measures
            .iter()
            .filter(|(k, _)| k.ends_with("sha256"))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let mut output = Factors::new();
        for (view, ids) in views {
            let key = if view.is_empty() {
                f.name.text.clone()
            } else {
                format!("{}.{view}", f.name.text)
            };
            let cov_stat: Vec<Vec<IntervalBound>> = ids
                .iter()
                .map(|&i| {
                    ids.iter()
                        .map(|&j| {
                            let lo = cov[i][j].lo.clone().max(cov[j][i].lo.clone());
                            let hi = cov[i][j].hi.clone().min(cov[j][i].hi.clone());
                            if lo > hi {
                                return Err(Halt::Unresolved(
                                    "inconsistent emitted covariance".into(),
                                ));
                            }
                            Ok(bound(&Interval::new(lo, hi)))
                        })
                        .collect::<Run<_>>()
                })
                .collect::<Run<_>>()?;
            let projected = |columns: &BTreeMap<String, Vec<Interval>>| {
                columns
                    .iter()
                    .map(|(k, col)| {
                        let rows = ids
                            .iter()
                            .map(|&i| {
                                t[i].iter()
                                    .zip(col)
                                    .filter(|(v, _)| !v.is_zero())
                                    .fold(Interval::from_int(0), |s, (v, w)| {
                                        s.add(&Interval::point(v.clone()).mul(w))
                                    })
                            })
                            .map(|v| bound(&v))
                            .collect();
                        (k.clone(), rows)
                    })
                    .collect()
            };
            let covariance = cov_stat
                .iter()
                .map(|r| r.iter().map(interval).collect::<Run<Vec<_>>>())
                .collect::<Run<Vec<_>>>()?;
            let fisher = crate::evaluate::linalg::small::inverse(&covariance)
                .map(|m| m.iter().map(|r| r.iter().map(bound).collect()).collect());
            let mut validity_domain = BTreeMap::new();
            let mut retained = BTreeSet::new();
            for &i in &ids {
                let mut active = t[i].iter().enumerate().filter(|(_, w)| !w.is_zero());
                if let Some((j, w)) = active.next()
                    && active.next().is_none()
                    && let Some(range) = solution.validity.get(&j)
                {
                    let iv = affine_range(range, &offsets[i], w);
                    validity_domain.insert(
                        axes[i].id.clone(),
                        FactorDomainBound {
                            lo: q_canonical(&iv.lo),
                            hi: q_canonical(&iv.hi),
                            unit: axes[i].unit.clone(),
                        },
                    );
                    retained.insert(j);
                }
            }
            // A projected likelihood can profile a bounded coordinate only if
            // the view determines it. A bounding box of the image is insufficient.
            let omitted_validity_coordinates: BTreeSet<_> = solution
                .validity
                .keys()
                .filter(|j| !retained.contains(j))
                .map(|&j| params[j].id.clone())
                .collect();
            let gaussianity_defect_bound = (omitted_validity_coordinates.is_empty()
                && solution.sensitivities.constrained.is_empty())
            .then(|| IntervalBound {
                lo: "0".into(),
                hi: q_canonical(solution.defect),
            });
            let value = Factor {
                fit: f.name.text.clone(),
                view,
                axes: ids.iter().map(|&i| axes[i].clone()).collect(),
                mean: ids.iter().map(|&i| means[i].clone()).collect(),
                cov_stat,
                fisher,
                nuisance_loadings: projected(&solution.sensitivities.gaussian),
                bounded_responses: projected(&solution.sensitivities.bounded),
                residual_constrained_systematics: solution.sensitivities.constrained.clone(),
                included_nuisances: crate::evaluate::graph::observable_nuisance_sets(
                    self.prog,
                    &f.name.text,
                )
                .0
                .into_keys()
                .map(|(m, n)| format!("{m}::{n}"))
                .collect(),
                chi2_min: bound(solution.loss),
                dof: solution.dof,
                affine: true,
                validity_domain,
                omitted_validity_coordinates,
                gaussianity_defect_bound,
                inputs: inputs.clone(),
                identity: identity.clone(),
                conditioning: runs
                    .iter()
                    .flat_map(|r| r.conditioning.iter().cloned())
                    .chain(
                        f.clauses
                            .iter()
                            .filter_map(|c| {
                                if let FitClause::Pin(_, path) = &c.node {
                                    self.factors.get(&path.dotted())
                                } else {
                                    None
                                }
                            })
                            .flat_map(|v| v.conditioning.iter().cloned()),
                    )
                    .collect(),
                assumptions: crate::evaluate::ledger::own_obligation_ledger(
                    self.prog,
                    &f.name.text,
                ),
            };
            output.insert(key, std::sync::Arc::new(value));
        }
        Ok(output)
    }

    pub(super) fn load_factor(&mut self, f: &Factor, run: &mut ObsRun) -> Run<()> {
        let defect = gate_defect(&run.name, f)?;
        if (!defect.is_zero() || !f.validity_domain.is_empty())
            && !matches!(
                self.method(),
                "gaussian_ldlt" | "bounded_gaussian" | "consistency_graph" | "validated_gls"
            )
        {
            return Err(Halt::Blocked(
                RefusalReason::DomainViolation,
                Some(run.name.clone()),
                format!(
                    "the comparison method cannot consume the certificate for `{}`",
                    run.name
                ),
            ));
        }
        // Joint views carry one physical unit per role. Scalar stages keep their
        // declared unit, while the coordinates of a joint view retain native units.
        run.row_units = f
            .axes
            .iter()
            .map(|a| {
                super::forward::parse_unit_text(&a.unit)
                    .ok_or_else(|| Halt::Failed("invalid factor unit".into()))
            })
            .collect::<Run<_>>()?;
        let scales = if f.axes.len() == 1 {
            let ratio = unit_ratio(&run.row_units[0], &run.scale)?;
            run.row_units.clear();
            vec![ratio]
        } else {
            vec![q_one(); f.axes.len()]
        };
        run.vals = f
            .mean
            .iter()
            .zip(&scales)
            .map(|(v, s)| Ok(Real::from_interval(interval(v)?).scale(s)))
            .collect::<Run<_>>()?;
        let c = f
            .cov_stat
            .iter()
            .enumerate()
            .map(|(i, row)| {
                row.iter()
                    .enumerate()
                    .map(|(j, v)| Ok(interval(v)?.mul(&Interval::point(&scales[i] * &scales[j]))))
                    .collect::<Run<Vec<_>>>()
            })
            .collect::<Run<Vec<_>>>()?;
        run.residual_constrained = f.residual_constrained_systematics.clone();
        for (is_box, map) in [(false, &f.nuisance_loadings), (true, &f.bounded_responses)] {
            for (key, values) in map {
                let mut mid = Vec::new();
                let mut rad = Vec::new();
                for (v, scale) in values.iter().zip(&scales) {
                    let iv = interval(v)?.mul(&Interval::point(scale.clone()));
                    mid.push((&iv.lo + &iv.hi) / q_int(2));
                    rad.push((iv.hi - iv.lo) / q_int(2));
                }
                if rad.iter().any(|x| !x.is_zero()) {
                    run.response_radii.insert(key.clone(), rad);
                }
                if is_box {
                    run.boxes.push(BoxTerm {
                        key: key.clone(),
                        label: key.clone(),
                        weights: mid,
                        bound: Some(q_one()),
                        // The normalized response encloses the source width. Only its center
                        // is a certified attainable point without a separate inner-width record.
                        inner_fraction: q_zero(),
                        strict: false,
                    });
                } else {
                    run.shared.push((key.clone(), mid));
                }
            }
        }
        let covariance = covariance_box(&c)?;
        run.noise = Noise::Cov(covariance, format!("fit:{}", f.fit));
        run.validated_noise = true;
        run.conditioning.extend(f.conditioning.iter().cloned());
        self.measures.insert(
            format!("upstream.{}.chi2_min", f.fit),
            real_text(&Real::from_interval(interval(&f.chi2_min)?)),
        );
        Ok(())
    }
}

pub(super) fn covariance_box(c: &[Vec<Interval>]) -> Run<CovSandwich> {
    let mid: Matrix = c
        .iter()
        .map(|r| r.iter().map(|v| (&v.lo + &v.hi) / q_int(2)).collect())
        .collect();
    let rad = c
        .iter()
        .map(|r| r.iter().map(|v| (&v.hi - &v.lo) / q_int(2)).sum::<Q>())
        .max()
        .unwrap_or_else(q_zero);
    if rad.is_zero() {
        return Ok(CovSandwich::exact(mid));
    }
    if ldlt_factor(&mid).is_none() {
        return Err(Halt::Unresolved(
            "emitted covariance midpoint has no positive floor".into(),
        ));
    }
    let inv = crate::evaluate::linalg::small::inverse(
        &mid.iter()
            .map(|r| r.iter().cloned().map(Interval::point).collect())
            .collect::<Vec<_>>(),
    )
    .ok_or_else(|| Halt::Unresolved("cannot enclose factor covariance inverse".into()))?;
    let norm = inv
        .iter()
        .map(|r| r.iter().map(|v| v.lo.abs().max(v.hi.abs())).sum::<Q>())
        .max()
        .unwrap_or_else(q_zero);
    let (lower, upper) = crate::evaluate::linalg::small::inverse_inflation(&norm, &rad)
        .ok_or_else(|| {
            Halt::Unresolved("factor covariance radius exceeds midpoint floor".into())
        })?;
    let endpoint = |v: &Q| {
        mid.iter()
            .map(|r| r.iter().map(|q| q / v).collect())
            .collect()
    };
    Ok(CovSandwich {
        lo: endpoint(&upper),
        hi: Some(endpoint(&lower)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factor_gate_rejects_absent_or_invalid_defect_certificates() {
        let json = serde_json::json!({
            "fit":"source", "view":"p", "axes":[], "mean":[], "cov_stat":[],
            "nuisance_loadings":{}, "bounded_responses":{},
            "residual_constrained_systematics":[], "included_nuisances":[],
            "chi2_min":{"lo":"0","hi":"0"}, "dof":0, "affine":true,
            "validity_domain":{}, "gaussianity_defect_bound":null,
            "inputs":{}, "identity":{}, "conditioning":[], "assumptions":{"assumptions":{}}
        });
        let mut factor: Factor = serde_json::from_value(json).unwrap();
        assert!(matches!(
            gate_defect("source.p", &factor),
            Err(Halt::Blocked(RefusalReason::DomainViolation, Some(name), _)) if name == "source.p"
        ));
        for (lo, hi) in [("-1", "2"), ("0", "-1"), ("0", "inf"), ("2", "1")] {
            factor.gaussianity_defect_bound = Some(IntervalBound {
                lo: lo.into(),
                hi: hi.into(),
            });
            assert!(matches!(
                gate_defect("source.p", &factor),
                Err(Halt::Blocked(RefusalReason::DomainViolation, ..))
            ));
        }
    }
}
