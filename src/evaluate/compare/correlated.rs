use super::*;
use crate::syntax::ir::{ObservableShape, SymbolId};

fn axis_error() -> Halt {
    Halt::Blocked(
        RefusalReason::AxisMismatch,
        None,
        "cross covariance does not cover the selected axis identities".into(),
    )
}
fn inconsistent() -> Halt {
    Halt::Blocked(
        RefusalReason::UnknownDatasetDependence,
        None,
        "inconsistent covariance sources".into(),
    )
}
type RowKey<'a> = (Option<&'a SymbolId>, &'a str);

fn axis<'a>(prog: &'a ElaboratedProgram, name: &str) -> Run<Vec<RowKey<'a>>> {
    let Some(LoadedArtifact::Axes(a, _)) = prog.artifacts.get(name) else {
        return Err(axis_error());
    };
    let release = prog.axes_identity.get(name).map(|id| &id.release);
    Ok(a.items
        .iter()
        .map(|row| (release, row.id.as_str()))
        .collect())
}

fn keys<'a>(prog: &'a ElaboratedProgram, run: &ObsRun) -> Run<Vec<RowKey<'a>>> {
    let Some(ObservableShape::Vector { axes, .. }) = prog.observable_shapes.get(&run.name) else {
        return Err(axis_error());
    };
    let rows = axis(prog, axes)?;
    run.selected
        .iter()
        .map(|&i| rows.get(i).copied().ok_or_else(axis_error))
        .collect()
}

pub(super) fn licensed(p: &ResolvedProgram, runs: &[ObsRun]) -> bool {
    runs.iter().enumerate().any(|(i, a)| {
        runs[..i]
            .iter()
            .any(|b| p.correlation(&a.name, &b.name).is_some())
    })
}

pub(super) fn assemble(
    prog: &ElaboratedProgram,
    ctx: &Ctx<'_>,
    runs: &[ObsRun],
) -> Run<Option<CovSandwich>> {
    if !licensed(&prog.resolved, runs) {
        return Ok(None);
    }
    let total = runs.iter().map(|r| r.selected.len()).sum();
    let mut matrix = CovSandwich::zeros(total);
    let mut offsets = Vec::new();
    let mut start = 0;
    for r in runs {
        offsets.push(start);
        require_uncertainty(&r.unspecified_uncertainty)?;
        let block = selected_noise(prog, &r.noise, &r.selected)?
            .ok_or_else(|| Halt::Failed("cross covariance requires Gaussian noise".into()))?;
        matrix.add_block(&block, start);
        start += r.selected.len();
    }
    for (i, a) in runs.iter().enumerate() {
        for (j, b) in runs.iter().enumerate().skip(i + 1) {
            let Some((_, c)) = prog.resolved.correlation(&a.name, &b.name) else {
                continue;
            };
            if let ExprKind::Name(path) = &c.cov.kind
                && prog.resolved.artifacts.contains_key(&path.dotted())
            {
                let name = path.dotted();
                let art = &prog.resolved.artifacts[&name];
                let (ax, bx) = match art.axes.as_slice() {
                    [ax] => (ax, ax),
                    [ax, bx] => (ax, bx),
                    _ => return Err(axis_error()),
                };
                let row_keys = axis(prog, &ax.dotted())?;
                let col_keys = axis(prog, &bx.dotted())?;
                let index = |keys: Vec<RowKey<'_>>| -> Run<BTreeMap<_, _>> {
                    let len = keys.len();
                    let map: BTreeMap<_, _> = keys
                        .into_iter()
                        .enumerate()
                        .map(|(i, (release, id))| ((release.cloned(), id.to_owned()), i))
                        .collect();
                    if len != map.len() {
                        return Err(axis_error());
                    }
                    Ok(map)
                };
                let (nr, nc) = (row_keys.len(), col_keys.len());
                let cell = |r: usize, s: usize| -> Run<Q> {
                    match prog.artifacts.get(&name) {
                        Some(LoadedArtifact::Matrix(m, _))
                            if m.entries.len() == nr && m.entries[r].len() == nc =>
                        {
                            q_from_str(&m.entries[r][s]).ok_or_else(axis_error)
                        }
                        Some(LoadedArtifact::Dense(d, sha, _)) if d.shape == [nr, nc] => {
                            dense_cell(prog, d, sha, r, s)
                        }
                        _ => Err(axis_error()),
                    }
                };
                if let Some(LoadedArtifact::Matrix(m, _)) = prog.artifacts.get(&name)
                    && (!matches!(prog.artifacts.get(&ax.dotted()), Some(LoadedArtifact::Axes(_,sha)) if sha==&m.axis_manifest_sha256)
                        || row_keys != col_keys
                        || !m
                            .labels
                            .iter()
                            .map(String::as_str)
                            .eq(row_keys.iter().map(|(_, s)| *s)))
                {
                    return Err(axis_error());
                }
                if prog.asymmetric_decimals.contains_key(&name) && row_keys == col_keys {
                    return Err(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "asymmetric covariance".into(),
                    ));
                }
                let maps = [index(row_keys)?, index(col_keys)?];
                let mut positions = Vec::new();
                for (r, off) in [(a, offsets[i]), (b, offsets[j])] {
                    for (local, (release, id)) in keys(prog, r)?.into_iter().enumerate() {
                        let k = (release.cloned(), id.to_owned());
                        positions.push((
                            off + local,
                            maps[0].get(&k).copied(),
                            maps[1].get(&k).copied(),
                        ));
                    }
                }
                let split = a.selected.len();
                for (u, &(r, ri, rj)) in positions.iter().enumerate() {
                    for (v, &(s, si, sj)) in positions.iter().enumerate().skip(u) {
                        let fwd = ri.zip(sj).map(|(x, y)| cell(x, y)).transpose()?;
                        let rev = si.zip(rj).map(|(x, y)| cell(x, y)).transpose()?;
                        if fwd.is_some() && rev.is_some() && fwd != rev {
                            return Err(Halt::Blocked(
                                RefusalReason::NonPositiveDefiniteCovariance,
                                None,
                                "asymmetric cross covariance".into(),
                            ));
                        }
                        let value = fwd.or(rev);
                        if u < split && v >= split {
                            let q = value.ok_or_else(axis_error)?;
                            for m in matrix.endpoints_mut() {
                                m[r][s] = q.clone();
                                m[s][r] = q.clone();
                            }
                        } else if let Some(q) = value {
                            // Compare against the primitive, before any cross-entry rounding envelope.
                            let (run, off) = if u < split {
                                (a, offsets[i])
                            } else {
                                (b, offsets[j])
                            };
                            let row = run.selected[r - off];
                            let col = run.selected[s - off];
                            let matches = match &run.noise {
                                Noise::Dense(d, sha) => dense_cell(prog, d, sha, row, col)? == q,
                                Noise::Cov(c, _) => c.lo[row][col] == q && c.upper()[row][col] == q,
                                Noise::Sigma(sig) if row == col => {
                                    sig[row].sq().exact() == Some(&q)
                                }
                                Noise::Sigma(_) => q.is_zero(),
                                _ => false,
                            };
                            if !matches {
                                return Err(inconsistent());
                            }
                        }
                    }
                }
            } else {
                if a.selected.len() != 1 || b.selected.len() != 1 {
                    return Err(axis_error());
                }
                let one = UnitScale::one();
                let scale = a.scale.mul(&b.scale).ok_or_else(axis_error)?;
                let q = Ev::root(ctx, None, &one)
                    .real(&c.cov, &Env::new())?
                    .unscale_unit(&scale)
                    .and_then(|r| r.exact().cloned())
                    .ok_or_else(|| {
                        Halt::Unresolved(
                            "cross covariance requires an exact scalar in row units".into(),
                        )
                    })?;
                for m in matrix.endpoints_mut() {
                    m[offsets[i]][offsets[j]] = q.clone();
                    m[offsets[j]][offsets[i]] = q.clone();
                }
            }
        }
    }
    Ok(Some(matrix))
}

fn dense_cell(
    prog: &ElaboratedProgram,
    d: &crate::domain::data::DenseArtifact,
    sha: &str,
    r: usize,
    s: usize,
) -> Run<Q> {
    let index = r * d.shape[1] + s;
    if d.exact {
        Q::from_float(d.data[index])
    } else {
        prog.decimal_covariances
            .get(sha)
            .and_then(|cells| cells.get(index))
            .and_then(|s| q_from_str(s))
    }
    .ok_or_else(axis_error)
}

pub(super) fn selected_noise(
    prog: &ElaboratedProgram,
    noise: &Noise,
    sel: &[usize],
) -> Run<Option<CovSandwich>> {
    if let Noise::Dense(d, sha) = noise {
        // A projected or joint covariance may have exact null directions.
        // Preserve the pinned decimal cells before forming any congruence.
        let rows = sel
            .iter()
            .map(|&i| {
                sel.iter()
                    .map(|&j| dense_cell(prog, d, sha, i, j))
                    .collect::<Run<_>>()
            })
            .collect::<Run<_>>()?;
        return Ok(Some(CovSandwich::exact(rows)));
    }
    covariance_block(noise, sel, &q_one())
}
