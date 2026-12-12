import { Experiment, Explanation, Inspection, Requirements, Summary } from '../src/cli';

export const plan: Experiment = { name: 'limited', theory: 'proposal', scope: 'primary', fixed: { v: '10 km/s' }, free: [] };
export const file = '/lab/a study.plumb';
export const id = 'primary::first';
export const role = 'probe.speed';
const blocked = { disposition: 'blocked', reason: 'blocked_by_upstream', detail: 'Calibration did not complete.' };
const upstream = { disposition: 'evaluated', outcome: { outcome: 'conflict' } };
export const requirements: Requirements = {
  provenance: { ir_sha256: 'ir', std_lock_sha256: 'std', body_sha256: 'body', inputs_sha256: 'input' },
  experiment: { name: plan.name }, scope_id: plan.scope, theory: plan.theory, status: 'contradicted',
  coverage: { total_obligations: 2, counts: { blocked: 1, conflict: 1 }, joint_excluded: [id] },
  scopes: { primary: { policies: ['allow stat.instrument'], obligations: [id] } },
  obligations: {
    [id]: {
      disposition: blocked, prerequisites: ['calibration', 'external'], required_roles: [role], declared: ['speed'],
      observed: [], premises: ['stat.instrument'], accept: ['chi2 <= 9'],
    },
    calibration: {
      disposition: upstream, prerequisites: [], required_roles: [], declared: [], observed: [], premises: [], accept: [],
    },
  },
  observations: { speed: { roles: { [role]: { expected_unit: 'km/s', coordinate_axes: ['time'] } },
    symbol: 'referee::speed', upstream: ['calibration'] } },
  premises: { 'stat.instrument': { kind: 'statistical_model', statement: 'Declared model' } },
  open_goals: [{ kind: 'missing_prediction', block: id, summary: 'No prediction.', resolution_paths: [{ action: 'add_prediction' }] }],
};
export const summary: Summary = {
  experiment: requirements.experiment!, status: 'contradicted', empirical: 'conflict', coverage: 'incomplete',
  study_admission: { status: 'rejected' }, next_action: 'review_assumptions', secondary_statuses: ['incomplete'],
  tested_domain: { theory: plan.theory, kind: 'fixed_point' },
};
export const why: Explanation = {
  provenance: requirements.provenance, finding: { obligation_id: id, disposition: blocked },
  upstream: [{ obligation_id: 'calibration', disposition: upstream }], missing_upstream: 'external',
  open_goals: requirements.open_goals, meaning: 'Coverage gap.', next_check: 'Check prerequisite calibration first.',
  joint_excluded: true,
};
export const graph: Inspection = {
  entry: 'model.plumb',
  theories: [{
    id: 'B', name: 'B', extends: 'A', parameters: [], predictions: [], constraints: [], premises: [], unresolved: {},
    definitions: [{ node: 'B.shift', name: 'shift', status: 'overridden', declared_by: 'B', overrides: 'A.shift' }],
  }],
  graph: {
    nodes: [
      { id: 'B', name: 'B', kind: 'theory', aliases: [], location: null },
      { id: 'B.shift', name: 'shift', kind: 'definition', aliases: [], quantity: { ty: 'm', source: '5 m',
        coherent_value: { kind: 'exact', coefficient: '5', pi_power: 0 } },
        location: { file: 'model.plumb', line: 2, column: 7, end_line: 2, end_column: 12 } },
      { id: 'base', name: 'base', kind: 'definition', aliases: [], location: null },
      { id, name: id, kind: 'scope_block', case: 'limited', aliases: [], location: null, finding: why.finding },
    ],
    edges: [
      { from: 'B.shift', to: 'base', kind: 'reads', dependency: true },
      { from: 'B', to: 'B.shift', kind: 'contains', dependency: false },
      { from: id, to: 'B.shift', kind: 'reads', dependency: true },
    ],
  },
  missing_backend_evidence: [{ case: 'other', message: 'Backend evidence required.' }],
};
export const impact: Inspection = {
  ...graph, theories: [], impact: { symbol: 'B.shift', change_evaluated: false, obligations: [id], currently_evaluated: [],
    possible: [{ id, via: 'B.shift', distance: 1 }] },
};

export function holes(uri: string, version: number) {
  const diagnostic = {
    code: 'P0304', source: 'plumb', message: 'Expected km/s.\nMatching locals: v',
    range: { start: { line: 1, character: 36 }, end: { line: 1, character: 37 } },
    data: { hole: { candidates: ['v'], role, expected_unit: 'km/s', expected_type: 'km/s',
      signature: 'predict probe.speed', locals: [{ name: 'v', type: 'km/s' }] } },
  };
  return { method: 'textDocument/publishDiagnostics', params: { uri, version, diagnostics: [diagnostic] } };
}
