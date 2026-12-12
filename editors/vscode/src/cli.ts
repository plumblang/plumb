import { execFile } from 'node:child_process';
import { promisify } from 'node:util';

export interface Experiment {
  name: string;
  theory: string;
  scope: string;
  free: string[];
  fixed: Record<string, string>;
  witness?: string | null;
  published_fit?: string | null;
}

export interface Disposition {
  disposition: string;
  reason?: string;
  detail?: string;
  outcome?: { outcome: string; detail?: string };
}

export interface Finding {
  obligation_id: string;
  disposition: Disposition;
  measures?: Record<string, unknown>;
}

export interface Goal {
  kind: string;
  summary: string;
  block?: string;
  resolution_paths?: { action: string }[];
}

export interface Obligation {
  disposition: Disposition | null;
  prerequisites: string[];
  required_roles: string[];
  declared: string[];
  observed: string[];
  premises: string[];
  accept: string[];
  phenomenon?: string;
}

export interface Observation {
  symbol: string;
  roles: Record<string, { expected_unit: string; coordinate_axes: string[] }>;
  upstream: string[];
}

interface Provenance {
  inputs_sha256: string;
  ir_sha256: string;
  std_lock_sha256: string;
  body_sha256: string | null;
}

export interface Requirements {
  provenance: Provenance;
  experiment: { name: string } | null;
  theory: string | null;
  scope_id: string | null;
  status: string | null;
  coverage: { total_obligations: number; counts: Record<string, number>; joint_excluded?: string[] } | null;
  obligations: Record<string, Obligation>;
  observations: Record<string, Observation>;
  open_goals: Goal[];
  premises: Record<string, { kind: string; statement: string }>;
  scopes: Record<string, { policies: string[]; obligations: string[] }>;
}

export interface Summary {
  experiment?: { name: string };
  status: string;
  study_admission: { status: string };
  empirical: string;
  coverage: string;
  next_action: string;
  tested_domain: { kind: string; theory: string };
  secondary_statuses?: string[];
}

export interface Explanation {
  provenance: Provenance;
  finding: Finding;
  meaning: string;
  next_check: string;
  upstream: Finding[];
  missing_upstream: string | null;
  open_goals: Goal[];
  joint_excluded: boolean;
}

export interface SourceLocation {
  file: string;
  line: number;
  column: number;
  end_line: number;
  end_column: number;
}

export interface GraphNode {
  id: string;
  name: string;
  kind: string;
  case?: string;
  aliases: string[];
  location: SourceLocation | null;
  finding?: Finding;
  domain?: { lo: string; hi: string };
  statement?: string;
  predicate?: string;
  stages?: { kind: string }[];
  quantity?: {
    ty?: string;
    unit?: string;
    source?: string;
    expression?: string;
    coherent_value?: { kind: 'exact'; coefficient: string; pi_power: number } |
                     { kind: 'enclosure'; lo: string; hi: string };
  };
}

export interface Member {
  node: string;
  name: string;
  status: string;
  declared_by: string;
  overrides?: string;
  mixin?: string;
}

export interface Theory {
  id: string;
  name: string;
  extends: string | null;
  parameters: Member[];
  definitions: Member[];
  predictions: Member[];
  constraints: string[];
  premises: string[];
  unresolved: Record<string, string>;
}

export interface Edge { from: string; to: string; kind: string; dependency: boolean }

export interface Inspection {
  entry: string;
  theories: Theory[];
  graph: { nodes: GraphNode[]; edges: Edge[] };
  missing_backend_evidence?: { case?: string; message: string }[];
  impact?: {
    symbol: string;
    possible: { id: string; distance: number; via: string }[];
    obligations: string[];
    currently_evaluated: string[];
    change_evaluated: false;
  };
}

export interface Change { area: string; path: string; old?: unknown; new?: unknown }
export interface Diff {
  old_attempt_id: string;
  new_attempt_id: string;
  same_body: boolean;
  scientific: Change[];
  provenance: Change[];
  packaging: Change[];
  comparison_refusals: { obligation_id: string; reason: string; detail: string }[];
}
export interface Replay {
  status: 'reproduced' | 'mismatch';
  target: string;
  case?: string;
  expected_body_sha256: string;
  actual_body_sha256: string;
  scientific: Change[];
}

interface Responses {
  experiments: Experiment[];
  requirements: Requirements;
  check: {
    audit_summary?: Summary;
    scope_id?: string;
    ir_sha256: string;
    coverage: Requirements['coverage'];
    findings: Record<string, Finding>;
    open_goals?: Goal[];
  };
  why: Explanation;
  expand: Inspection;
  impact: Inspection;
  diff: Diff;
  replay: Replay;
}

interface Selection { file: string; experiment?: string }
interface Params {
  experiments: { file: string };
  requirements: Selection | { scope: string };
  check: Selection;
  why: Selection & { id: string };
  expand: { file: string };
  impact: { file: string; symbol: string };
  diff: { old: string; next: string };
  replay: { file: string; receipt: string; witness?: string; fix?: string };
}
export type Request = { [K in keyof Params]: { op: K } & Params[K] }[keyof Params];
export type Run = <Q extends Request>(request: Q) => Promise<Responses[Q['op']]>;

function args(q: Request): string[] {
  if ('scope' in q) return ['requirements', '--scope=' + q.scope];
  switch (q.op) {
    case 'experiments':
    case 'expand': return [q.op, q.file];
    case 'impact': return ['impact', q.file, '--symbol=' + q.symbol];
    case 'diff': return ['diff', q.old, q.next];
    case 'replay': return ['replay', q.receipt, '--target', q.file,
      ...(q.witness ? ['--witness', q.witness] : []), ...(q.fix ? ['--fix', q.fix] : [])];
    case 'requirements':
    case 'check':
    case 'why':
      return [q.op === 'check' && q.experiment ? 'audit' : q.op, q.file,
        ...(q.experiment ? ['--case=' + q.experiment] : []),
        ...(q.op === 'why' ? ['--obligation=' + q.id] : [])];
  }
}

export function commandLine(q: Request): string[] {
  return ['--offline', '--json', ...args(q)];
}

export function offlineEnvironment(): NodeJS.ProcessEnv {
  const env = { ...process.env };
  for (const key of Object.keys(env)) {
    if (/^PLUMB_(OFFLINE|LEAN_DISABLE)$/i.test(key)) delete env[key];
  }
  return { ...env, PLUMB_OFFLINE: '1', PLUMB_LEAN_DISABLE: '1' };
}

export function record(x: unknown): x is Record<string, unknown> {
  return x !== null && typeof x === 'object' && !Array.isArray(x);
}

function matches(op: Request['op'], value: unknown): boolean {
  if (op === 'experiments') {
    return Array.isArray(value) && value.every(p => record(p) && typeof p.name === 'string' &&
      typeof p.scope === 'string' && typeof p.theory === 'string' && Array.isArray(p.free) && record(p.fixed));
  }
  if (!record(value)) return false;
  switch (op) {
    case 'requirements':
      return record(value.provenance) && record(value.obligations) && record(value.observations) &&
        record(value.premises) && record(value.scopes) && Array.isArray(value.open_goals);
    case 'check': return typeof value.ir_sha256 === 'string' && record(value.coverage) && record(value.findings);
    case 'why':
      return record(value.finding) && record(value.provenance) && typeof value.meaning === 'string' &&
        typeof value.next_check === 'string' && Array.isArray(value.upstream) && Array.isArray(value.open_goals);
    case 'impact':
    case 'expand':
      return record(value.graph) && Array.isArray(value.graph.nodes) && Array.isArray(value.graph.edges) &&
        Array.isArray(value.theories) && typeof value.entry === 'string' &&
        (op === 'expand' ? !value.impact : record(value.impact) && value.impact.change_evaluated === false);
    case 'diff':
      return typeof value.same_body === 'boolean' && Array.isArray(value.scientific) &&
        Array.isArray(value.provenance) && Array.isArray(value.packaging) && Array.isArray(value.comparison_refusals);
    case 'replay':
      return (value.status === 'reproduced' || value.status === 'mismatch') &&
        typeof value.expected_body_sha256 === 'string' && typeof value.actual_body_sha256 === 'string' &&
        Array.isArray(value.scientific);
  }
}

export function decode<Q extends Request>(q: Q, code: number, stdout: string, stderr: string): Responses[Q['op']] {
  let value: unknown;
  try {
    value = JSON.parse(stdout);
  } catch {
    throw new Error(stderr.trim() || `Invalid JSON from plumb ${q.op}. Check plumb.path and your installed Plumb build.`);
  }
  if (code !== 0 && !(q.op === 'replay' && code === 1 && record(value) && value.status === 'mismatch')) {
    throw new Error(record(value) && typeof value.message === 'string'
      ? value.message : stderr.trim() || `plumb ${q.op} exited with code ${code}.`);
  }
  if (!matches(q.op, value)) throw new Error(`Unexpected plumb ${q.op} response. Check your installed Plumb build.`);
  return value as Responses[Q['op']];
}

const execute = promisify(execFile);

export function runner(executable: string, cwd: string, signal: AbortSignal): Run {
  return async request => {
    const { stdout, stderr, code } = await execute(executable, commandLine(request), {
      cwd, env: offlineEnvironment(), signal, shell: false, windowsHide: true,
      encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, timeout: 300_000,
    }).then(output => ({ ...output, code: 0 }), error => {
      if (error.code === 'ENOENT') throw new Error('Plumb not found. Check the study folder and plumb.path in Settings.');
      if (error.killed || typeof error.code !== 'number') throw error;
      return { stdout: String(error.stdout), stderr: String(error.stderr), code: error.code as number };
    });
    return decode(request, code, stdout, stderr);
  };
}
