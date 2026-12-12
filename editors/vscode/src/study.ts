import { dirname, isAbsolute, normalize, relative, resolve, sep } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { Diff, Experiment, Explanation, Inspection, record, Replay, Requirements, Run, Summary } from './cli';

export interface Evidence {
  kind: 'evidence';
  requirements: Requirements;
  summary?: Summary;
  explanation?: Explanation;
}

export type Result =
  | Evidence
  | { kind: 'graph'; report: Inspection }
  | { kind: 'diff'; report: Diff; old: string; next: string }
  | { kind: 'replay'; report: Replay; receipt: string };

export type Focus = { kind: 'obligation' | 'role' | 'node'; id: string };

export interface Access {
  trusted: boolean;
  enabled: boolean;
  local: boolean;
  dirty?: string;
}

export function blocked(access: Access): string | undefined {
  if (!access.trusted) return 'Plumb needs a trusted workspace.';
  if (!access.enabled) return 'Enable Plumb in Settings to use the study tools.';
  if (!access.local) return 'Open a local .plumb file to inspect a study.';
  if (access.dirty) return `Save or revert ${access.dirty} before inspecting files on disk.`;
}

export class Study {
  experiment?: Experiment;
  result?: Result;
  notice?: string;
  busy?: { label: string; controller: AbortController };
  history: Focus[] = [];

  invalidate(reason?: string): void {
    this.busy?.controller.abort();
    this.busy = undefined;
    this.result = undefined;
    this.history = [];
    this.notice = reason;
  }

  begin(label: string): AbortSignal {
    this.invalidate();
    const controller = new AbortController();
    this.busy = { label, controller };
    return controller.signal;
  }

  finish(signal: AbortSignal, result?: Result, notice?: string): boolean {
    if (signal.aborted || this.busy?.controller.signal !== signal) return false;
    this.busy = undefined;
    this.result = result;
    this.notice = notice;
    return true;
  }

  select(signal: AbortSignal, plan?: Experiment): void {
    if (!signal.aborted && this.busy?.controller.signal === signal) this.experiment = plan;
  }
}

export function samePlan(plans: Experiment[], previous?: Experiment): Experiment | undefined {
  return plans.find(plan => isDeepStrictEqual(plan, previous));
}

const changed = 'Plumb returned results for different inputs. Check the saved study again.';

export async function check(run: Run, file: string, experiment?: string): Promise<Evidence> {
  const requirements = await run({ op: 'requirements', file, experiment });
  if (!requirements.coverage || requirements.experiment?.name !== experiment) throw new Error(changed);
  if (!requirements.status) return { kind: 'evidence', requirements };

  // The audit summary separates the empirical result from coverage and study admission.
  const report = await run({ op: 'check', file, experiment });
  const summary = report.audit_summary;
  const recorded = Object.entries(requirements.obligations).filter(([, ob]) => ob.disposition);
  if (!summary?.study_admission || !summary.empirical || !summary.coverage ||
      !isDeepStrictEqual(summary.experiment ?? null, requirements.experiment) ||
      summary.status !== requirements.status || (report.scope_id ?? null) !== requirements.scope_id ||
      report.ir_sha256 !== requirements.provenance.ir_sha256 ||
      !isDeepStrictEqual(requirements.coverage, report.coverage) ||
      !isDeepStrictEqual(requirements.open_goals, report.open_goals ?? []) ||
      recorded.length !== Object.keys(report.findings).length ||
      recorded.some(([id, ob]) => !isDeepStrictEqual(ob.disposition, report.findings[id]?.disposition))) {
    throw new Error(changed);
  }
  return { kind: 'evidence', requirements, summary };
}

export async function explain(run: Run, file: string, evidence: Evidence, id: string): Promise<Evidence> {
  const { requirements } = evidence;
  if (!Object.prototype.hasOwnProperty.call(requirements.obligations, id) || !requirements.obligations[id].disposition) {
    throw new Error('This declaration has no recorded finding.');
  }
  const explanation = await run({ op: 'why', file, experiment: requirements.experiment?.name, id });
  const a = requirements.provenance;
  const b = explanation.provenance;
  if (explanation.finding.obligation_id !== id ||
      !isDeepStrictEqual(explanation.finding.disposition, requirements.obligations[id].disposition) ||
      !a.body_sha256 || a.body_sha256 !== b.body_sha256 ||
      a.ir_sha256 !== b.ir_sha256 || a.inputs_sha256 !== b.inputs_sha256 || a.std_lock_sha256 !== b.std_lock_sha256) {
    throw new Error(changed);
  }
  return { ...evidence, explanation };
}

interface Position { line: number; character: number }
export interface Hole {
  range: { start: Position; end: Position };
  message: string;
  info: {
    expected_type?: string;
    expected_unit?: string;
    role?: string;
    signature?: string;
    locals: { name: string; type?: string }[];
    candidates: string[];
  };
}

function position(p: unknown): p is Position {
  return record(p) && Number.isSafeInteger(p.line) && Number.isSafeInteger(p.character) &&
    Number(p.line) >= 0 && Number(p.character) >= 0;
}

// The language client's diagnostics middleware has already discarded the document version.
export function publishedHoles(message: unknown): { uri: string; version: number; holes: Hole[] } | undefined {
  if (!record(message) || message.method !== 'textDocument/publishDiagnostics' || !record(message.params)) return;
  const { uri, version, diagnostics } = message.params;
  if (typeof uri !== 'string' || typeof version !== 'number' || !Array.isArray(diagnostics)) return;
  const holes: Hole[] = [];
  for (const d of diagnostics) {
    if (d?.source !== 'plumb' || d.code !== 'P0304' || !position(d.range?.start) || !position(d.range?.end) ||
        typeof d.message !== 'string' || !Array.isArray(d.data?.hole?.candidates) || !Array.isArray(d.data.hole.locals)) continue;
    holes.push({ range: d.range, message: d.message, info: d.data.hole });
  }
  return { uri, version, holes };
}

export function inside(root: string, path: string): boolean {
  const rel = relative(root, path);
  return !isAbsolute(rel) && rel !== '..' && !rel.startsWith('..' + sep);
}

export function sourceFile(root: string, file: string, entry: string, source: string): string | undefined {
  // The loader may use absolute names for imports and lock-relative names for the entry.
  if (!source.endsWith('.plumb') || source.split(/[\\/]/).includes('..')) return;
  if (isAbsolute(source)) return inside(root, source) ? normalize(source) : undefined;
  let base = dirname(file);
  if (normalize(source).startsWith('std' + sep)) base = root;
  else {
    for (const _ of normalize(entry).split(sep).slice(1)) base = dirname(base);
    if (resolve(base, entry) !== normalize(file)) return;
  }
  const path = resolve(base, source);
  return inside(root, path) ? path : undefined;
}

export function utf16Column(line: string, column: number): number {
  const scalars = Array.from(line);
  if (!Number.isInteger(column) || column < 1 || column > scalars.length + 1) {
    throw new Error('Source location has changed. Expand the saved study again.');
  }
  return scalars.slice(0, column - 1).join('').length;
}
