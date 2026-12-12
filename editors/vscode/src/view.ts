import { Experiment } from './cli';
import { evidenceRows, receiptRows } from './evidence';
import { graphRows } from './graph';
import { Row, Tool, details, group, link, state, tools } from './rows';
import { Access, Focus, Hole, Result, Study, blocked } from './study';

function button(tool: Tool, icon: string, label = tools[tool], description?: string): Row {
  return link(label, icon, { type: 'run', tool }, description);
}

export function planDetails(plan: Experiment): string {
  return [
    ...Object.entries(plan.fixed).map(([k, v]) => k + ' = ' + v),
    ...plan.free.map(k => 'free ' + k),
    plan.witness && 'witness ' + plan.witness,
    plan.published_fit && 'published fit ' + plan.published_fit,
  ].filter(Boolean).join(' · ');
}

function holeRow(hole: Hole): Row {
  const { range, message, info } = hole;
  const position = `${range.start.line + 1}:${range.start.character + 1}`;
  const target = info.role ?? info.signature ?? info.expected_type ?? 'Expression';
  const children: Row[] = [link('Go to hole', 'go-to-file', { type: 'hole', range }, position, message)];
  for (const [label, value] of [['Expected type', info.expected_type], ['Expected unit', info.expected_unit],
    ['Role', info.role], ['Signature', info.signature]] as const) {
    if (value) children.push(details(label, info, value));
  }
  if (info.candidates.length) children.push(details('Matching locals', info, info.candidates.join(', '), 'lightbulb'));
  if (info.locals.length) children.push(group('In scope', 'symbol-variable',
    info.locals.map(local => ({ label: local.name, description: local.type ?? 'unknown type' }))));
  children.push(details('Diagnostic P0304', hole, message));
  return { label: `${position}  ${target}`, description: info.expected_unit, tooltip: message,
    children, expanded: true, icon: 'question' };
}

export function render(study: Study, access: Access, holes?: Hole[]): Row[] {
  const rows: Row[] = [];
  const issue = blocked(access);
  if (!access.trusted || !access.enabled || !access.local) {
    rows.push({ label: issue!, icon: 'info' });
    if (!access.enabled) rows.push(link('Plumb settings', 'settings-gear', { type: 'settings' }));
    return rows;
  }
  if (holes?.length) rows.push(group('Live expression holes', 'question', holes.map(holeRow), true));
  if (issue) {
    rows.push({ label: issue, icon: 'edit' });
    return rows;
  }
  if (study.busy) return [...rows, link(study.busy.label + '…', 'loading~spin', { type: 'cancel' }, 'Cancel')];
  if (study.notice) rows.push(details(study.notice, study.notice, undefined, 'info'));
  const result = study.result;
  if (!result || (result.kind === 'evidence' && result.requirements.coverage)) {
    const selected = study.experiment;
    rows.push(button('selectExperiment', 'list-selection', selected?.name ?? 'Select experiment…',
      selected && `${selected.theory} · ${selected.scope}`));
    if (selected) rows.push(details('Experiment plan', selected, planDetails(selected)));
  }
  if (!result) rows.push(button('checkStudy', 'play'));
  const focus = study.history[study.history.length - 1];
  if (focus) rows.push(link('Back', 'arrow-left', { type: 'back' }));
  if (result?.kind === 'evidence') rows.push(...evidenceRows(result, focus));
  else if (result?.kind === 'graph') rows.push(...graphRows(result.report, focus?.id));
  else if (result) rows.push(...receiptRows(result));
  rows.push(group('Inspect saved study', 'search', [
    ...(result ? [button('checkStudy', 'play')] : []),
    button('scopeRequirements', 'library'), button('expandStudy', 'type-hierarchy'), button('impact', 'references'),
  ], !result));
  rows.push(group('Receipts', 'files', [button('diffReceipts', 'diff'), button('replayReceipt', 'history')]));
  return rows;
}

interface Choice {
  label: string;
  description: string;
  detail?: string;
  focus: Focus;
}

export function searchItems(result: Result): Choice[] {
  if (result.kind === 'graph') return result.report.graph.nodes.map(n => ({
    label: n.name, description: [n.kind, n.case].filter(Boolean).join(' · '),
    detail: [n.id, ...n.aliases].join(' · '), focus: { kind: 'node', id: n.id },
  }));
  if (result.kind !== 'evidence') return [];
  const items: Choice[] = [];
  const roles = new Set<string>();
  for (const [id, ob] of Object.entries(result.requirements.obligations)) {
    items.push({ label: id, description: state(ob.disposition), detail: ob.disposition?.detail ?? ob.phenomenon,
      focus: { kind: 'obligation', id } });
    for (const role of ob.required_roles) roles.add(role);
  }
  for (const id of roles) items.push({ label: id, description: 'prediction role', focus: { kind: 'role', id } });
  return items;
}
