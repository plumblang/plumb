import { Change, Goal, Observation } from './cli';
import { Evidence, Focus, Result } from './study';
import { Row, details, group, link, state, symbol, words } from './rows';

function goalRows(goals: Goal[], obligation: (id: string) => Row): Row[] {
  return goals.map(goal => ({
    label: words(goal.kind), description: goal.summary, tooltip: goal.summary, icon: 'target',
    children: [
      details(goal.summary, goal),
      ...(goal.block ? [obligation(goal.block)] : []),
      ...(goal.resolution_paths ?? []).map(path => details(words(path.action), path, undefined, 'lightbulb')),
    ],
  }));
}

export function evidenceRows({ requirements: r, summary, explanation }: Evidence, focus?: Focus): Row[] {
  const obligations = new Map(Object.entries(r.obligations));
  const observations = new Map(Object.entries(r.observations));
  const premises = new Map(Object.entries(r.premises));
  const roles = new Map<string, string[]>();
  for (const [id, ob] of obligations) {
    for (const role of ob.required_roles) {
      if (!roles.has(role)) roles.set(role, []);
      roles.get(role)!.push(id);
    }
  }

  function obligation(id: string): Row {
    const ob = obligations.get(id);
    return ob ? link(id, symbol(ob.disposition), { type: 'jump', focus: { kind: 'obligation', id } },
      state(ob.disposition), [id, state(ob.disposition), ob.disposition?.detail ?? ob.phenomenon].filter(Boolean).join('\n')) :
      { label: id, icon: 'question', description: 'outside this report' };
  }

  function role(id: string): Row {
    const count = roles.get(id)!.length;
    return link(id, 'symbol-interface', { type: 'jump', focus: { kind: 'role', id } },
      count === 1 ? '1 obligation' : `${count} obligations`);
  }

  function observation(id: string, obs: Observation): Row {
    const children = Object.entries(obs.roles).map(([name, data]) => ({
      ...(roles.has(name) ? role(name) : details(name, data)),
      description: [data.expected_unit, ...data.coordinate_axes].join(' · '),
    }));
    return { label: id, icon: 'eye', description: obs.symbol, children: [
      ...children, ...obs.upstream.map(obligation), details('Conditioning and assumptions', obs),
    ] };
  }

  function focused({ kind, id }: Focus): Row[] {
    if (kind === 'role') {
      const observed = [...observations].filter(([, obs]) => Object.prototype.hasOwnProperty.call(obs.roles, id));
      return [{
        label: id, icon: 'symbol-interface', description: 'prediction role', expanded: true, children: [
          ...observed.map(([name, obs]) => {
            const data = obs.roles[id];
            return details(name, obs, [data.expected_unit, ...data.coordinate_axes].join(' · '), 'eye');
          }),
          group('Required by', 'references', (roles.get(id) ?? []).map(obligation), true),
        ],
      }];
    }
    const ob = obligations.get(id);
    if (!ob) return [];
    const d = ob.disposition;
    const children: Row[] = [];
    if (d) children.push(link('Explain this finding', 'question', { type: 'why', id }, 'plumb why'));
    const reason = d?.detail ?? d?.outcome?.detail ?? ob.phenomenon;
    if (reason) children.push(details(reason, ob, undefined, 'info'));
    if (ob.prerequisites.length) children.push(group('Prerequisites', 'list-tree', ob.prerequisites.map(obligation), true));
    if (ob.required_roles.length) children.push(group('Required roles', 'symbol-interface', ob.required_roles.map(role), true));
    for (const [label, names] of [['Observed', ob.observed], ['Declared', ob.declared]] as const) {
      if (!names.length || (label === 'Declared' && names.join('\0') === ob.observed.join('\0'))) continue;
      children.push(group(label, 'eye', names.map(name => {
        const obs = observations.get(name);
        return obs ? observation(name, obs) : { label: name };
      })));
    }
    for (const cut of ob.accept) children.push({ label: 'Accept', description: cut, icon: 'filter' });
    if (ob.premises.length) children.push(group('Premises', 'book', ob.premises.map(name =>
      details(name, premises.get(name) ?? name, premises.get(name)?.statement))));
    children.push(details('Full obligation', ob));
    return [{ label: id, icon: symbol(d), expanded: true, description: state(d), children }];
  }

  const rows: Row[] = [];
  if (focus) rows.push(...focused(focus));
  if (explanation && (!focus || focus.id === explanation.finding.obligation_id)) {
    const why = explanation;
    rows.push({ label: 'Why', description: why.finding.obligation_id, icon: 'question', expanded: true, children: [
      details(why.meaning, why, undefined, 'info'),
      details('Next check', why, why.next_check, 'lightbulb'),
      ...(why.joint_excluded ? [{ label: 'Excluded from joint coverage', icon: 'warning' }] : []),
      ...why.upstream.map(f => obligation(f.obligation_id)),
      ...(why.missing_upstream ? [obligation(why.missing_upstream)] : []),
      ...goalRows(why.open_goals, obligation),
      ...Object.entries(why.finding.measures ?? {}).map(([name, value]) => details(name, value, compact(value), 'symbol-number')),
      details('Full explanation and evidence', why),
    ] });
  }
  if (summary) {
    rows.push({ label: r.scope_id ?? 'Audit', description: words(summary.status), icon: 'beaker', expanded: true, children: [
      details('Empirical result', summary, words(summary.empirical), 'pulse'),
      details('Coverage', r.coverage, words(summary.coverage), 'list-tree'),
      details('Study admission', summary.study_admission, words(summary.study_admission.status), 'filter'),
      details('Tested domain', summary.tested_domain, words(summary.tested_domain.kind), 'symbol-parameter'),
      ...(summary.secondary_statuses ?? []).map(s => details('Also', summary, words(s))),
      details('Next action', summary, words(summary.next_action), 'lightbulb'),
    ] });
  } else if (!r.coverage) {
    rows.push({ label: r.scope_id ?? 'Frozen scope', description: 'declarations only', icon: 'book' });
    rows.push({ label: 'No candidate evaluated', icon: 'info' });
  }
  if (r.coverage) rows.push(details('Coverage counts', r.coverage,
    Object.entries(r.coverage.counts).map(([name, count]) => `${count} ${words(name)}`).join(' · '), 'list-unordered'));
  if (r.coverage?.joint_excluded?.length) rows.push(group('Excluded from joint coverage', 'warning',
    r.coverage.joint_excluded.map(obligation), true));
  if (r.open_goals.length) rows.push(group('Open goals', 'target', goalRows(r.open_goals, obligation), true));
  const many = obligations.size + roles.size > 12;
  if (many) rows.push(link('Find an obligation or role…', 'search', { type: 'find' }));
  rows.push(group('Obligations', 'checklist', [...obligations.keys()].map(obligation), !focus && !many));
  if (roles.size) rows.push(group('Required roles', 'symbol-interface', [...roles.keys()].map(role)));
  if (observations.size) rows.push(group('Observations', 'eye', [...observations].map(([id, obs]) => observation(id, obs))));
  for (const [id, scope] of Object.entries(r.scopes)) {
    rows.push({ label: id, description: 'scope', icon: 'library', children: [
      ...scope.policies.map(label => ({ label, icon: 'law' })), ...scope.obligations.map(obligation), details('Full scope', scope),
    ] });
  }
  rows.push(details('Requirements and provenance', r));
  return rows;
}

function compact(value: unknown): string {
  const text = value === undefined ? 'absent' : typeof value === 'string' ? value : JSON.stringify(value);
  return text.length > 120 ? text.slice(0, 119) + '…' : text;
}

function changes(label: string, rows: Change[]): Row {
  return group(label, 'diff', rows.map(c =>
    link(c.path, 'diff-modified', { type: 'details', value: c }, `${compact(c.old)} → ${compact(c.new)}`,
      `${words(c.area)}\n${c.path}\nBefore  ${compact(c.old)}\nAfter  ${compact(c.new)}`)), label === 'Scientific changes');
}

export function receiptRows(result: Extract<Result, { kind: 'diff' | 'replay' }>): Row[] {
  if (result.kind === 'replay') {
    const r = result.report;
    return [
      details('Offline replay', r, r.status, r.status === 'mismatch' ? 'error' : 'history'),
      details('Receipt', r, result.receipt), details('Target', r, r.target),
      ...(r.case ? [details('Recorded experiment', r, r.case)] : []),
      details('Expected body SHA-256', r, r.expected_body_sha256),
      details('Actual body SHA-256', r, r.actual_body_sha256),
      changes('Scientific changes', r.scientific),
    ];
  }
  const r = result.report;
  return [
    details('Receipt changes', r, r.same_body ? 'same body' : 'different bodies', 'diff'),
    details('Earlier', r.old_attempt_id, result.old), details('Later', r.new_attempt_id, result.next),
    { label: 'Use plumb compare to establish comparability', icon: 'info' },
    changes('Scientific changes', r.scientific), changes('Provenance', r.provenance), changes('Packaging', r.packaging),
    group('Comparison refusals', 'warning', r.comparison_refusals.map(item =>
      details(item.obligation_id, item, words(item.reason) + ' · ' + item.detail, 'circle-slash')), true),
  ];
}
