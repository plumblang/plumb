import { GraphNode, Inspection, Member, Theory } from './cli';
import { Row, details, group, link, state, words } from './rows';

function quantity(node: GraphNode): string {
  const q = node.quantity;
  const type = q?.ty ?? q?.unit;
  const expr = q?.expression ?? q?.source;
  const domain = node.domain;
  return [type, domain && `[${domain.lo}, ${domain.hi}]`, expr && '= ' + expr].filter(Boolean).join(' ');
}

function describe(n: GraphNode): string {
  return [n.case, words(n.kind), quantity(n), n.finding && 'current ' + state(n.finding.disposition)]
    .filter(Boolean).join(' · ');
}

export function graphRows(report: Inspection, selected?: string): Row[] {
  const { graph, impact } = report;
  const nodes = new Map(graph.nodes.map(n => [n.id, n]));
  const name = (id: string) => nodes.get(id)?.name ?? id;

  function jump(id: string, relation?: string, label?: string): Row {
    const n = nodes.get(id);
    if (!n) return { label: id, description: 'outside this graph' };
    const description = [relation, describe(n)].filter(Boolean).join(' · ');
    return link(label ?? n.name, 'symbol-field', { type: 'jump', focus: { kind: 'node', id } },
      description, [n.name, id, description, n.statement ?? n.predicate].filter(Boolean).join('\n'));
  }

  function member(m: Member): Row {
    const from = m.status === 'inherited' ? ' from ' + name(m.declared_by) : '';
    const via = m.mixin ? ' via ' + name(m.mixin) : '';
    return jump(m.node, m.status + from + via, m.name);
  }

  function theory(t: Theory): Row {
    const children = [jump(t.id, 'theory')];
    if (t.extends) children.push(jump(t.extends, 'extends'));
    for (const [label, members] of [['Parameters', t.parameters], ['Definitions', t.definitions],
      ['Predictions', t.predictions]] as const) {
      if (members.length) children.push(group(label, 'symbol-variable', members.map(member), true));
    }
    if (t.constraints.length) children.push(group('Constraints', 'filter', t.constraints.map(id => jump(id))));
    if (t.premises.length) children.push(group('Premises', 'book', t.premises.map(id => jump(id))));
    for (const [role, reason] of Object.entries(t.unresolved)) children.push(details(role, t, reason, 'warning'));
    children.push(details('Full theory', t));
    return { label: t.name, description: t.extends ? 'extends ' + name(t.extends) : undefined, icon: 'symbol-class', children };
  }

  function inspect(n: GraphNode): Row {
    const children: Row[] = [];
    if (n.location) {
      const l = n.location;
      children.push(link('Go to source', 'go-to-file', { type: 'source', location: l }, `${l.file}:${l.line}:${l.column}`));
    }
    children.push(link('Trace possible impact', 'references', { type: 'run', tool: 'impact', symbol: n.id }));
    const q = n.quantity;
    if (q) {
      children.push(details('Quantity', q, quantity(n), 'symbol-variable'));
      if (q.source && q.source !== q.expression) children.push(details('As written', q, q.source));
      const value = q.coherent_value;
      if (value) {
        const text = value.kind === 'enclosure' ? `[${value.lo}, ${value.hi}]` :
          value.coefficient + (value.pi_power ? ' × π^' + value.pi_power : '');
        children.push(details(n.stages ? 'Coherent value before stages' : 'Coherent value', value, text, 'symbol-number'));
      }
    }
    if (n.statement ?? n.predicate) children.push(details('Statement', n, n.statement ?? n.predicate));
    if (n.stages) children.push(group('Observation stages', 'list-ordered', n.stages.map((s, i) =>
      details(`${i + 1}. ${words(s.kind)}`, s))));
    if (n.finding) children.push(details('Current finding', n.finding, state(n.finding.disposition), 'beaker'));
    const inputs: Row[] = [], readers: Row[] = [], structure: Row[] = [];
    for (const edge of graph.edges) {
      if (edge.from !== n.id && edge.to !== n.id) continue;
      const out = edge.from === n.id;
      const row = jump(out ? edge.to : edge.from, (out ? '→ ' : '← ') + words(edge.kind));
      if (!edge.dependency) structure.push(row);
      else if (out) inputs.push(row);
      else readers.push(row);
    }
    if (inputs.length) children.push(group('Depends on', 'arrow-down', inputs, true));
    if (readers.length) children.push(group('Used by', 'arrow-up', readers, true));
    if (structure.length) children.push(group('Structural links', 'type-hierarchy', structure));
    children.push(details('Full declaration', n, n.id));
    return { label: n.name, icon: 'symbol-field', description: describe(n), expanded: true, children };
  }

  const rows: Row[] = [];
  if (report.missing_backend_evidence?.length) {
    rows.push(group('Findings withheld', 'warning', report.missing_backend_evidence.map(gap =>
      details(gap.case ?? report.entry, gap, gap.message, 'warning')), true));
  }
  if (impact) rows.push({ label: 'Possible impact only', description: 'no edit evaluated', icon: 'info' });
  else if (graph.nodes.some(n => n.case)) rows.push({ label: 'Graph includes all experiments', icon: 'info' });
  if (selected) {
    const node = nodes.get(selected);
    if (node) rows.push(inspect(node));
  }
  rows.push(link('Find in graph…', 'search', { type: 'find' }, `${nodes.size} nodes · ${graph.edges.length} links`));
  if (impact) {
    rows.push(jump(impact.symbol, 'impact source'));
    rows.push(group('Possibly affected obligations', 'checklist', impact.obligations.map(id => jump(id)), true));
    rows.push(group('Currently evaluated', 'pulse', impact.currently_evaluated.map(id => jump(id))));
    rows.push(group('Paths from source', 'references', impact.possible.map(p =>
      jump(p.id, `${p.distance} via ${name(p.via)}`)), true));
  }
  if (report.theories.length) rows.push(group('Expanded theories', 'symbol-class', report.theories.map(theory), !selected));
  const quantities = graph.nodes.filter(n => n.quantity);
  if (quantities.length) rows.push({ label: 'Quantities', icon: 'symbol-variable', description: String(quantities.length),
    children: () => quantities.map(n => jump(n.id)) });
  const kinds = new Map<string, GraphNode[]>();
  for (const n of graph.nodes) {
    if (!kinds.has(n.kind)) kinds.set(n.kind, []);
    kinds.get(n.kind)!.push(n);
  }
  rows.push(group('Dependency graph', 'type-hierarchy', [...kinds.keys()].sort().map(kind => ({
    label: words(kind), icon: 'symbol-namespace', description: String(kinds.get(kind)!.length),
    children: () => kinds.get(kind)!.map(n => jump(n.id)),
  }))));
  rows.push(details('Full inspection', report));
  return rows;
}
