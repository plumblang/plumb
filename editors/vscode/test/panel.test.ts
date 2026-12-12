import { strict as assert } from 'node:assert';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { perform, Prompts } from '../src/actions';
import { commandLine, decode, offlineEnvironment, Request, Run } from '../src/cli';
import { StudyPanel } from '../src/panel';
import { Row, tools } from '../src/rows';
import { Access, blocked, check, explain, publishedHoles, samePlan, sourceFile, Study, utf16Column } from '../src/study';
import { render, searchItems } from '../src/view';
import { file, graph, holes, id, impact, plan, requirements, role, summary, why } from './fixtures';
import { commands, document, host, Uri, window, workspace } from './vscode';

const ready: Access = { enabled: true, trusted: true, local: true };
const evidence = { kind: 'evidence' as const, requirements, summary };
const audit = {
  audit_summary: summary, coverage: requirements.coverage, ir_sha256: 'ir', scope_id: requirements.scope_id,
  open_goals: requirements.open_goals, findings: { [id]: why.finding, calibration: why.upstream[0] },
};
const replay = { status: 'mismatch' as const, expected_body_sha256: 'old', actual_body_sha256: 'new', target: file,
  case: plan.name, scientific: [{ area: 'coverage', path: '/body/coverage', old: 1, new: 2 }] };
const diff = {
  scientific: [{ area: 'status', path: '/body/scope', new: null }], provenance: [], packaging: [],
  same_body: false, old_attempt_id: 'before', new_attempt_id: 'after',
  comparison_refusals: [{ obligation_id: id, reason: 'incompatible_conditioning', detail: 'Different conditioning.' }],
};
const replies = { experiments: [plan], requirements, audit, why, expand: graph, impact, replay, diff };
const inputs = ['/lab/old.json', '/lab/new.json'];
const prompts: Prompts = {
  experiment: async plans => plans[0], text: async () => 'base', input: async () => inputs[0],
  replayInputs: async () => 'recorded',
};
function mockRun(calls: Request[], overrides: Record<string, unknown> = {}): Run {
  return async request => {
    calls.push(request);
    const command = commandLine(request)[2] as keyof typeof replies;
    const value = overrides[command] ?? replies[command];
    return decode(request, command === 'replay' ? 1 : 0, JSON.stringify(value), '');
  };
}
function children(row: Row): Row[] {
  return typeof row.children === 'function' ? row.children() : row.children ?? [];
}
function find(rows: Row[], label: string): Row {
  const row = rows.find(row => row.label === label);
  assert.ok(row, `Missing "${label}" in ${rows.map(r => r.label)}`);
  return row;
}
function under(rows: Row[], label: string): Row[] { return children(find(rows, label)); }

test('trusted, enabled, local, saved documents are required for disk actions', () => {
  for (const access of [{ ...ready, trusted: false }, { ...ready, enabled: false },
    { ...ready, local: false }, { ...ready, dirty: 'source.csv' }]) {
    const study = new Study();
    study.result = evidence;
    assert.ok(blocked(access));
    assert.ok(render(study, access).every(row => !row.children && row.action?.type !== 'run'));
  }
  assert.equal(blocked(ready), undefined);
  assert.equal(offlineEnvironment().PLUMB_LEAN_DISABLE, '1');
  assert.equal(offlineEnvironment().PLUMB_OFFLINE, '1');
});

test('named audit, scope, explanation and graph use exact CLI argument boundaries', () => {
  const experiment = 'a';
  const nasty = '--class=/bin/false; touch owned';
  const cases: [Request, string[]][] = [
    [{ op: 'check', file }, ['check', file]],
    [{ op: 'check', file, experiment }, ['audit', file, '--case=a']],
    [{ op: 'requirements', file, experiment }, ['requirements', file, '--case=a']],
    [{ op: 'requirements', scope: 'lab' }, ['requirements', '--scope=lab']],
    [{ op: 'why', file, experiment, id }, ['why', file, '--case=a', '--obligation=' + id]],
    [{ op: 'expand', file }, ['expand', file]],
    [{ op: 'impact', file, symbol: nasty }, ['impact', file, '--symbol=' + nasty]],
    [{ op: 'diff', old: inputs[0], next: inputs[1] }, ['diff', ...inputs]],
    [{ op: 'replay', file, receipt: inputs[0], fix: inputs[1] }, ['replay', inputs[0], '--target', file, '--fix', inputs[1]]],
  ];
  for (const [request, expected] of cases) assert.deepEqual(commandLine(request), ['--offline', '--json', ...expected]);
});

test('stale completions and late selections cannot replace a newer check', () => {
  const study = new Study();
  const old = study.begin('check');
  study.select(old, plan);
  const next = study.begin('inspect');
  assert.ok(old.aborted);
  study.select(old, undefined);
  assert.equal(study.experiment, plan);
  assert.equal(study.finish(old, evidence), false);
  assert.equal(study.finish(next, { kind: 'graph', report: graph }), true);
  assert.equal(study.finish(next, evidence), false);
  assert.equal(study.result?.kind, 'graph');
  study.invalidate();
  assert.equal(study.result, undefined);
  assert.equal(study.busy, undefined);
});

test('selection never scores, cancelled selection never changes models, and check honors the exact experiment', async () => {
  const calls: Request[] = [], study = new Study();
  const run = mockRun(calls);
  await perform({ type: 'run', tool: 'selectExperiment' }, file, study, undefined, study.begin('select'), run, prompts);
  assert.deepEqual(calls, [{ op: 'experiments', file }]);
  assert.deepEqual(study.experiment, plan);
  assert.equal(samePlan([{ ...plan, theory: 'different' }], plan), undefined);
  const chosen = await perform({ type: 'run', tool: 'checkStudy' }, file, study, undefined, study.begin('check'), run,
    { ...prompts, experiment: async () => assert.fail('already selected') });
  assert.deepEqual(calls.slice(-2), [
    { op: 'requirements', file, experiment: plan.name }, { op: 'check', file, experiment: plan.name },
  ]);
  assert.deepEqual(chosen.result, evidence);
  const cancelled = await perform({ type: 'run', tool: 'selectExperiment' }, file, study, evidence, study.begin('select'),
    run, { ...prompts, experiment: async () => undefined });
  assert.equal(cancelled.result, evidence);
  assert.deepEqual(study.experiment, plan);
});

test('unrelated audit and explanation data are refused even on a successful CLI exit', async () => {
  for (const bad of [{ ...audit, ir_sha256: 'other' }, { ...audit, coverage: { counts: {} } },
    { ...audit, findings: { ...audit.findings, [id]: why.upstream[0] } }, { ...audit, scope_id: 'changed' },
    { ...audit, open_goals: [] },
    { ...audit, audit_summary: { ...summary, experiment: { name: 'different' } } }]) {
    await assert.rejects(check(mockRun([], { audit: bad }), file, plan.name), /different inputs/);
  }
  await assert.rejects(explain(mockRun([], { why: { ...why, provenance: { ...why.provenance, inputs_sha256: 'new' } } }),
    file, evidence, id), /different inputs/);
  const calls: Request[] = [];
  await assert.rejects(explain(mockRun(calls), file, evidence, 'constructor'), /no recorded finding/);
  assert.equal(calls.length, 0);
});

test('obligations, upstream causes, typed roles and explanations remain independently navigable', async () => {
  const study = new Study();
  study.result = evidence;
  const rows = render(study, ready);
  const summaryRows = under(rows, 'primary');
  assert.equal(find(summaryRows, 'Empirical result').description, 'conflict');
  assert.equal(find(summaryRows, 'Study admission').description, 'rejected');
  assert.equal(find(summaryRows, 'Coverage').description, 'incomplete');
  assert.equal(find(summaryRows, 'Next action').description, 'review assumptions');
  assert.equal(find(under(rows, 'Obligations'), id).description, 'blocked · blocked by upstream');
  assert.equal(find(under(rows, 'Obligations'), 'calibration').description, 'conflict');
  study.history.push({ kind: 'obligation', id });
  const selected = under(render(study, ready), id);
  const prereqs = under(selected, 'Prerequisites');
  assert.deepEqual(find(prereqs, 'calibration').action, { type: 'jump', focus: { kind: 'obligation', id: 'calibration' } });
  assert.equal(find(prereqs, 'external').action, undefined);
  assert.deepEqual(find(selected, 'Explain this finding').action, { type: 'why', id });
  assert.equal(find(under(selected, 'Required roles'), role).action?.type, 'jump');
  study.history.push({ kind: 'role', id: role });
  const focused = under(render(study, ready), role);
  assert.equal(find(focused, 'speed').description, 'km/s · time');
  assert.equal(find(under(focused, 'Required by'), id).action?.type, 'jump');
  study.history = [];
  const calls: Request[] = [];
  study.result = await explain(mockRun(calls), file, evidence, id);
  assert.deepEqual(calls, [{ op: 'why', file, experiment: plan.name, id }]);
  assert.equal(find(under(render(study, ready), 'Why'), 'Next check').description, why.next_check);
});

test('scope-only inspection has no candidate, verdict or explain action', async () => {
  const r = { ...requirements, scope_id: 'base', status: null, coverage: null, experiment: null, theory: null,
    obligations: { [id]: { ...requirements.obligations[id], disposition: null } } };
  const study = new Study(), calls: Request[] = [];
  const result = await perform({ type: 'run', tool: 'scopeRequirements' }, file, study, undefined,
    study.begin('inspect'), mockRun(calls, { requirements: r }), prompts);
  assert.deepEqual(calls, [{ op: 'requirements', scope: 'base' }]);
  study.finish(study.busy!.controller.signal, result.result);
  study.history.push({ kind: 'obligation', id });
  const rows = render(study, ready);
  assert.equal(find(rows, 'base').description, 'declarations only');
  assert.ok(!under(rows, id).some(r => r.action?.type === 'why'));
});

test('graph keeps structural links separate and exposes possible impact without predicting a result', () => {
  const study = new Study();
  study.result = { kind: 'graph', report: graph };
  study.history.push({ kind: 'node', id: 'B.shift' });
  const rows = render(study, ready);
  assert.equal(under(rows, 'Findings withheld')[0].description, 'Backend evidence required.');
  const t = under(under(rows, 'Expanded theories'), 'B');
  assert.match(under(t, 'Definitions')[0].description!, /overridden/);
  const focus = under(rows, 'shift');
  assert.equal(find(focus, 'Coherent value').description, '5');
  assert.deepEqual(find(focus, 'Trace possible impact').action, { type: 'run', tool: 'impact', symbol: 'B.shift' });
  assert.equal(under(focus, 'Depends on')[0].label, 'base');
  assert.equal(under(focus, 'Used by')[0].label, id);
  assert.equal(under(focus, 'Structural links')[0].label, 'B');
  assert.equal(under(under(rows, 'Dependency graph'), 'definition').length, 2);
  study.result = { kind: 'graph', report: impact };
  const after = render(study, ready);
  assert.equal(find(after, 'Possible impact only').description, 'no edit evaluated');
  assert.equal(find(after, 'Currently evaluated').description, '0');
  assert.match(under(after, 'Paths from source')[0].description!, /1 via shift/);
});

test('large reports are searchable by role, obligation, reason, graph ID or alias', () => {
  const study = new Study();
  const obligations = Object.fromEntries(Array.from({ length: 20 }, (_, i) => ['finding' + i, requirements.obligations[id]]));
  study.result = { ...evidence, requirements: { ...requirements, obligations } };
  const rows = render(study, ready);
  assert.equal(find(rows, 'Find an obligation or role…').action?.type, 'find');
  assert.equal(find(rows, 'Obligations').expanded, false);
  const items = searchItems(study.result);
  assert.equal(items.length, 21);
  assert.deepEqual(items.find(i => i.label === role)?.focus, { kind: 'role', id: role });
  assert.match(items[0].detail!, /Calibration/);
  const nodes = searchItems({ kind: 'graph', report: graph });
  assert.equal(nodes.find(i => i.label === 'shift')?.focus.id, 'B.shift');
});

test('source locations respect workspace boundaries, nested lock paths and Unicode columns', () => {
  assert.equal(utf16Column('a💡?z', 3), 3);
  assert.throws(() => utf16Column('x', 3), /changed/);
  const root = resolve('/lab'), study = resolve('/lab/ws/a/b.plumb');
  assert.equal(sourceFile(root, study, 'a/b.plumb', 'input.plumb'), resolve('/lab/ws/input.plumb'));
  assert.equal(sourceFile(root, study, 'a/b.plumb', 'std/core.plumb'), resolve('/lab/std/core.plumb'));
  const imported = resolve('/lab/ws/helper.plumb');
  assert.equal(sourceFile(root, study, 'a/b.plumb', imported), imported);
  for (const path of ['../leak.plumb', '/other/module.plumb', 'a.json', 'a/../leak.plumb']) {
    assert.equal(sourceFile('/lab', file, 'a study.plumb', path), undefined);
  }
});

test('receipt actions preserve ordering, recorded case and refusal, including replay exit 1', async () => {
  const study = new Study(), calls: Request[] = [];
  study.experiment = plan;
  const files = [...inputs];
  const result = await perform({ type: 'run', tool: 'diffReceipts' }, file, study, undefined, study.begin('diff'),
    mockRun(calls), { ...prompts, input: async () => files.shift() });
  study.finish(study.busy!.controller.signal, result.result);
  assert.deepEqual(calls[0], { op: 'diff', old: inputs[0], next: inputs[1] });
  const rows = render(study, ready);
  assert.equal(under(rows, 'Scientific changes')[0].description, 'absent → null');
  assert.match(under(rows, 'Comparison refusals')[0].description!, /Different conditioning/);
  const replayed = await perform({ type: 'run', tool: 'replayReceipt' }, file, study, undefined, study.begin('replay'),
    mockRun(calls), prompts);
  study.finish(study.busy!.controller.signal, replayed.result);
  assert.deepEqual(commandLine(calls[1]), ['--offline', '--json', 'replay', inputs[0], '--target', file]);
  assert.equal(find(render(study, ready), 'Offline replay').description, 'mismatch');
  assert.throws(() => decode(calls[1], 2, '{"message":"bad lock"}', ''), /bad lock/);
  assert.throws(() => decode(calls[1], 1, '{"status":"reproduced"}', 'unexpected'), /unexpected/);
  assert.throws(() => decode(calls[1], 0, 'not json', ''), /Invalid JSON/);
  assert.throws(() => decode(calls[1], 0, '{}', ''), /Unexpected/);
});

test('replay requires every selected external input and ignores the current case', async () => {
  const study = new Study(), calls: Request[] = [];
  study.experiment = { ...plan, name: 'other' };
  const files = ['/lab/receipt.json', '/lab/witness.json', '/lab/fix.json'];
  const action = { type: 'run' as const, tool: 'replayReceipt' as const };
  const dialog = { ...prompts, replayInputs: async () => 'both' as const, input: async () => files.shift() };
  const result = await perform(action, file, study, undefined, study.begin('replay'), mockRun(calls), dialog);
  assert.deepEqual(calls, [{ op: 'replay', file, receipt: '/lab/receipt.json', witness: '/lab/witness.json', fix: '/lab/fix.json' }]);
  assert.equal(result.result?.kind, 'replay');
  files.push('/lab/receipt.json', '/lab/witness.json');
  await perform(action, file, study, undefined, study.begin('replay'), mockRun(calls), dialog);
  assert.equal(calls.length, 1);
  const ok = { ...replay, actual_body_sha256: 'old', status: 'reproduced', scientific: [] };
  assert.deepEqual(decode(calls[0], 0, JSON.stringify(ok), ''), ok);
});

test('only versioned typed server holes are shown and candidate names are read-only', () => {
  const update = holes('file:///lab/test.plumb', 4);
  const live = publishedHoles(update)!;
  assert.equal(live.holes.length, 1);
  assert.equal(publishedHoles({ ...update, params: { ...update.params, version: undefined } }), undefined);
  update.params.diagnostics[0].source = 'another';
  assert.deepEqual(publishedHoles(update)?.holes, []);
  const rows = render(new Study(), { ...ready, dirty: 'test.plumb' }, live.holes);
  const hole = children(under(rows, 'Live expression holes')[0]);
  assert.equal(find(hole, 'Expected unit').description, 'km/s');
  assert.equal(find(hole, 'Matching locals').action?.type, 'details');
  assert.deepEqual(find(hole, 'Go to hole').action, { type: 'hole', range: live.holes[0].range });
});

test('manifest entries match the native view and routed tools', () => {
  const pkg = JSON.parse(readFileSync('package.json', 'utf8'));
  const ids = pkg.contributes.commands.map((item: {command: string}) => item.command);
  for (const command of Object.keys(tools)) assert.ok(ids.includes('plumb.' + command));
  assert.equal(pkg.contributes.views.plumb[0].id, 'plumb.study');
  assert.equal(pkg.contributes.configuration.properties['plumb.path'].scope, 'machine');
  assert.equal(pkg.capabilities.untrustedWorkspaces.supported, 'limited');
});

test('native panel routes real subprocess arguments and rejects stale commands, buffers, symlinks and permissions',
  { skip: process.platform === 'win32' }, async () => {
    const temp = mkdtempSync(join(process.cwd(), 'node_modules/.cache/panel-'));
    const root = join(temp, 'trusted');
    mkdirSync(root);
    const log = join(temp, 'calls');
    const calls = () => existsSync(log) ? readFileSync(log, 'utf8').trim().split('\n').map(line => JSON.parse(line)) : [];
    const rows = () => host.tree!.getChildren();
    const click = (row: Row) => {
      const command = host.tree!.getTreeItem(row).command!;
      return () => commands.executeCommand(command.command, ...command.arguments);
    };
    const target = document(join(root, 'a; study.plumb'));
    const imported = document(join(root, 'imported.plumb'));
    writeFileSync(target.uri.fsPath, 'unmodified');
    writeFileSync(imported.uri.fsPath, 'input');
    host.root = root;
    host.executable = join(temp, 'local plumb');
    const cli = [
      '#!/usr/bin/env node',
      "const fs = require('node:fs');",
      'const args = process.argv.slice(2);',
      "fs.appendFileSync(" + JSON.stringify(log) + ", JSON.stringify([args, process.cwd(), process.env.PLUMB_OFFLINE, process.env.PLUMB_LEAN_DISABLE]) + '\\n');",
      'const output = ' + JSON.stringify(replies) + ';',
      'console.log(JSON.stringify(output[args[2]]));',
    ].join('\n');
    writeFileSync(host.executable, cli, { mode: 0o755 });
    window.activeTextEditor = { document: target };
    workspace.textDocuments = [target, imported];
    workspace.isTrusted = false;
    const panel = new StudyPanel(host.context);
    try {
      const run = () => commands.executeCommand('plumb.checkStudy');
      await run();
      assert.equal(calls().length, 0);
      workspace.isTrusted = true;
      host.trusted.fire();
      host.enabled = false;
      await run();
      host.enabled = true;
      target.isDirty = true;
      await run();
      assert.equal(calls().length, 0);
      panel.onMessage(holes(target.uri.toString(), 1));
      await click(find(children(under(rows(), 'Live expression holes')[0]), 'Go to hole'))();
      assert.deepEqual(host.shown[0].selection?.coordinates, [1, 36, 1, 37]);
      target.version++;
      host.edit.fire({ document: target, contentChanges: [{}] });
      panel.onMessage(holes(target.uri.toString(), 1));
      assert.ok(!rows().some(r => r.label === 'Live expression holes'));
      target.isDirty = false;
      host.save.fire(target);
      imported.isDirty = true;
      await run();
      assert.equal(calls().length, 0);
      imported.isDirty = false;
      host.save.fire(imported);
      await run();
      assert.deepEqual(calls().map(c => c[0][2]), ['experiments', 'requirements', 'audit']);
      for (const [args, cwd, offline, lean] of calls()) {
        assert.deepEqual(args.slice(0, 2), ['--offline', '--json']);
        assert.deepEqual([args[3], cwd, offline, lean], [target.uri.fsPath, root, '1', '1']);
      }
      const obligation = find(under(rows(), 'Obligations'), id);
      await click(obligation)();
      const oldShortcut = commands.executeCommand('plumb.explainFinding', obligation);
      await oldShortcut;
      assert.equal(calls().length, 3);
      const explain = click(find(under(rows(), id), 'Explain this finding'));
      await explain();
      assert.ok(calls()[3][0].includes('--case=limited'));
      assert.ok(calls()[3][0].includes('--obligation=' + id));
      await click(find(under(rows(), 'Why'), 'Next check'))();
      assert.match(host.details(), /Check prerequisite calibration/);
      host.disk.fire(Uri.file(join(root, 'data.csv')));
      assert.ok(!rows().some(r => r.label === 'Why'));
      assert.doesNotMatch(host.details(), /Check prerequisite/);
      await explain();
      await commands.executeCommand('plumb.explainFinding', obligation);
      assert.equal(calls().length, 4);
      writeFileSync(join(temp, 'plumb.lock'), '{}');
      await run();
      assert.equal(calls().length, 4);
      assert.match(rows()[0].label, /folder containing/);
      rmSync(join(temp, 'plumb.lock'));
      const foreign = document(join(temp, 'outside.plumb'));
      writeFileSync(foreign.uri.fsPath, 'untrusted');
      const linked = document(join(root, 'linked.plumb'));
      symlinkSync(foreign.uri.fsPath, linked.uri.fsPath);
      host.editor.fire({ document: linked });
      await run();
      assert.equal(calls().length, 4);
      host.editor.fire({ document: target });
      host.pick = async items => {
        target.isDirty = true;
        host.edit.fire({ document: target, contentChanges: [{}] });
        return items[0];
      };
      await run();
      assert.equal(calls().length, 5);
      assert.equal(calls()[4][0][2], 'experiments');
      assert.ok(!rows().some(r => r.label === 'Obligations'));
      assert.equal(readFileSync(target.uri.fsPath, 'utf8'), 'unmodified');
      assert.deepEqual(host.warnings, []);
    } finally {
      host.context.subscriptions.splice(0).forEach(item => item.dispose());
      rmSync(temp, { recursive: true, force: true });
    }
  });
