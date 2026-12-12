import { Experiment, Run } from './cli';
import { Action } from './rows';
import { Result, Study, check, explain, samePlan } from './study';

export interface Prompts {
  experiment(plans: Experiment[]): Promise<Experiment | undefined>;
  text(kind: 'scope' | 'symbol'): Promise<string | undefined>;
  input(title: string): Promise<string | undefined>;
  replayInputs(): Promise<'recorded' | 'witness' | 'fix' | 'both' | undefined>;
}

export type RequestAction = Extract<Action, { type: 'run' | 'why' }>;

export async function perform(
  action: RequestAction, file: string, study: Study, previous: Result | undefined, signal: AbortSignal,
  run: Run, prompts: Prompts,
): Promise<{ result?: Result; notice?: string }> {
  if (action.type === 'why') {
    if (previous?.kind !== 'evidence') throw new Error('Check the saved study before asking why.');
    return { result: await explain(run, file, previous, action.id) };
  }
  switch (action.tool) {
    case 'selectExperiment':
    case 'checkStudy': {
      const plans = await run({ op: 'experiments', file });
      let selected = samePlan(plans, study.experiment);
      if (plans.length && (!selected || action.tool === 'selectExperiment')) {
        selected = await prompts.experiment(plans);
        if (!selected) return { result: previous };
      }
      study.select(signal, selected);
      if (action.tool === 'selectExperiment') {
        return { notice: selected ? 'Experiment selected. Check when ready.' : 'No named experiments. Check the file directly.' };
      }
      return { result: await check(run, file, selected?.name) };
    }
    case 'scopeRequirements': {
      const scope = await prompts.text('scope');
      if (!scope) return { result: previous };
      const requirements = await run({ op: 'requirements', scope });
      if (requirements.coverage || requirements.scope_id !== scope) throw new Error('Unexpected scope response.');
      return { result: { kind: 'evidence', requirements } };
    }
    case 'expandStudy':
      return { result: { kind: 'graph', report: await run({ op: 'expand', file }) } };
    case 'impact': {
      const symbol = action.symbol ?? await prompts.text('symbol');
      if (!symbol) return { result: previous };
      return { result: { kind: 'graph', report: await run({ op: 'impact', file, symbol }) } };
    }
    case 'diffReceipts': {
      const old = await prompts.input('Select earlier receipt');
      if (!old) return { result: previous };
      const next = await prompts.input('Select later receipt');
      if (!next) return { result: previous };
      return { result: { kind: 'diff', old, next, report: await run({ op: 'diff', old, next }) } };
    }
    case 'replayReceipt': {
      const receipt = await prompts.input('Select a locked receipt to replay against this file');
      if (!receipt) return { result: previous };
      const mode = await prompts.replayInputs();
      if (!mode) return { result: previous };
      const witness = mode === 'witness' || mode === 'both' ? await prompts.input('Select original witness') : undefined;
      if ((mode === 'witness' || mode === 'both') && !witness) return { result: previous };
      const fix = mode === 'fix' || mode === 'both' ? await prompts.input('Select original fixed coordinates') : undefined;
      if ((mode === 'fix' || mode === 'both') && !fix) return { result: previous };
      const report = await run({ op: 'replay', receipt, file, witness, fix });
      return { result: { kind: 'replay', report, receipt } };
    }
  }
}
