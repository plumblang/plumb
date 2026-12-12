import { Disposition, SourceLocation } from './cli';
import { Focus, Hole } from './study';

export const tools = {
  selectExperiment: 'Select Experiment',
  checkStudy: 'Check Saved Study',
  scopeRequirements: 'Inspect Frozen Scope',
  expandStudy: 'Expand Theories and Quantities',
  impact: 'Trace Possible Impact',
  diffReceipts: 'Compare Receipt Changes',
  replayReceipt: 'Replay Receipt Offline',
};

export type Tool = keyof typeof tools;
export type Action =
  | { type: 'run'; tool: Tool; symbol?: string }
  | { type: 'why'; id: string }
  | { type: 'jump'; focus: Focus }
  | { type: 'back' | 'find' | 'cancel' | 'settings' }
  | { type: 'hole'; range: Hole['range'] }
  | { type: 'source'; location: SourceLocation }
  | { type: 'details'; value: unknown; title?: string; description?: string };

export interface Row {
  label: string;
  description?: string;
  tooltip?: string;
  icon?: string;
  action?: Action;
  expanded?: boolean;
  children?: Row[] | (() => Row[]);
}

export function link(label: string, icon: string, action: Action, description?: string, tooltip?: string): Row {
  return { label, icon, action, description, tooltip };
}

export function details(label: string, value: unknown, description?: string, icon = 'open-preview'): Row {
  return link(label, icon, { type: 'details', value, title: label, description }, description);
}

export function group(label: string, icon: string, children: Row[], expanded = false): Row {
  return { label, icon, children, description: String(children.length), expanded };
}

export function words(name: string): string {
  return name.replace(/_/g, ' ');
}

export function state(d?: Disposition | null): string {
  if (!d) return 'declared';
  return words(d.outcome?.outcome ?? d.disposition) + (d.reason ? ' · ' + words(d.reason) : '');
}

export function symbol(d?: Disposition | null): string {
  switch (d?.outcome?.outcome ?? d?.disposition) {
    case 'blocked': return 'circle-slash';
    case 'conflict': return 'error';
    case 'unresolved':
    case 'unassessed': return 'question';
    default: return 'circle-outline';
  }
}

export function detailText(action: Extract<Action, { type: 'details' }>): string {
  const { title, description, value } = action;
  const heading = [title, description].filter(Boolean).join('\n');
  if (typeof value === 'string' && (value === title || value === description)) return heading;
  const body = typeof value === 'string' ? value : JSON.stringify(value, null, 2);
  return [heading, body].filter(Boolean).join('\n\n');
}
