import { relative } from 'node:path';
import { pathToFileURL } from 'node:url';
import type { ExtensionContext } from 'vscode';
import type { Row } from '../src/rows';

export class Disposable {
  constructor(readonly dispose: () => void = () => {}) {}
  static from(...ds: Disposable[]) { return new Disposable(() => ds.forEach(d => d.dispose())); }
}
export class EventEmitter<T> {
  private listeners = new Set<(x: T) => void>();
  event = (callback: (x: T) => void) => {
    this.listeners.add(callback);
    return new Disposable(() => this.listeners.delete(callback));
  };
  fire(value: T) { this.listeners.forEach(callback => callback(value)); }
  dispose() { this.listeners.clear(); }
}
export class Uri {
  authority = '';
  constructor(readonly scheme: string, readonly fsPath: string) {}
  static file(path: string) { return new Uri('file', path); }
  static parse(value: string) {
    const url = new URL(value);
    return new Uri(url.protocol.slice(0, -1), decodeURIComponent(url.pathname));
  }
  toString() { return this.scheme === 'file' ? pathToFileURL(this.fsPath).href : this.scheme + ':' + this.fsPath; }
}
export class Range {
  coordinates: number[];
  constructor(...coordinates: number[]) { this.coordinates = coordinates; }
}
export class ThemeIcon { constructor(readonly id: string) {} }
export class RelativePattern {}
export const ViewColumn = { Active: -1, Beside: -2 };
export const TreeItemCollapsibleState = { None: 0, Collapsed: 1, Expanded: 2 };
export class TreeItem {
  command?: { command: string; arguments: number[] };
  constructor(readonly label: string) {}
}

const commandsByName = new Map<string, (...args: unknown[]) => unknown>();
export const commands = {
  registerCommand(name: string, action: (...args: unknown[]) => unknown) {
    commandsByName.set(name, action);
    return new Disposable(() => commandsByName.delete(name));
  },
  async executeCommand(name: string, ...args: unknown[]) {
    if (name === 'plumb.study.focus' || name === 'setContext') return;
    const fn = commandsByName.get(name);
    if (!fn) throw new Error('Unregistered command ' + name);
    return fn(...args);
  },
};

export function document(path: string) {
  return { uri: Uri.file(path), version: 1, languageId: 'plumb', isDirty: false, isClosed: false };
}
type Doc = ReturnType<typeof document>;
type Provider = { getChildren(row?: Row): Row[]; getTreeItem(row: Row): TreeItem };
const unused = () => new Disposable();

export const host = {
  root: '', executable: '', enabled: true,
  tree: undefined as Provider | undefined,
  details: () => '',
  shown: [] as { selection?: Range }[],
  warnings: [] as string[],
  editor: new EventEmitter<{ document: Doc }>(),
  disk: new EventEmitter<Uri>(),
  edit: new EventEmitter<{ document: Doc; contentChanges: unknown[] }>(),
  save: new EventEmitter<Doc>(),
  trusted: new EventEmitter<void>(),
  config: new EventEmitter<{ affectsConfiguration: () => boolean }>(),
  pick: async (items: unknown[]) => items[0],
  context: { subscriptions: [] } as unknown as ExtensionContext,
};

export const workspace = {
  isTrusted: true, textDocuments: [] as Doc[], workspaceFolders: [{}],
  getWorkspaceFolder: () => ({ uri: Uri.file(host.root) }),
  getConfiguration: () => ({ get: (name: string) => name === 'enable' ? host.enabled : host.executable }),
  asRelativePath: (uri: Uri) => relative(host.root, uri.fsPath),
  registerTextDocumentContentProvider: (_scheme: string, provider: { provideTextDocumentContent(): string }) => {
    host.details = provider.provideTextDocumentContent;
    return new Disposable();
  },
  onDidChangeConfiguration: host.config.event,
  onDidGrantWorkspaceTrust: host.trusted.event,
  onDidChangeWorkspaceFolders: unused,
  onDidCloseTextDocument: unused,
  onDidChangeTextDocument: host.edit.event,
  onDidSaveTextDocument: host.save.event,
  createFileSystemWatcher: () => ({
    dispose() {}, onDidChange: host.disk.event, onDidCreate: unused, onDidDelete: unused,
  }),
};

export const window = {
  activeTextEditor: undefined as { document: Doc } | undefined,
  createTreeView: (_name: string, options: { treeDataProvider: Provider }) => {
    host.tree = options.treeDataProvider;
    return { visible: true, reveal: async () => {}, dispose() {} };
  },
  onDidChangeActiveTextEditor: host.editor.event,
  showTextDocument: async (_doc: unknown, options: { selection?: Range }) => host.shown.push(options),
  showWarningMessage: (message: string) => host.warnings.push(message),
  showQuickPick: (items: unknown[]) => host.pick(items),
};
