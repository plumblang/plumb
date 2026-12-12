import { lstat, realpath, stat } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import {
  commands, Disposable, EventEmitter, ExtensionContext, Range, RelativePattern, TextDocument, ThemeIcon, TreeItem,
  TreeItemCollapsibleState, Uri, ViewColumn, window, workspace,
} from 'vscode';
import { perform, Prompts, RequestAction } from './actions';
import { runner, Run, SourceLocation } from './cli';
import { Action, Row, Tool, detailText, tools } from './rows';
import { Access, blocked, inside, publishedHoles, sourceFile, Study, utf16Column } from './study';
import { planDetails, render, searchItems } from './view';

const detailsUri = Uri.parse('plumb-study:/Plumb details.txt');
const cleared = 'Select a row in the Plumb view to inspect its details.';

function folder(doc: TextDocument): string {
  return workspace.getWorkspaceFolder(doc.uri)?.uri.fsPath ?? dirname(doc.uri.fsPath);
}

function local(uri: Uri): boolean {
  return uri.scheme === 'file' && !uri.authority &&
    (!workspace.workspaceFolders?.length || workspace.getWorkspaceFolder(uri)?.uri.scheme === 'file');
}

export class StudyPanel {
  private readonly study = new Study();
  private readonly change = new EventEmitter<void>();
  private readonly documentChange = new EventEmitter<Uri>();
  private readonly diagnostics = new Map<string, NonNullable<ReturnType<typeof publishedHoles>>>();
  private readonly actions = new Map<number, Action>();
  private serial = 0;
  private shortcuts = new WeakMap<Row, RequestAction>();
  private busyContext = false;
  private disposed = false;
  private details = cleared;
  private target?: TextDocument;
  private watch?: Disposable;
  private roots: Row[] = [];
  private readonly view = window.createTreeView<Row>('plumb.study', {
    showCollapseAll: true,
    treeDataProvider: {
      onDidChangeTreeData: this.change.event,
      getChildren: row => !row ? this.roots : typeof row.children === 'function' ? row.children() : row.children ?? [],
      getParent: () => undefined, // Reveals always target a root row.
      getTreeItem: row => this.item(row),
    },
  });

  constructor(context: ExtensionContext) {
    const focus = () => commands.executeCommand('plumb.study.focus');
    context.subscriptions.push(
      this.view, this.change, this.documentChange,
      workspace.registerTextDocumentContentProvider(detailsUri.scheme, {
        onDidChange: this.documentChange.event,
        provideTextDocumentContent: () => this.details,
      }),
      commands.registerCommand('plumb.openStudy', focus),
      commands.registerCommand('plumb.cancelStudy', () => this.cancel()),
      ...['plumb.explainFinding', 'plumb.traceNode'].map(id => commands.registerCommand(id, (row: Row) => {
        const action = this.shortcuts.get(row);
        if (action) return this.dispatch(action);
      })),
      commands.registerCommand('plumb.studyAction', (id: number) => {
        const action = this.actions.get(id);
        if (action) return this.dispatch(action);
      }),
      ...Object.keys(tools).map(tool => commands.registerCommand('plumb.' + tool, async () => {
        const doc = this.target;
        await focus();
        if (doc === this.target) await this.dispatch({ type: 'run', tool: tool as Tool });
      })),
      window.onDidChangeActiveTextEditor(editor => this.follow(editor?.document)),
      workspace.onDidCloseTextDocument(doc => {
        this.diagnostics.delete(doc.uri.toString());
        if (doc === this.target) this.attach(undefined);
        else if (doc.uri.scheme === 'file' && this.target && inside(folder(this.target), doc.uri.fsPath)) this.refresh();
      }),
      workspace.onDidChangeTextDocument(event => {
        if (!event.contentChanges.length) return;
        if (event.document.languageId === 'plumb') this.diagnostics.clear();
        this.inputChanged(event.document.uri);
      }),
      workspace.onDidSaveTextDocument(doc => this.inputChanged(doc.uri)),
      workspace.onDidGrantWorkspaceTrust(() => this.attach(this.target)),
      workspace.onDidChangeWorkspaceFolders(() => this.attach(this.target)),
      workspace.onDidChangeConfiguration(event => {
        if (event.affectsConfiguration('plumb.enable') || event.affectsConfiguration('plumb.path')) this.attach(this.target);
      }),
      new Disposable(() => this.dispose()),
    );
    this.attach(undefined);
    this.follow(window.activeTextEditor?.document);
  }

  dispose(): void {
    if (this.disposed) return;
    this.disposed = true;
    this.study.invalidate();
    this.watch?.dispose();
    this.actions.clear();
  }

  clearDiagnostics(): void {
    this.diagnostics.clear();
    this.refresh();
  }

  onMessage(message: unknown): void {
    if (this.disposed) return;
    const update = publishedHoles(message);
    if (!update) return;
    const uri = Uri.parse(update.uri).toString();
    const document = workspace.textDocuments.find(doc => doc.uri.toString() === uri);
    if (!document || document.version !== update.version) return;
    const previous = this.diagnostics.get(uri);
    this.diagnostics.set(uri, update);
    if (document === this.target && (previous?.holes.length || update.holes.length)) this.refresh();
  }

  private follow(doc?: TextDocument): void {
    if (doc && doc.languageId === 'plumb' && doc !== this.target) this.attach(doc);
  }

  private attach(doc?: TextDocument): void {
    this.watch?.dispose();
    this.watch = undefined;
    this.target = doc;
    this.study.experiment = undefined;
    this.study.invalidate();
    this.clearDetails();
    this.refresh();
  }

  private watchInputs(doc: TextDocument): void {
    if (this.watch) return;
    const watcher = workspace.createFileSystemWatcher(new RelativePattern(folder(doc), '**/*'));
    const changed = (uri: Uri) => {
      if (this.study.busy || this.study.result || this.study.experiment) this.inputChanged(uri);
    };
    this.watch = Disposable.from(watcher, watcher.onDidCreate(changed), watcher.onDidChange(changed), watcher.onDidDelete(changed));
  }

  private inputChanged(uri: Uri): void {
    const doc = this.target;
    if (!doc || uri.scheme !== 'file' || !inside(folder(doc), uri.fsPath)) return;
    if (uri.fsPath === doc.uri.fsPath) this.study.experiment = undefined;
    const active = this.study.result || this.study.busy;
    this.study.invalidate(active ? 'Inputs changed. Check the saved study again.' : undefined);
    this.clearDetails();
    this.refresh();
  }

  private access(): Access {
    const doc = this.target;
    const root = doc && folder(doc);
    const dirty = root && workspace.textDocuments.find(d => d.uri.scheme === 'file' && d.isDirty && inside(root, d.uri.fsPath));
    return {
      enabled: workspace.getConfiguration('plumb').get<boolean>('enable', true),
      trusted: workspace.isTrusted,
      local: !!doc && local(doc.uri) && doc.uri.fsPath.endsWith('.plumb') && !doc.isClosed,
      dirty: dirty ? workspace.asRelativePath(dirty.uri, true) : undefined,
    };
  }

  private refresh(reveal = false): void {
    if (this.disposed) return;
    const doc = this.target;
    this.view.description = doc && workspace.asRelativePath(doc.uri, true);
    const live = doc && this.diagnostics.get(doc.uri.toString());
    const holes = live && live.version === doc?.version ? live.holes : undefined;
    this.actions.clear();
    this.shortcuts = new WeakMap();
    if (this.busyContext !== !!this.study.busy) {
      this.busyContext = !!this.study.busy;
      void commands.executeCommand('setContext', 'plumb.studyBusy', this.busyContext);
    }
    try {
      this.roots = render(this.study, this.access(), holes);
    } catch (error) {
      this.study.invalidate(`Cannot display this Plumb response. ${error}`);
      this.roots = render(this.study, this.access());
    }
    this.change.fire();
    if (reveal && this.view.visible && this.roots.length) {
      void this.view.reveal(this.roots[0], { select: false, focus: false }).then(undefined, () => undefined);
    }
  }

  private item(row: Row): TreeItem {
    const state = TreeItemCollapsibleState;
    const branch = row.children && (!Array.isArray(row.children) || row.children.length);
    const label = row.label.replace(/[\r\n\t]+/g, ' ');
    const item = new TreeItem(label, branch ? row.expanded ? state.Expanded : state.Collapsed : state.None);
    item.description = row.description?.replace(/[\r\n\t]+/g, ' ');
    item.tooltip = row.tooltip ?? [row.label, row.description].filter(Boolean).join('\n');
    if (row.icon) item.iconPath = new ThemeIcon(row.icon);
    if (row.action?.type === 'jump') {
      const { id, kind } = row.action.focus;
      const result = this.study.result;
      if (kind === 'obligation' && result?.kind === 'evidence' && result.requirements.obligations[id]?.disposition) {
        item.contextValue = 'plumbFinding';
        this.shortcuts.set(row, { type: 'why', id });
      } else if (kind === 'node') {
        item.contextValue = 'plumbNode';
        this.shortcuts.set(row, { type: 'run', tool: 'impact', symbol: id });
      }
    }
    if (row.action) {
      const id = ++this.serial;
      this.actions.set(id, row.action);
      item.command = { command: 'plumb.studyAction', title: label, arguments: [id] };
    }
    return item;
  }

  private clearDetails(): void {
    if (this.details === cleared) return;
    this.details = cleared;
    this.documentChange.fire(detailsUri);
  }

  private cancel(): void {
    if (!this.study.busy) return;
    this.study.invalidate('Cancelled.');
    this.refresh();
  }

  private async dispatch(action: Action): Promise<void> {
    try {
      if (action.type === 'cancel') return this.cancel();
      if (action.type === 'settings') {
        await commands.executeCommand('workbench.action.openSettings', 'plumb.enable');
        return;
      }
      const doc = this.target;
      const access = this.access();
      if (!access.trusted || !access.enabled || !access.local || !doc) {
        this.refresh();
        return;
      }
      if (action.type === 'hole') {
        const { start, end } = action.range;
        await window.showTextDocument(doc, { selection: new Range(start.line, start.character, end.line, end.character) });
        return;
      }
      if (action.type === 'details') {
        this.details = detailText(action);
        this.documentChange.fire(detailsUri);
        await window.showTextDocument(detailsUri, {
          viewColumn: ViewColumn.Beside, preserveFocus: true, preview: true, selection: new Range(0, 0, 0, 0),
        });
        return;
      }
      if (blocked(access)) {
        this.refresh();
        return;
      }
      switch (action.type) {
        case 'run':
        case 'why': await this.execute(doc, action); break;
        case 'source': await this.source(doc, action.location); break;
        case 'jump': this.study.history.push(action.focus); this.refresh(true); break;
        case 'back': this.study.history.pop(); this.refresh(true); break;
        case 'find': {
          const result = this.study.result;
          if (!result) return;
          const item = await window.showQuickPick(searchItems(result), {
            title: result.kind === 'graph' ? 'Find graph node' : 'Find an obligation or required role',
            matchOnDescription: true, matchOnDetail: true,
          });
          if (item && this.study.result === result) {
            this.study.history.push(item.focus);
            this.refresh(true);
          }
          break;
        }
      }
    } catch (error) {
      void window.showWarningMessage(error instanceof Error ? error.message : String(error));
    }
  }

  private async source(doc: TextDocument, loc: SourceLocation): Promise<void> {
    const result = this.study.result;
    if (result?.kind !== 'graph') return;
    const root = folder(doc);
    const path = sourceFile(root, doc.uri.fsPath, result.report.entry, loc.file);
    if (!path || !await inRoot(root, path)) {
      throw new Error(`${loc.file} is not available in this workspace. Embedded sources can be inspected in the graph.`);
    }
    const source = await workspace.openTextDocument(Uri.file(path));
    if (this.study.result !== result || blocked(this.access())) return;
    const column = (line: number, col: number) => utf16Column(source.lineAt(line - 1).text, col);
    const selection = new Range(loc.line - 1, column(loc.line, loc.column), loc.end_line - 1, column(loc.end_line, loc.end_column));
    await window.showTextDocument(source, { selection, preserveFocus: source !== doc,
      viewColumn: source === doc ? ViewColumn.Active : ViewColumn.Beside });
  }

  private async execute(doc: TextDocument, action: RequestAction): Promise<void> {
    this.watchInputs(doc);
    const previous = this.study.result;
    const signal = this.study.begin(action.type === 'why' ? 'Explaining finding' : tools[action.tool]);
    this.clearDetails();
    this.refresh(true);
    const root = folder(doc);
    const version = doc.version;
    const assertReady = () => {
      if (signal.aborted || this.target !== doc || doc.version !== version) throw new Error('Cancelled.');
      const issue = blocked(this.access());
      if (issue) throw new Error(issue);
    };
    const executable = workspace.getConfiguration('plumb').get<string>('path', 'plumb');
    const run: Run = async request => {
      assertReady();
      if (!await inRoot(root, doc.uri.fsPath)) throw new Error('Open a saved study inside the local workspace.');
      const lock = request.op === 'diff' ? undefined : await lockRoot(root, doc.uri.fsPath);
      const cwd = 'scope' in request && lock ? lock : root;
      assertReady();
      const response = await runner(executable, cwd, signal)(request);
      assertReady();
      return response;
    };
    try {
      const outcome = await perform(action, doc.uri.fsPath, this.study, previous, signal, run,
        this.prompts(root, assertReady));
      assertReady();
      this.study.finish(signal, outcome.result, outcome.notice);
    } catch (error) {
      if (signal.aborted) return;
      this.study.finish(signal, undefined, error instanceof Error ? error.message : String(error));
    }
    this.refresh(true);
  }

  private prompts(root: string, assertReady: () => void): Prompts {
    return {
      experiment: async plans => {
        const pick = await window.showQuickPick(plans.map(plan => ({
          label: plan.name, description: `${plan.theory} · ${plan.scope}`, detail: planDetails(plan), plan,
        })), { title: 'Select a named experiment', matchOnDescription: true, matchOnDetail: true });
        assertReady();
        return pick?.plan;
      },
      text: async kind => {
        const editor = window.activeTextEditor;
        const word = editor && editor.document === this.target && kind === 'symbol'
          ? editor.document.getWordRangeAtPosition(editor.selection.active, /[\p{L}\p{N}_.]+/u)
          : undefined;
        const text = await window.showInputBox(kind === 'scope'
          ? { title: 'Inspect a frozen scope without a candidate', placeHolder: 'std.gravity.cassini', value: this.study.experiment?.scope }
          : { title: 'Trace possible impact across all experiments', placeHolder: 'Symbol, qualified member or graph ID',
              value: word && editor?.document.getText(word) });
        assertReady();
        return text?.trim();
      },
      input: async title => {
        const files = await window.showOpenDialog({ title, defaultUri: Uri.file(root), canSelectMany: false,
          canSelectFiles: true, canSelectFolders: false, filters: { JSON: ['json'] } });
        assertReady();
        const uri = files?.[0];
        if (!uri) return;
        if (!local(uri) || !await inRoot(root, uri.fsPath)) throw new Error('Select a local JSON file inside the study workspace.');
        assertReady();
        return uri.fsPath;
      },
      replayInputs: async () => {
        const choices = [
          { label: 'Use recorded inputs', mode: 'recorded' },
          { label: 'Supply original --witness', mode: 'witness' },
          { label: 'Supply original --fix', mode: 'fix' },
          { label: 'Supply both external files', mode: 'both' },
        ] as const;
        const pick = await window.showQuickPick(choices, { title: `Replay ${basename(this.target!.uri.fsPath)} offline`,
          placeHolder: 'Replay uses the experiment recorded in the receipt.' });
        assertReady();
        return pick?.mode;
      },
    };
  }
}

async function inRoot(root: string, path: string): Promise<boolean> {
  if (!inside(root, path)) return false;
  try {
    return inside(await realpath(root), await realpath(path)) && (await stat(path)).isFile();
  } catch {
    return false;
  }
}

// Plumb discovers imports relative to the closest ancestor lock. All such inputs need to be watched.
async function lockRoot(root: string, file: string): Promise<string | undefined> {
  const localRoot = await realpath(root);
  let dir = dirname(await realpath(file));
  for (;;) {
    const lock = join(dir, 'plumb.lock');
    const exists = await lstat(lock).catch(error => {
      if (error.code !== 'ENOENT') throw error;
      return undefined;
    });
    if (exists) {
      if (!inside(localRoot, dir)) throw new Error('Open the folder containing ' + lock + ' to include all study inputs.');
      return dir;
    }
    const parent = dirname(dir);
    if (parent === dir) return;
    dir = parent;
  }
}
