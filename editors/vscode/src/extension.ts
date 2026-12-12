import { ChildProcess, spawn } from 'node:child_process';
import { once } from 'node:events';
import { lstat } from 'node:fs/promises';
import { commands, env, ExtensionContext, OutputChannel, Uri, window, workspace } from 'vscode';
import { CloseAction, ErrorAction, LanguageClient } from 'vscode-languageclient/node';
import { offlineEnvironment } from './cli';
import { StudyPanel } from './panel';

function isMissingExecutable(error: unknown): boolean {
  if (typeof error === 'object' && error !== null && 'code' in error && error.code === 'ENOENT') {
    return true;
  }
  const message = error instanceof Error ? error.message : error;
  return typeof message === 'string' && /\bspawn .+ ENOENT$/.test(message);
}

class PlumbClient extends LanguageClient {
  private server: ChildProcess | undefined;
  private starting: Promise<void> | undefined;

  constructor(executable: string, cwd: string | undefined, output: OutputChannel, trace: OutputChannel, panel: StudyPanel) {
    super('plumb', 'Plumb', async () => {
      const server = spawn(executable, ['lsp'], { cwd, env: offlineEnvironment() });
      this.server = server;
      server.on('error', error => this.error('Plumb process error', error));
      server.on('exit', (code, signal) => {
        output.appendLine(`Plumb exited with ${signal ? `signal ${signal}` : `code ${code}`}.`);
      });
      await once(server, 'spawn');
      return server;
    }, {
      documentSelector: [{ language: 'plumb', scheme: 'file' }],
      outputChannel: output,
      traceOutputChannel: trace,
      diagnosticCollectionName: 'plumb',
      connectionOptions: {
        messageStrategy: {
          handleMessage: (message, next) => {
            panel.onMessage(message);
            return next(message);
          },
        },
      },
      errorHandler: {
        error: () => ({ action: ErrorAction.Continue, handled: true }),
        closed: async () => {
          panel.clearDiagnostics();
          this.killServer();
          // Let start() observe the rejected initialize request before the client clears its startup promise.
          await this.starting?.catch(() => undefined);
          return { action: CloseAction.DoNotRestart, handled: true };
        },
      },
      initializationFailedHandler: () => false,
    });
  }

  override error(message: string, data?: unknown): void {
    super.error(message, data, false);
  }

  override async start(): Promise<void> {
    this.starting = super.start();
    try {
      await this.starting;
    } finally {
      this.starting = undefined;
    }
  }

  override async stop(timeout?: number): Promise<void> {
    try {
      await super.stop(timeout);
    } catch (error) {
      // The client calls stop() without awaiting it after initialization fails.
      this.error('Could not stop the Plumb language server', error);
    }
  }

  killServer(): void {
    const server = this.server;
    if (server?.pid !== undefined && !server.killed && server.exitCode === null && server.signalCode === null) {
      server.kill('SIGKILL');
    }
  }

  override async dispose(timeout?: number): Promise<void> {
    try {
      await super.dispose(timeout);
    } finally {
      this.diagnostics?.dispose();
      const server = this.server;
      if (server?.pid !== undefined && server.exitCode === null && server.signalCode === null) {
        const exited = once(server, 'exit');
        this.killServer();
        await exited;
      }
    }
  }
}

let shutdown: (() => Promise<void>) | undefined;

export function activate(context: ExtensionContext): void {
  const output = window.createOutputChannel('Plumb');
  const trace = window.createOutputChannel('Plumb Trace');
  const panel = new StudyPanel(context);
  const reportedFailures = new Set<string>();
  let client: PlumbClient | undefined;
  let pending: AbortController | undefined;
  let lifecycle = Promise.resolve();
  let stopping = false;

  function logError(error: unknown): void {
    output.appendLine(`Plumb language server: ${error}`);
  }

  async function stop(): Promise<void> {
    await client?.dispose();
    if (!stopping) panel.clearDiagnostics();
    client = undefined;
  }

  function reportStartupFailure(executable: string, error: unknown): void {
    logError(error);
    const missing = isMissingExecutable(error);
    const key = `${missing ? 'missing' : 'failed'}:${executable}`;
    if (reportedFailures.has(key)) return;
    reportedFailures.add(key);

    const message = missing
      ? 'Plumb executable not found. Install Plumb or set plumb.path to its location.'
      : 'Could not start plumb lsp. The installed Plumb may have exited or lack LSP support. Update Plumb or check the Plumb output channel.';
    void Promise.resolve(window.showWarningMessage(message, missing ? 'Open Settings' : 'Show Output', 'Install Plumb'))
      .then(async action => {
        if (action === 'Open Settings') {
          await commands.executeCommand('workbench.action.openSettings', 'plumb.path');
        } else if (action === 'Show Output') {
          output.show();
        } else if (action === 'Install Plumb') {
          await env.openExternal(Uri.parse('https://plumb-lang.sh'));
        }
      }).catch(logError);
  }

  async function start(signal: AbortSignal): Promise<void> {
    const config = workspace.getConfiguration('plumb');
    const folders = workspace.workspaceFolders;
    if (!config.get<boolean>('enable', true) || !workspace.isTrusted ||
        (folders?.length && !folders.some(folder => folder.uri.scheme === 'file'))) {
      return;
    }

    const executable = config.get<string>('path', 'plumb');
    const root = folders?.[0]?.uri;
    const cwd = root?.scheme === 'file' && (await lstat(root.fsPath).catch(() => undefined))?.isDirectory()
      ? root.fsPath
      : undefined;
    if (signal.aborted) return;

    const next = new PlumbClient(executable, cwd, output, trace, panel);
    client = next;
    const cancel = () => next.killServer();
    signal.addEventListener('abort', cancel, { once: true });
    try {
      await next.start();
      if (!next.isRunning()) throw new Error('The LSP connection closed during startup.');
      reportedFailures.delete(`missing:${executable}`);
      reportedFailures.delete(`failed:${executable}`);
    } catch (error) {
      await stop().catch(logError);
      if (!signal.aborted) reportStartupFailure(executable, error);
    } finally {
      signal.removeEventListener('abort', cancel);
    }
  }

  function restart(): Promise<void> {
    if (stopping) return lifecycle;

    pending?.abort();
    pending = new AbortController();
    const { signal } = pending;
    lifecycle = lifecycle.then(async () => {
      if (signal.aborted) return;
      await stop();
      if (!signal.aborted) await start(signal);
    }).catch(logError);
    return lifecycle;
  }

  shutdown = () => {
    stopping = true;
    panel.dispose();
    pending?.abort();
    lifecycle = lifecycle.then(stop).catch(logError);
    return lifecycle;
  };
  context.subscriptions.push(
    output,
    trace,
    commands.registerCommand('plumb.restartServer', restart),
    workspace.onDidGrantWorkspaceTrust(restart),
    workspace.onDidChangeConfiguration(event => {
      if (event.affectsConfiguration('plumb.path') || event.affectsConfiguration('plumb.enable')) {
        void restart();
      }
    }),
  );
  void restart();
}

export async function deactivate(): Promise<void> {
  await shutdown?.();
}
