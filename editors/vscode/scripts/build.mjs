import { chmod, copyFile, readdir, readFile, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { dirname, join } from 'node:path';
import { build } from 'esbuild';

const { metafile } = await build({
  entryPoints: ['src/extension.ts'],
  outfile: 'dist/extension.js',
  bundle: true,
  platform: 'node',
  target: 'node16',
  external: ['vscode'],
  minify: true,
  legalComments: 'eof',
  metafile: true,
  logLevel: 'info',
});

// The client resolves this script alongside the bundle if a server will not exit.
const require = createRequire(import.meta.url);
const clientDirectory = dirname(require.resolve('vscode-languageclient/package.json'));
await copyFile(join(clientDirectory, 'lib/node/terminateProcess.sh'), 'dist/terminateProcess.sh');
await chmod('dist/terminateProcess.sh', 0o755);

const packageDirectories = new Set();
for (const input of Object.keys(metafile.inputs)) {
  const match = input.match(/^(.*node_modules\/(?:@[^/]+\/)?[^/]+)\//);
  if (match) packageDirectories.add(match[1]);
}
const licenses = [];
for (const directory of [...packageDirectories].sort()) {
  const { name, version } = JSON.parse(await readFile(join(directory, 'package.json'), 'utf8'));
  const license = (await readdir(directory)).find(file => /^license(?:\.|$)/i.test(file));
  if (!license) throw new Error(`Missing license for ${name}`);
  licenses.push(`${name} ${version}\n\n${(await readFile(join(directory, license), 'utf8')).trim()}`);
}
await writeFile('dist/ThirdPartyNotices.txt', `${licenses.join('\n\n')}\n`);
