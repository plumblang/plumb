#!/usr/bin/env node
const { execFileSync, spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const release = require('./release.json');
const isSha256 = value => /^[a-f0-9]{64}$/.test(value);

function verifyBinary(binary, expected) {
  if (!fs.lstatSync(binary).isFile() || createHash('sha256').update(fs.readFileSync(binary)).digest('hex') !== expected) {
    throw new Error(`SHA-256 verification failed for ${binary}`);
  }
}

async function installBinary() {
  const asset = release.assets[`${process.platform}-${process.arch}`];
  if (!asset || !isSha256(asset.sha256) || !isSha256(asset.binarySha256)) {
    throw new Error(`No verified release binary for ${process.platform}-${process.arch}`);
  }
  const windows = process.platform === 'win32';
  const binaryName = windows ? 'plumb.exe' : 'plumb';
  const cache = path.join(windows ? process.env.LOCALAPPDATA || os.homedir()
    : process.env.XDG_CACHE_HOME || path.join(os.homedir(), '.cache'), 'plumb-lang');
  const destination = path.join(cache, asset.sha256);
  const binary = path.join(destination, binaryName);
  if (fs.existsSync(binary)) {
    verifyBinary(binary, asset.binarySha256);
    return binary;
  }

  fs.mkdirSync(cache, { recursive: true });
  const scratch = fs.mkdtempSync(path.join(cache, 'download-'));
  try {
    const response = await fetch(`${release.url}/${asset.archive}`, {
      signal: AbortSignal.timeout(120_000),
    });
    if (!response.ok) throw new Error(`Download of ${asset.archive} failed (HTTP ${response.status})`);
    const archive = Buffer.from(await response.arrayBuffer());
    if (createHash('sha256').update(archive).digest('hex') !== asset.sha256) {
      throw new Error(`SHA-256 checksum mismatch for ${asset.archive}`);
    }

    const downloaded = path.join(scratch, asset.archive);
    const extracted = path.join(scratch, 'binary');
    fs.writeFileSync(downloaded, archive);
    fs.mkdirSync(extracted);
    const member = windows ? binaryName : `${asset.archive.slice(0, -'.tar.xz'.length)}/${binaryName}`;
    const tarArgs = ['-xf', downloaded, '-C', extracted];
    let tar = 'tar';
    if (windows) {
      tar = 'tar.exe';
      if (process.env.SystemRoot) {
        const systemTar = path.join(process.env.SystemRoot, 'System32', 'tar.exe');
        if (fs.existsSync(systemTar)) tar = systemTar;
      }
    } else {
      tarArgs.push('--strip-components=1');
    }
    execFileSync(tar, [...tarArgs, member], { stdio: 'inherit' });
    const executable = path.join(extracted, binaryName);
    verifyBinary(executable, asset.binarySha256);
    if (!windows) fs.chmodSync(executable, 0o755);
    try {
      fs.renameSync(extracted, destination);
    } catch (error) {
      if (!['EEXIST', 'ENOTEMPTY', 'EPERM'].includes(error.code) || !fs.existsSync(binary)) throw error;
      verifyBinary(binary, asset.binarySha256);
    }
    return binary;
  } finally {
    fs.rmSync(scratch, { recursive: true, force: true });
  }
}

async function main() {
  const binary = await installBinary();
  const result = spawnSync(binary, process.argv.slice(2), { stdio: 'inherit' });
  if (result.error) throw result.error;
  if (result.signal) process.kill(process.pid, result.signal);
  process.exitCode = result.status ?? 1;
}

main().catch(error => {
  console.error(`plumb: ${error.message}`);
  process.exitCode = 1;
});
