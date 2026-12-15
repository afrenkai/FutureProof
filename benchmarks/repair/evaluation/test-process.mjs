import assert from 'node:assert/strict';
import { mkdtemp, readFile, writeFile } from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { measuredProcess } from './process.mjs';

test('subprocesses record CPU use and preserve failures and timeout outcomes', async () => {
  const directory = await mkdtemp(path.join(os.tmpdir(), 'futureproof-process-'));
  const success = await measuredProcess(process.execPath, ['-e', 'console.log("checked")'], {
    cwd: directory, resourcePath: path.join(directory, 'success.resources'), timeoutMs: 3000,
  });
  assert.equal(success.exitCode, 0);
  assert.equal(success.stdout.trim(), 'checked');
  assert(success.userSeconds >= 0 && success.systemSeconds >= 0 && success.peakRssKiB > 0);
  const failure = await measuredProcess(process.execPath, ['-e', 'process.exit(7)'], {
    cwd: directory, resourcePath: path.join(directory, 'failure.resources'), timeoutMs: 3000,
  });
  assert.equal(failure.exitCode, 7);
  const timeout = await measuredProcess(process.execPath, ['-e', 'setInterval(() => {}, 1000)'], {
    cwd: directory, resourcePath: path.join(directory, 'timeout.resources'), timeoutMs: 100,
  });
  assert.equal(timeout.timedOut, true);
  assert.notEqual(timeout.exitCode, 0);
});

test('independent checks execute concurrently in separate processes', async () => {
  const directory = await mkdtemp(path.join(os.tmpdir(), 'futureproof-concurrent-'));
  const worker = path.join(directory, 'worker.mjs');
  await writeFile(worker, "import {writeFile,access} from 'node:fs/promises';\nconst [own,peer]=process.argv.slice(2);\nawait writeFile(own, String(process.pid));\nwhile (true) { try { await access(peer); break; } catch { await new Promise(resolve=>setTimeout(resolve,10)); } }\n");
  const firstPath = path.join(directory, 'first');
  const secondPath = path.join(directory, 'second');
  const results = await Promise.all([
    measuredProcess(process.execPath, [worker, firstPath, secondPath], { cwd: directory, resourcePath: path.join(directory, 'first.resources'), timeoutMs: 5000 }),
    measuredProcess(process.execPath, [worker, secondPath, firstPath], { cwd: directory, resourcePath: path.join(directory, 'second.resources'), timeoutMs: 5000 }),
  ]);
  assert(results.every(result => result.exitCode === 0 && !result.timedOut));
  assert.notEqual(await readFile(firstPath, 'utf8'), await readFile(secondPath, 'utf8'));
});
