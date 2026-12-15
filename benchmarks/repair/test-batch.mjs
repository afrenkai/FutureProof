import assert from 'node:assert/strict';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const [project, outputDirectory] = process.argv.slice(2);
if (!project || !outputDirectory) throw new Error('Expected project and test output directory');
await mkdir(outputDirectory, { recursive: true });
const directory = path.join(project, 'benchmarks/repair');
const prefix = 'module\npublic import FutureProof\n@[expose] public section\nopen FutureProof\nproof_theorem repairedCase(value : nat) returns(value + 0 equals value) {\nreturn derive { ';
const suffix = ' };\n}\n';
const cases = ['success', 'retry', 'failed', 'missing'].map(id => ({ id, prefix, suffix, broken: 'assumption', diagnostics: '' }));
const casePath = path.join(outputDirectory, 'cases.jsonl');
await writeFile(casePath, cases.map(entry => JSON.stringify(entry)).join('\n') + '\n');
const generator = path.join(outputDirectory, 'fixture-generator.mjs');
await writeFile(generator, [
  "import { readFile, writeFile } from 'node:fs/promises';",
  "const options = process.argv.slice(2);",
  "const cases = (await readFile(options[options.indexOf('--cases') + 1], 'utf8')).trim().split('\\n').map(JSON.parse);",
  "const candidates = cases.filter(entry => entry.id !== 'missing').map(entry => ({id:entry.id, replacement:entry.id === 'failed' ? 'assumption' : entry.id === 'retry' && !entry.diagnostics ? 'simplify [' : 'reflexive'}));",
  "await writeFile(options[options.indexOf('--output') + 1], candidates.map(entry => JSON.stringify(entry)).join('\\n') + (candidates.length ? '\\n' : ''));",
].join('\n') + '\n');
const runDirectory = path.join(outputDirectory, 'run');
const execution = spawnSync(process.execPath, [path.join(directory, 'batch.mjs'), project, casePath, runDirectory,
  '--origin', 'fixture', '--batch-size', '2', '--rounds', '2', '--workers', '2', '--', process.execPath, generator], {
  cwd: project, encoding: 'utf8', timeout: 510000, maxBuffer: 4 * 1024 * 1024,
});
if (execution.error) throw execution.error;
assert.equal(execution.status, 0, execution.stdout + execution.stderr);
const summary = JSON.parse(await readFile(path.join(runDirectory, 'summary.json'), 'utf8'));
assert.equal(summary.origin, 'fixture');
assert.equal(summary.total, 4);
assert.equal(summary.passed, 2);
assert.equal(summary.candidateCount, 5);
assert.equal(summary.checkedCaseAttempts, 7);
assert.equal(summary.generationBatches, 4);
assert.equal(summary.rounds, 2);
assert.equal(summary.syntaxFailures, 1);
assert.equal(summary.completeDeclarationRate, 0.5);
assert.equal(summary.timeouts, 0);
assert(summary.checkingCpuSeconds > 0 && summary.generationCpuSeconds >= 0);
async function entries(filename) {
  return (await readFile(filename, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
}
const first = await entries(path.join(runDirectory, 'round-0/checked/checked.jsonl'));
assert.deepEqual(first.map(entry => entry.outcome), ['passed', 'syntax_error', 'verification_error', 'missing']);
const second = await entries(path.join(runDirectory, 'round-1/cases.jsonl'));
assert.deepEqual(second.map(entry => entry.id), ['retry', 'failed', 'missing']);
assert(second.every(entry => entry.prefix === prefix && entry.suffix === suffix));
assert(JSON.parse(second.find(entry => entry.id === 'retry').diagnostics).some(diagnostic => diagnostic.code.startsWith('dsl.')));
const feedback = await entries(path.join(runDirectory, 'feedback.jsonl'));
assert.deepEqual(feedback.map(entry => entry.id), ['failed', 'missing']);
assert(JSON.parse(feedback.find(entry => entry.id === 'failed').diagnostics).some(diagnostic => diagnostic.code === 'dsl.missing_evidence'));
const final = await entries(path.join(runDirectory, 'checked.jsonl'));
assert.deepEqual(final.map(entry => entry.passed), [true, true, false, false]);
assert(final.every(entry => entry.origin === 'fixture'));
console.log(JSON.stringify(summary));
