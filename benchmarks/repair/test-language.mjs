import assert from 'node:assert/strict';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const [projectInput, outputInput] = process.argv.slice(2);
if (!projectInput || !outputInput) throw new Error('Expected project and output directory');
const project = path.resolve(projectInput);
const outputDirectory = path.resolve(outputInput);
const directory = path.join(project, 'benchmarks/repair');
await mkdir(outputDirectory, { recursive: true });
function run(script, args) {
  const result = spawnSync(process.execPath, [path.join(directory, script), ...args], {
    cwd: project, encoding: 'utf8', timeout: 510000, maxBuffer: 8 * 1024 * 1024,
  });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stdout + result.stderr);
  process.stdout.write(result.stdout);
}
async function entries(filename) {
  return (await readFile(filename, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
}
const casePath = path.join(outputDirectory, 'cases.jsonl');
run('prepare.mjs', [project, path.join(directory, 'fixtures/ModuleHoles.lean'), casePath]);
const cases = await entries(casePath);
assert.equal(cases.length, 4);
assert(cases.every(entry => entry.prefix.includes('exports {') && entry.prefix.includes('scope ModuleRepairTasks {')));
assert(cases.every(entry => entry.prefix.includes('éπ') && !entry.prefix.includes('#proof_task_json') && !entry.suffix.includes('#proof_task_json')));
assert(cases.every(entry => entry.audit.includes('_root_.ModuleRepairTasks.')));
const repairs = new Map([
  ['genericIdentity', 'return from value;'],
  ['callbackFactory', 'return from at_levels(keptIdentity, 1);'],
  ['specializedValue', 'return from at_levels(keptIdentity, 1)(element = nat, value = value);'],
  ['positive', 'return from derive { arithmetic [keptIdentity] };'],
]);
function name(entry) { return entry.draft.name.split('.').at(-1); }
assert.deepEqual(new Set(cases.map(name)), new Set(repairs.keys()));
const candidates = cases.map(entry => ({ id: entry.id, replacement: repairs.get(name(entry)) }));
const candidatePath = path.join(outputDirectory, 'oracle.jsonl');
await writeFile(candidatePath, candidates.map(entry => JSON.stringify(entry)).join('\n') + '\n');
run('check.mjs', [project, candidatePath, path.join(outputDirectory, 'accepted'), '--cases', casePath, '--origin', 'fixture', '--workers', '2', '--expect', '4']);
const incorrect = candidates.map((candidate, index) => name(cases[index]) === 'specializedValue'
  ? { ...candidate, replacement: 'return from at_levels(Nat, 0);' } : candidate);
const incorrectPath = path.join(outputDirectory, 'incorrect.jsonl');
await writeFile(incorrectPath, incorrect.map(entry => JSON.stringify(entry)).join('\n') + '\n');
run('check.mjs', [project, incorrectPath, path.join(outputDirectory, 'incorrect'), '--cases', casePath, '--origin', 'fixture', '--workers', '2', '--expect', '3']);
const feedback = await entries(path.join(outputDirectory, 'incorrect/feedback.jsonl'));
assert.equal(feedback.length, 1);
assert(JSON.parse(feedback[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.universe_arity'));
console.log('Scoped module, configuration, generic and specialized callback repairs passed.');
