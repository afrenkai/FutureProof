import { mkdir, readFile, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { repairInputs } from './data/entries.mjs';
import { measuredProcess } from './evaluation/process.mjs';

const [projectInput, caseInput, outputInput, ...options] = process.argv.slice(2);
if (!projectInput || !caseInput || !outputInput) throw new Error('Expected project, case JSONL and output directory');
const project = path.resolve(projectInput);
const casePath = path.resolve(caseInput);
const outputDirectory = path.resolve(outputInput);
const separator = options.indexOf('--');
if (separator < 0 || separator === options.length - 1) throw new Error('Supply -- GENERATOR [ARGS]; the generator receives --cases JSONL --output JSONL');
const generator = options.slice(separator + 1);
let batchSize = 4;
let rounds = 1;
let workers = 1;
let origin;
let generationTimeoutMs = 600000;
let phaseTimeoutMs = 30000;
for (let index = 0; index < separator; index += 2) {
  const option = options[index];
  const value = options[index + 1];
  if (option === '--origin' && ['oracle', 'model', 'search', 'fixture'].includes(value)) origin = value;
  else if (!/^[1-9]\d*$/u.test(value || '')) throw new Error('Expected a positive integer after ' + option);
  else if (option === '--batch-size') batchSize = Number(value);
  else if (option === '--rounds') rounds = Number(value);
  else if (option === '--workers') workers = Number(value);
  else if (option === '--generation-timeout-ms') generationTimeoutMs = Number(value);
  else if (option === '--phase-timeout-ms') phaseTimeoutMs = Number(value);
  else throw new Error('Unknown batch option: ' + option);
}
if (!origin) throw new Error('Declare --origin oracle|model|search|fixture');
async function readEntries(filename) {
  return (await readFile(filename, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
}
async function writeEntries(filename, entries) {
  await writeFile(filename, entries.map(entry => JSON.stringify(entry)).join('\n') + (entries.length ? '\n' : ''));
}
const cases = await readEntries(casePath);
repairInputs(cases, []);
if (!cases.length) throw new Error('A repair run needs at least one case');
await mkdir(outputDirectory, { recursive: true });
const begin = performance.now();
const checker = fileURLToPath(new URL('./check.mjs', import.meta.url));
const finalResults = new Map();
const attempts = [];
const generationBatches = [];
const checks = [];
let pending = cases;
for (let round = 0; round < rounds && pending.length; round++) {
  const roundDirectory = path.join(outputDirectory, 'round-' + round);
  await mkdir(roundDirectory, { recursive: true });
  const candidates = [];
  for (let offset = 0; offset < pending.length; offset += batchSize) {
    const batch = pending.slice(offset, offset + batchSize);
    const stem = path.join(roundDirectory, 'batch-' + offset / batchSize);
    const requestPath = stem + '.cases.jsonl';
    const candidatePath = stem + '.candidates.jsonl';
    await writeEntries(requestPath, batch);
    const generation = await measuredProcess(generator[0], [...generator.slice(1), '--cases', requestPath, '--output', candidatePath], {
      cwd: path.join(project, 'benchmarks/repair'), resourcePath: stem + '.resources.json', timeoutMs: generationTimeoutMs,
    });
    await writeFile(stem + '.log', generation.stdout + generation.stderr);
    generationBatches.push({ round, ids: batch.map(entry => entry.id), ...generation });
    if (generation.exitCode !== 0 || generation.timedOut) throw new Error('Generator failed for ' + requestPath + '; see ' + stem + '.log');
    const generated = await readEntries(candidatePath);
    repairInputs(batch, generated);
    candidates.push(...generated);
  }
  const roundCases = path.join(roundDirectory, 'cases.jsonl');
  const roundCandidates = path.join(roundDirectory, 'candidates.jsonl');
  await writeEntries(roundCases, pending);
  await writeEntries(roundCandidates, candidates);
  const checkedDirectory = path.join(roundDirectory, 'checked');
  const checking = await measuredProcess(process.execPath, [checker, project, roundCandidates, checkedDirectory,
    '--cases', roundCases, '--origin', origin, '--workers', String(workers), '--timeout-ms', String(phaseTimeoutMs)], {
    cwd: project, resourcePath: path.join(roundDirectory, 'checking.resources.json'),
    timeoutMs: 30000 + pending.length * phaseTimeoutMs * 2,
  });
  await writeFile(path.join(roundDirectory, 'checking.log'), checking.stdout + checking.stderr);
  if (checking.exitCode !== 0 || checking.timedOut) throw new Error('Checker failed for round ' + round + '; see ' + roundDirectory);
  const checked = await readEntries(path.join(checkedDirectory, 'checked.jsonl'));
  for (const result of checked) {
    const attempt = { ...result, round };
    attempts.push(attempt);
    finalResults.set(result.id, attempt);
  }
  checks.push(JSON.parse(await readFile(path.join(checkedDirectory, 'summary.json'), 'utf8')));
  pending = await readEntries(path.join(checkedDirectory, 'feedback.jsonl'));
  await writeEntries(path.join(outputDirectory, 'attempts.jsonl'), attempts);
  await writeEntries(path.join(outputDirectory, 'generation.jsonl'), generationBatches);
}
const completed = cases.map(entry => finalResults.get(entry.id));
await writeEntries(path.join(outputDirectory, 'checked.jsonl'), completed);
await writeEntries(path.join(outputDirectory, 'feedback.jsonl'), pending);
const passed = completed.filter(result => result.passed).length;
const summary = {
  origin, total: cases.length, passed,
  caseSolveRate: passed / cases.length, completeDeclarationRate: passed / cases.length,
  candidateCount: attempts.reduce((total, result) => total + result.candidateCount, 0),
  checkedCaseAttempts: attempts.length, rounds: checks.length, generationBatches: generationBatches.length,
  syntaxFailures: checks.reduce((total, check) => total + check.syntaxFailures, 0),
  timeouts: checks.reduce((total, check) => total + check.timeouts, 0),
  wallSeconds: (performance.now() - begin) / 1000,
  checkingCpuSeconds: checks.every(check => check.checkingCpuSeconds !== null)
    ? checks.reduce((total, check) => total + check.checkingCpuSeconds, 0) : null,
  generationCpuSeconds: generationBatches.every(batch => batch.userSeconds !== null && batch.systemSeconds !== null)
    ? generationBatches.reduce((total, batch) => total + batch.userSeconds + batch.systemSeconds, 0) : null,
  budgets: { batchSize, maximumRounds: rounds, workers, generationTimeoutMs, phaseTimeoutMs },
};
await writeFile(path.join(outputDirectory, 'summary.json'), JSON.stringify(summary, null, 2) + '\n');
console.log(JSON.stringify(summary));
