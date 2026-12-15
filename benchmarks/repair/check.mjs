import { readFile, writeFile, mkdir } from 'node:fs/promises';
import path from 'node:path';
import { repairDiagnostics } from './diagnostics.mjs';
import { repairInputs } from './data/entries.mjs';
import { measuredProcess } from './evaluation/process.mjs';

const [projectInput, candidateInput, outputInput, ...options] = process.argv.slice(2);
if (!projectInput || !candidateInput || !outputInput) throw new Error('Expected project, candidate JSONL, output directory');
const project = path.resolve(projectInput);
const candidatePath = path.resolve(candidateInput);
const outputDirectory = path.resolve(outputInput);
const directory = path.dirname(new URL(import.meta.url).pathname);
let casePath = path.join(directory, 'cases.jsonl');
let expected;
let origin = 'unspecified';
let workers = 1;
let timeoutMs = 30000;
for (let index = 0; index < options.length; index++) {
  const option = options[index];
  if (option === '--cases' && options[index + 1]) casePath = options[++index];
  else if (option === '--expect' && /^\d+$/u.test(options[index + 1] || '')) expected = Number(options[++index]);
  else if (option === '--origin' && ['oracle', 'model', 'search', 'fixture'].includes(options[index + 1])) origin = options[++index];
  else if (option === '--workers' && /^[1-9]\d*$/u.test(options[index + 1] || '')) workers = Number(options[++index]);
  else if (option === '--timeout-ms' && /^[1-9]\d*$/u.test(options[index + 1] || '')) timeoutMs = Number(options[++index]);
  else if (index === 0 && /^\d+$/u.test(option)) expected = Number(option);
  else throw new Error('Expected --cases JSONL, --expect COUNT, --origin oracle|model|search|fixture, --workers COUNT or --timeout-ms MS');
}
const cases = (await readFile(casePath, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
const candidateRows = (await readFile(candidatePath, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
const candidates = repairInputs(cases, candidateRows);
await mkdir(outputDirectory, { recursive: true });
const begin = performance.now();
const setup = await measuredProcess('lake', ['env', 'printenv', 'LEAN_PATH'], {
  cwd: project, resourcePath: path.join(outputDirectory, 'lake.resources'), timeoutMs: 30000,
});
if (setup.exitCode !== 0 || setup.timedOut || !setup.stdout.trim()) {
  throw new Error('Could not resolve the Lean search path: ' + setup.stderr);
}
const leanEnvironment = { ...process.env, LEAN_PATH: setup.stdout.trim() };
function checkFile(filename, resourceName) {
  return measuredProcess('lean', ['--json', filename], {
    cwd: project, env: leanEnvironment, resourcePath: path.join(outputDirectory, resourceName), timeoutMs,
  });
}

const results = Array(cases.length);
let nextCase = 0;
async function checkCase(entry, caseIndex) {
  const candidate = candidates.get(entry.id);
  const replacement = candidate?.replacement ?? '';
  const forbidden = entry.replacement_kind !== 'replacements' && /\b(by|sorry|admit|axiom|unsafe|any|race)\b/u.test(replacement);
  const stem = String(caseIndex) + '-' + entry.id.replace(/[^a-zA-Z0-9.-]/gu, '-');
  const filename = path.join(outputDirectory, stem + '.lean');
  const audit = '\nset_option futureproof.diagnosticsJson true\n' + (entry.audit || '#check_proof_axioms repairedCase') + '\n';
  const parserFilename = path.join(outputDirectory, stem + '.syntax.lean');
  const parserCommand = entry.replacement_kind === 'replacements' ? '#check_proof_replacements ' : '#check_proof_recipe ';
  const parserSource = 'import FutureProof\nset_option futureproof.diagnosticsJson true\n' + parserCommand + JSON.stringify(replacement) + '\n';
  const prefix = entry.prefix.replace(/^((?:module[^\n]*\n)?(?:(?:(?:public )?(?:meta )?import [^\n]+|[ \t]*)\n)+)/u, '$1\nset_option futureproof.diagnosticsJson true\n');
  const source = prefix + replacement + entry.suffix + audit;
  await writeFile(parserFilename, parserSource);
  await writeFile(filename, source);
  const syntax = replacement && !forbidden ? await checkFile(parserFilename, stem + '.syntax.resources') : null;
  const syntaxAccepted = syntax?.exitCode === 0 && !syntax.timedOut;
  const verification = syntaxAccepted ? await checkFile(filename, stem + '.verification.resources') : null;
  const passed = verification?.exitCode === 0 && !verification.timedOut;
  const outcome = !replacement ? 'missing' : forbidden ? 'excluded' : syntax.timedOut ? 'syntax_timeout'
    : !syntaxAccepted ? 'syntax_error' : verification.timedOut ? 'verification_timeout'
      : passed ? 'passed' : 'verification_error';
  const lastPhase = verification || syntax;
  const output = lastPhase?.timedOut
    ? JSON.stringify({ code: 'dsl.resource_limit', operation: verification ? 'verification' : 'repair syntax', message: 'Proof checking exceeded its time limit.', hint: 'Supply a smaller proof or split the claim into independent obligations.' })
    : lastPhase ? lastPhase.stdout + lastPhase.stderr
      : JSON.stringify({ code: 'dsl.invalid_repair', operation: 'repair', message: 'The repair is empty or contains syntax excluded by this evaluation.', hint: entry.replacement_kind === 'replacements' ? 'Return DSL at [path] from expression; replacements.' : 'Return one DSL proof recipe without a raw tactic block or additional search.' });
  await writeFile(path.join(outputDirectory, stem + '.log'), output);
  const phases = [syntax, verification].filter(Boolean);
  const cpuSeconds = phases.every(phase => phase.userSeconds !== null && phase.systemSeconds !== null)
    ? phases.reduce((total, phase) => total + phase.userSeconds + phase.systemSeconds, 0) : null;
  return {
    ...candidate, id: entry.id, origin, replacement_kind: entry.replacement_kind || 'recipe',
    declaration_kind: entry.draft?.declarationKind || 'theorem',
    candidateCount: candidate ? 1 : 0, passed, syntaxAccepted, outcome,
    verificationSeconds: verification?.wallSeconds || 0, syntaxSeconds: syntax?.wallSeconds || 0,
    cpuSeconds, peakRssKiB: phases.length ? Math.max(...phases.map(phase => phase.peakRssKiB || 0)) : 0,
    phases: { syntax, verification }, diagnostics: output,
  };
}
async function checkWorker() {
  while (nextCase < cases.length) {
    const index = nextCase++;
    results[index] = await checkCase(cases[index], index);
  }
}
await Promise.all(Array.from({ length: Math.min(workers, cases.length) }, checkWorker));
await writeFile(path.join(outputDirectory, 'checked.jsonl'), results.map(value => JSON.stringify(value)).join('\n') + (results.length ? '\n' : ''));
const repairedCases = cases.flatMap((entry, index) => {
  const result = results[index];
  if (result.passed) return [];
  const diagnostics = repairDiagnostics(result.diagnostics);
  const primary = diagnostics.filter(diagnostic => diagnostic.operation !== 'kernel verification' || diagnostic.code !== 'dsl.unknown_name');
  return [{
    ...entry, broken: candidates.get(entry.id)?.replacement || entry.broken,
    diagnostics: JSON.stringify(primary.length ? primary : diagnostics),
  }];
});
await writeFile(path.join(outputDirectory, 'feedback.jsonl'), repairedCases.map(value => JSON.stringify(value)).join('\n') + (repairedCases.length ? '\n' : ''));
const passed = results.filter(value => value.passed).length;
const measuredGeneration = candidateRows.filter(candidate => Number.isFinite(candidate.elapsed_seconds) && candidate.elapsed_seconds >= 0);
const summary = {
  origin, total: cases.length, candidateCount: candidates.size, passed,
  caseSolveRate: cases.length ? passed / cases.length : null,
  completeDeclarationRate: cases.length ? passed / cases.length : null,
  syntaxFailures: results.filter(value => value.outcome === 'syntax_error').length,
  timeouts: results.filter(value => value.outcome.endsWith('_timeout')).length,
  missing: results.filter(value => value.outcome === 'missing').length,
  excluded: results.filter(value => value.outcome === 'excluded').length,
  checkingWallSeconds: (performance.now() - begin) / 1000,
  lakeSetupSeconds: setup.wallSeconds,
  checkingCpuSeconds: setup.userSeconds !== null && results.every(value => value.cpuSeconds !== null)
    ? results.reduce((total, value) => total + value.cpuSeconds, setup.userSeconds + setup.systemSeconds) : null,
  casesWithoutCpuMeasurement: results.filter(value => value.cpuSeconds === null).length,
  peakRssKiB: Math.max(setup.peakRssKiB, ...results.map(value => value.peakRssKiB)),
  generationSecondsReported: measuredGeneration.length === candidates.size && candidates.size > 0
    ? measuredGeneration.reduce((total, candidate) => total + candidate.elapsed_seconds, 0) : null,
  budgets: { workers, phaseTimeoutMs: timeoutMs }, outputDirectory,
};
await writeFile(path.join(outputDirectory, 'summary.json'), JSON.stringify(summary, null, 2) + '\n');
console.log(JSON.stringify(summary));
if (expected !== undefined && passed !== expected) process.exitCode = 1;
