import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdirSync, openSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { summarizeCollections } from './summarize-collections.mjs';

const project = fileURLToPath(new URL('..', import.meta.url));
process.chdir(project);
const output = resolve(process.argv[2] ?? join('benchmarks/results', 'collections-' + new Date().toISOString().replaceAll(':', '-')));
const rounds = Number(process.argv[3] ?? 8);
assert(Number.isInteger(rounds) && rounds >= 8 && rounds % 4 === 0, 'use at least eight rounds and complete four-position mode cycles');
const scopes = ['compiled', 'evaluator'];
const modes = ['native', 'sequential', 'parallel256', 'parallel4096'];
const cases = JSON.parse(readFileSync('benchmarks/collection-performance.json', 'utf8'));
const affinity = readFileSync('/proc/self/status', 'utf8').match(/^Cpus_allowed_list:\s*(.+)$/mu)[1];
const available = affinity.split(',').flatMap(part => {
  const bounds = part.split('-').map(Number);
  return bounds.length === 1 ? bounds : Array.from({ length: bounds[1] - bounds[0] + 1 }, (value, index) => bounds[0] + index);
});
assert(available.length >= 4, 'benchmark requires four available logical CPUs');
const cpus = available.slice(0, 4).join(',');
mkdirSync(dirname(output), { recursive: true });
mkdirSync(output);

function runLogged(command, argumentsList, filename) {
  const descriptor = openSync(join(output, filename), 'wx');
  let completed;
  try { completed = spawnSync(command, argumentsList, { stdio: ['ignore', descriptor, descriptor], timeout: 200000 }); }
  finally { closeSync(descriptor); }
  if (completed.error) throw completed.error;
  assert.equal(completed.status, 0, command + ' failed; see ' + join(output, filename));
}

const protocol = {
  schemaVersion: 1, startedAtUtc: new Date().toISOString(), rounds, scopes, modes, cases,
  operationsPerProcess: cases.reduce((count, workload) => count + (workload.family === 'fold' ? 2 : 3), 0),
  measuredProcesses: rounds * scopes.length * modes.length, warmupProcesses: scopes.length * modes.length,
  cpuAffinity: { allowed: affinity, selected: cpus, logicalCpuBudget: 4 }, collectionWorkers: 4,
  evaluatorThreads: 4, compiledThreads: 'Lean runtime default pool; four-CPU affinity and at most four collection chunks',
  grains: [256, 4096], warmups: 'one complete untabulated process per mode and scope; seed zero',
  order: 'scope order alternates per round; modes rotate cyclically through all four positions twice per eight rounds. Every mode sees the same case/operation order and round seed.',
  seed: 'warmup zero; measured seeds 1..rounds; values are Array.range(size) shifted by that seed before timing',
  cachePolicy: 'warm OS caches, fresh process per scope/mode/round; no cache eviction or frequency lock',
  innerTiming: 'monotonic nanoseconds around a complete repetition batch; each repetition reads input through IO.Ref and writes the strict result to another IO.Ref. Selection, input construction, native reference computation, final full-result equality check and JSON printing are outside the interval.',
  outerTiming: 'time_process.py measures the taskset command through process exit, including all case setup/reference/validation. Evaluator additionally includes Lake/Lean startup, imports, elaboration and proof audits. Compiled binary construction and uv/Python startup are excluded.',
  correctness: '24 general native-versus-FutureProof equality proofs plus audits of all nine used collection csimp theorems; each executed batch checks its complete final result, with no checksum or preview-only acceptance',
  nativeControls: 'direct Array/List map, filter and flatMap; Array.foldl Nat.add 0; List.scanl Nat.add 0 converted to Array. Both scopes share the same callback and imported source. No handwritten optimized scan or native parallel implementation is claimed.',
  sourceArchive: 'measured FutureProof/compiler and fixture/scripts/pins; dependencies remain those of the existing project checkout',
  limitations: ['synthetic UInt64 mixing callbacks and integer addition, not proof repair or model generation',
    'compiled and evaluator use different repetition counts; per-operation reports normalize by that count',
    'case/operation order is fixed inside a process; mode/seed pairing and order rotation control the comparisons',
    'confidence intervals are pointwise paired percentile bootstrap, not corrected for multiple comparisons',
    'outer process RSS is the resource wrapper maximum child-process RSS, not summed machine memory',
    'small and cheap operations can be overhead-sensitive; publish their losses and uncertainty']
};
const protocolPath = join(output, 'protocol.json');
writeFileSync(protocolPath, JSON.stringify(protocol, null, 2) + '\n');
runLogged('lake', ['build', 'futureproofCollectionPerformance'], 'build.txt');
runLogged('lake', ['env', 'lean', '--version'], 'lean-version.txt');
runLogged('lscpu', [], 'cpu.txt');
runLogged('tar', ['-czf', join(output, 'sources.tar.gz'), 'src/FutureProof.lean', 'src/FutureProof', 'benchmarks/BenchmarkFixtures/CollectionPerformance.lean',
  'benchmarks/collection-performance.mjs', 'benchmarks/collection-performance.json', 'benchmarks/summarize-collections.mjs',
  'benchmarks/proof-statistics.mjs', 'benchmarks/time_process.py', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'], 'archive.txt');

function runCase(scope, mode, round) {
  const filename = scope + '-' + mode + '-round-' + round + '.txt';
  const executable = scope === 'compiled' ? [join(project, '.lake/build/bin/futureproofCollectionPerformance')]
    : ['lake', 'env', 'lean', '-j4', '--run', 'benchmarks/BenchmarkFixtures/CollectionPerformance.lean'];
  runLogged('timeout', ['--kill-after=10s', '180s', 'uv', 'run', '--no-project', 'benchmarks/time_process.py', 'taskset', '-c', cpus, ...executable,
    mode, scope, protocolPath, round === 'warmup' ? '0' : String(round)], filename);
  const records = readFileSync(join(output, filename), 'utf8').split('\n').filter(line => line.startsWith('FUTUREPROOF_COLLECTION ')).map(line => JSON.parse(line.slice('FUTUREPROOF_COLLECTION '.length)));
  assert.equal(records.length, protocol.operationsPerProcess, filename);
  assert(records.every(record => record.checked && record.mode === mode && record.scope === scope), filename);
  console.log(JSON.stringify({ scope, mode, round, checkedOperations: records.length, log: filename }));
}
for (const scope of scopes) for (const mode of modes) runCase(scope, mode, 'warmup');
for (let round = 1; round <= rounds; round += 1) {
  for (const scope of round % 2 ? scopes : scopes.toReversed()) {
    const position = (round - 1) % modes.length;
    for (const mode of [...modes.slice(position), ...modes.slice(0, position)]) runCase(scope, mode, round);
  }
}
const result = summarizeCollections(output);
runLogged('tar', ['-czf', join(output, 'raw-logs.tar.gz'), '-C', output,
  ...scopes.flatMap(scope => modes.flatMap(mode => ['warmup', ...Array.from({ length: rounds }, (value, index) => index + 1)].map(round => scope + '-' + mode + '-round-' + round + '.txt')))], 'logs-archive.txt');
console.log(JSON.stringify({ output, measuredProcesses: result.measuredProcesses, operationSamples: result.operationSamples, warmupProcesses: result.warmupProcesses }));
