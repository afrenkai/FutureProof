import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdirSync, openSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { summarizeScaling } from './summarize-proof-scaling.mjs';

process.chdir(fileURLToPath(new URL('..', import.meta.url)));
const output = process.argv[2] ?? join('benchmarks/results', 'proof-scaling-' + new Date().toISOString().replaceAll(':', '-'));
const source = name => 'benchmarks/proof-scaling/' + name + '.lean';
const treeModes = (prefix, workers) => [
  { id: 'futureproof-sequential', source: source(prefix + 'FutureProof'), frontend: 'FutureProof', parallel: false, workers },
  { id: 'futureproof-parallel', source: source(prefix + 'FutureProof'), frontend: 'FutureProof', parallel: true, workers },
  { id: 'lean-local', source: source(prefix + 'NativeLocal'), frontend: 'Lean' },
  { id: 'lean-declarations', source: source(prefix + 'NativeDeclarations'), frontend: 'Lean' }
];
const negativeModes = prefix => [
  { id: 'futureproof-sequential', source: source(prefix + 'FutureProof'), frontend: 'FutureProof', parallel: false, workers: 4 },
  { id: 'futureproof-parallel', source: source(prefix + 'FutureProof'), frontend: 'FutureProof', parallel: true, workers: 4 },
  { id: 'lean-local', source: source(prefix + 'Native'), frontend: 'Lean' }
];
const groups = [
  ...[1, 2, 4, 8].map(threads => ({ id: 'stress-threads-' + threads, threads, rounds: 8, modes: treeModes('Stress', threads) })),
  { id: 'stress-workers', threads: 4, rounds: 10, modes: [
    { id: 'futureproof-sequential', source: source('StressFutureProof'), frontend: 'FutureProof', parallel: false, workers: 4 },
    ...[1, 2, 4, 8].map(workers => ({ id: 'futureproof-workers-' + workers, source: source('StressFutureProof'), frontend: 'FutureProof', parallel: true, workers }))
  ] },
  { id: 'small', threads: 4, rounds: 8, modes: treeModes('Small', 4) },
  { id: 'dependent-data', threads: 4, rounds: 9, modes: negativeModes('Dependent') },
  { id: 'kernel-reduction', threads: 4, rounds: 9, modes: negativeModes('Kernel') }
];
mkdirSync(dirname(output), { recursive: true });
mkdirSync(output);

function runLogged(command, argumentsList, log) {
  const descriptor = openSync(log, 'wx');
  let result;
  try {
    result = spawnSync(command, argumentsList, { stdio: ['ignore', descriptor, descriptor] });
  } finally {
    closeSync(descriptor);
  }
  if (result.error) throw result.error;
  assert.equal(result.status, 0, command + ' failed; see ' + log);
}

const protocol = {
  schemaVersion: 1, startedAtUtc: new Date().toISOString(), groups,
  measuredProcesses: groups.reduce((total, group) => total + group.rounds * group.modes.length, 0),
  warmupProcesses: groups.reduce((total, group) => total + group.modes.length, 0),
  warmupsPerModeAndGroup: 1,
  order: 'cyclic mode rotation within each group; complete position cycles. Active groups also rotate per round. The eight groups complete one position cycle during rounds 1-8; later rounds only contain unfinished groups.',
  cachePolicy: 'warm OS/file caches, fresh Lean process per sample, no cache eviction',
  linterPolicy: 'unusedSimpArgs and unusedVariables disabled in every measured source',
  timingScope: 'lake env lean through process exit, including startup, imports, proof construction, common axiom audit and completed kernel checking; uv/Python startup excluded',
  phaseScope: 'timer starts after imports/setup checked; submission is synchronous command submission and can overlap async proof work; kernelTail is residual environment-check wait, not total kernel CPU; checkedConstruction ends after that wait and excludes the following audit',
  sourceArchive: 'sources.tar.gz includes FutureProof compiler, measured source/fixtures, toolchain/package pins and scripts; dependency packages use the existing checkout',
  limitations: [
    'Stress trees have artificial arithmetic padding; small trees remove that padding.',
    'Dependent-data control has eight ordered typed vector-growth bindings and a final dependent vector check; it is a small data-dependency test, not a substantial dependent proof benchmark.',
    'Kernel control is one closed List.range length reduction with no independent subgoals; native uses decide +kernel and FutureProof uses compute.',
    'Native tree controls use minimal imports, matched simp rules and named branch conditions; separate declarations keep their natural smaller local contexts.',
    'Whole-command times are the headline; submission and kernelTail are overlapping-pipeline boundary measurements, not additive CPU attribution.',
    'No CPU affinity or frequency lock. No concurrent project builds or profiling during measured runs.',
    'Bootstrap intervals are pointwise, not adjusted for multiple comparisons. This run does not establish representative proof repair or model performance.'
  ]
};
writeFileSync(join(output, 'protocol.json'), JSON.stringify(protocol, null, 2) + '\n');
runLogged('lake', ['build', 'FutureProof', 'BenchmarkFixtures.DecisionTree', 'BenchmarkFixtures.ProofAudit', 'BenchmarkFixtures.ProofTiming', 'BenchmarkFixtures.SmallDecisionTree', 'BenchmarkFixtures.DependentData'], join(output, 'build.txt'));
runLogged('lake', ['env', 'lean', '--version'], join(output, 'lean-version.txt'));
runLogged('lscpu', [], join(output, 'cpu.txt'));
runLogged('tar', ['-czf', join(output, 'sources.tar.gz'), 'src/FutureProof.lean', 'src/FutureProof', 'benchmarks/BenchmarkFixtures/DecisionTree.lean', 'benchmarks/BenchmarkFixtures/ProofAudit.lean', 'benchmarks/BenchmarkFixtures/ProofTiming.lean', 'benchmarks/BenchmarkFixtures/SmallDecisionTree.lean', 'benchmarks/BenchmarkFixtures/DependentData.lean', 'benchmarks/proof-scaling', 'benchmarks/proof-scaling.mjs', 'benchmarks/summarize-proof-scaling.mjs', 'benchmarks/proof-statistics.mjs', 'benchmarks/time_process.py', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'], join(output, 'archive.txt'));
for (const name of ['StressFutureProof', 'StressNativeDeclarations', 'KernelFutureProof', 'KernelNative']) {
  runLogged('lake', ['env', 'lean', '-DmaxRecDepth=100000', '-j4', '-Dprofiler=true', '-Dprofiler.threshold=5', source(name)], join(output, 'profile-' + name + '.txt'));
}

function runCase(group, mode, round) {
  const options = ['-j' + group.threads];
  if (mode.frontend === 'FutureProof') options.push('-Dfutureproof.parallel=' + mode.parallel, '-Dfutureproof.maxWorkers=' + mode.workers, '-Dfutureproof.timing=true');
  const log = join(output, group.id + '-' + mode.id + '-round-' + round + '.txt');
  runLogged('timeout', ['120s', 'uv', 'run', '--no-project', 'benchmarks/time_process.py', 'lake', 'env', 'lean', '-DmaxRecDepth=100000', ...options, mode.source], log);
  const phases = readFileSync(log, 'utf8').split('\n').filter(line => line.startsWith('FUTUREPROOF_PHASES '));
  assert.equal(phases.length, 1, 'expected one phase report in ' + log);
  console.log(group.id + ' ' + mode.id + ' round=' + round + ' checked');
}

for (const group of groups) for (const mode of group.modes) runCase(group, mode, 'warmup');
for (let round = 1; round <= Math.max(...groups.map(group => group.rounds)); round += 1) {
  const active = groups.filter(group => round <= group.rounds);
  const groupOffset = (round - 1) % active.length;
  for (const group of [...active.slice(groupOffset), ...active.slice(0, groupOffset)]) {
    const modeOffset = (round - 1) % group.modes.length;
    for (const mode of [...group.modes.slice(modeOffset), ...group.modes.slice(0, modeOffset)]) runCase(group, mode, round);
  }
}
const result = await summarizeScaling(output);
console.log(JSON.stringify({ output, summaries: result.summaries, comparisons: result.comparisons, threadScaling: result.threadScaling }, null, 2));
runLogged('tar', ['-czf', join(output, 'raw-logs.tar.gz'), '-C', output, ...groups.flatMap(group => group.modes.flatMap(mode => ['warmup', ...Array.from({ length: group.rounds }, (value, index) => index + 1)].map(round => group.id + '-' + mode.id + '-round-' + round + '.txt'))), ...['StressFutureProof', 'StressNativeDeclarations', 'KernelFutureProof', 'KernelNative'].map(name => 'profile-' + name + '.txt')], join(output, 'logs-archive.txt'));
