import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdirSync, openSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { summarizeControls } from './summarize-proof-controls.mjs';

process.chdir(fileURLToPath(new URL('..', import.meta.url)));
const cases = JSON.parse(readFileSync(new URL('./proof-controls/cases.json', import.meta.url), 'utf8'));
const rounds = Number(process.argv[2] ?? cases.length);
const threads = Number(process.argv[3] ?? 4);
const workers = Number(process.argv[4] ?? 4);
const output = process.argv[5] ?? join('benchmarks/results', 'proof-controls-' + new Date().toISOString().replaceAll(':', '-'));
assert(Number.isInteger(rounds) && rounds >= cases.length && rounds % cases.length === 0, 'rounds must complete whole ten-position rotations');
assert(Number.isInteger(threads) && threads >= 1);
assert(Number.isInteger(workers) && workers >= 1);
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
  schemaVersion: 1,
  startedAtUtc: new Date().toISOString(), rounds, threads, proofWorkers: workers, cases,
  warmupsPerMode: 1,
  linterPolicy: 'unusedSimpArgs and unusedVariables disabled in every measured source',
  order: 'ten-mode cyclic rotation; one occurrence in every position per ten rounds',
  cachePolicy: 'warm OS/file caches; new Lean process per sample; no forced cache eviction',
  timingScope: 'lake env lean command, including Lake setup, process startup, imports, proof construction, axiom audit and completed kernel checking; uv/Python startup excluded',
  sourceArchive: 'sources.tar.gz: FutureProof compiler, measured inputs, toolchain/package pins and measurement scripts; dependency packages use the existing checkout',
  limitations: [
    'Synthetic arithmetic padding; this does not establish representative proof-repair or model-generation performance.',
    'Shared controls activate the FutureProof import and its parser/elaborator extensions; the contrast includes both loading and per-expression dispatch.',
    'Matched controls use the same named simp rules, local evidence wildcard and named if branches. Native separate declarations have their natural smaller local contexts.',
    'DSL recipes additionally manage proof jobs, auxiliary declarations, dependency reconstruction and diagnostics.',
    'Every case uses the same precompiled native audit command and three-axiom whitelist.',
    'CPU budgets are four Lean threads by default; proofWorkers applies only to FutureProof. No CPU affinity or frequency lock is imposed.',
    'Bootstrap intervals are pointwise descriptions of this small run, without multiple-comparison adjustment.'
  ]
};
writeFileSync(join(output, 'protocol.json'), JSON.stringify(protocol, null, 2) + '\n');
runLogged('lake', ['build', 'FutureProof', 'BenchmarkFixtures', 'BenchmarkFixtures.ProofAudit'], join(output, 'build.txt'));
runLogged('lake', ['env', 'lean', '--version'], join(output, 'lean-version.txt'));
runLogged('lscpu', [], join(output, 'cpu.txt'));
runLogged('tar', ['-czf', join(output, 'sources.tar.gz'),
  'src/FutureProof.lean', 'src/FutureProof', 'benchmarks/BenchmarkFixtures/DecisionTree.lean', 'benchmarks/BenchmarkFixtures/ProofAudit.lean',
  'benchmarks/proof-controls', 'benchmarks/proof-controls.mjs', 'benchmarks/summarize-proof-controls.mjs',
  'benchmarks/proof-statistics.mjs', 'benchmarks/time_process.py', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'], join(output, 'archive.txt'));

function runCase(mode, round) {
  const options = ['-j' + threads];
  if (mode.frontend === 'FutureProof') options.push('-Dfutureproof.parallel=' + mode.parallel, '-Dfutureproof.maxWorkers=' + workers, '-Dfutureproof.timing=true');
  const log = join(output, mode.id + '-round-' + round + '.txt');
  runLogged('uv', ['run', '--no-project', 'benchmarks/time_process.py', 'lake', 'env', 'lean', '-DmaxRecDepth=100000', ...options, mode.source], log);
  console.log(mode.id + ' round=' + round + ' checked');
}

for (const mode of cases) runCase(mode, 'warmup');
for (let round = 1; round <= rounds; round += 1) {
  const offset = (round - 1) % cases.length;
  const ordered = [...cases.slice(offset), ...cases.slice(0, offset)];
  for (const mode of ordered) runCase(mode, round);
}
const result = await summarizeControls(output);
console.log(JSON.stringify({ output, summaries: result.summaries, comparisons: result.comparisons, contrasts: result.contrasts }, null, 2));
