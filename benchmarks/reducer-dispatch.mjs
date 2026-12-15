import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, cpSync, mkdirSync, openSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { median, pairedInterval } from './proof-statistics.mjs';
import { distribution } from './summarize-collections.mjs';

const project = fileURLToPath(new URL('..', import.meta.url));
process.chdir(project);

function runLogged(command, argumentsList, path) {
  const descriptor = openSync(path, 'wx');
  let completed;
  try { completed = spawnSync(command, argumentsList, { stdio: ['ignore', descriptor, descriptor], timeout: 200000 }); }
  finally { closeSync(descriptor); }
  if (completed.error) throw completed.error;
  assert.equal(completed.status, 0, 'failed: ' + path);
}

function sourceArchive(path, log, includeRunner) {
  const sources = ['src/FutureProof.lean', 'src/FutureProof', 'benchmarks/BenchmarkFixtures/CollectionPerformance.lean',
    'benchmarks/collection-performance.json', 'benchmarks/time_process.py',
    'benchmarks/proof-statistics.mjs', 'benchmarks/summarize-collections.mjs',
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'];
  if (includeRunner) sources.push('benchmarks/reducer-dispatch.mjs');
  runLogged('tar', ['-czf', path, ...sources], log);
}

function captureBaseline(path) {
  mkdirSync(dirname(path), { recursive: true });
  mkdirSync(path);
  runLogged('lake', ['build', 'futureproofCollectionPerformance'], join(path, 'build.txt'));
  mkdirSync(join(path, 'lib'));
  cpSync('.lake/build/lib/lean/FutureProof', join(path, 'lib/FutureProof'), { recursive: true });
  cpSync('.lake/build/lib/lean/FutureProof.olean', join(path, 'lib/FutureProof.olean'));
  cpSync('.lake/build/bin/futureproofCollectionPerformance', join(path, 'collection-performance'));
  cpSync('benchmarks/BenchmarkFixtures/CollectionPerformance.lean', join(path, 'CollectionPerformance.lean'));
  cpSync('src/FutureProof/Runtime.lean', join(path, 'Runtime.lean'));
  sourceArchive(join(path, 'sources.tar.gz'), join(path, 'archive.txt'), true);
  console.log(JSON.stringify({ baseline: path }));
}

function summarize(output, protocol) {
  const rows = [];
  const processes = [];
  const sizes = new Map();
  for (const scope of protocol.scopes) for (const arm of protocol.arms) {
    for (const round of ['warmup', ...Array.from({ length: protocol.rounds }, (value, index) => index + 1)]) {
      const file = scope + '-' + arm.version + '-' + arm.mode + '-round-' + round + '.txt';
      const lines = readFileSync(join(output, file), 'utf8').split('\n');
      const measurements = lines.filter(line => line.startsWith('FUTUREPROOF_MEASUREMENT '));
      assert.equal(measurements.length, 1, file);
      const resources = JSON.parse(measurements[0].slice('FUTUREPROOF_MEASUREMENT '.length));
      assert.equal(resources.exitCode, 0, file);
      const reports = lines.filter(line => line.startsWith('FUTUREPROOF_COLLECTION ')).map(line => JSON.parse(line.slice('FUTUREPROOF_COLLECTION '.length)));
      assert.equal(reports.length, 6, file);
      const seen = new Set();
      for (const report of reports) {
        assert.equal(report.mode, arm.mode, file);
        assert.equal(report.scope, scope, file);
        assert.equal(report.checked, true, file);
        assert(['reduce', 'scan'].includes(report.operation), file);
        const workload = protocol.cases.find(entry => entry.id === report.case);
        assert(workload, file);
        const repetitions = scope === 'compiled' ? workload.compiledRepetitions : workload.evaluatorRepetitions;
        assert.equal(report.repetitions, repetitions, file);
        const key = report.case + ':' + report.operation;
        assert(!seen.has(key), file);
        seen.add(key);
        const sizeKey = String(round) + ':' + key;
        if (sizes.has(sizeKey)) assert.equal(report.outputSize, sizes.get(sizeKey), file);
        else sizes.set(sizeKey, report.outputSize);
        const seconds = Number(report.nanoseconds) / 1e9 / repetitions;
        assert(Number.isFinite(seconds) && seconds > 0, file);
        if (round !== 'warmup') rows.push({ scope, ...arm, round, case: report.case, operation: report.operation, seconds, repetitions });
      }
      if (round !== 'warmup') processes.push({ scope, ...arm, round, ...resources });
    }
  }
  const summaries = [];
  const comparisons = [];
  for (const scope of protocol.scopes) for (const workload of protocol.cases) for (const operation of ['reduce', 'scan']) {
    const select = arm => rows.filter(row => row.scope === scope && row.version === arm.version && row.mode === arm.mode && row.case === workload.id && row.operation === operation).toSorted((first, second) => first.round - second.round).map(row => row.seconds);
    for (const arm of protocol.arms) { const samples = select(arm); assert.equal(samples.length, protocol.rounds); summaries.push({ scope, ...arm, case: workload.id, operation, seconds: distribution(samples) }); }
    const pairs = protocol.modes.map(mode => [{ version: 'before', mode }, { version: 'after', mode }]);
    for (const version of protocol.versions) for (const mode of protocol.modes.slice(1)) pairs.push([{ version, mode: 'native' }, { version, mode }]);
    for (const [baseline, candidate] of pairs) {
      const before = select(baseline), after = select(candidate);
      comparisons.push({ scope, case: workload.id, operation, baseline, candidate, ratio: median(before) / median(after), interval: pairedInterval(before, after) });
    }
  }
  const processSummaries = protocol.scopes.flatMap(scope => protocol.arms.map(arm => {
    const selected = processes.filter(row => row.scope === scope && row.version === arm.version && row.mode === arm.mode);
    return { scope, ...arm, wallSeconds: distribution(selected.map(row => row.wallSeconds)),
      cpuSeconds: distribution(selected.map(row => row.userSeconds + row.systemSeconds)),
      cpuPerWall: distribution(selected.map(row => (row.userSeconds + row.systemSeconds) / row.wallSeconds)),
      peakRssKiB: distribution(selected.map(row => row.peakRssKiB)) };
  }));
  const summary = { schemaVersion: 1, completedAtUtc: new Date().toISOString(), measuredProcesses: processes.length,
    warmupProcesses: protocol.scopes.length * protocol.arms.length, operationSamples: rows.length, summaries, comparisons, processSummaries, rows, processes };
  writeFileSync(join(output, 'summary.json'), JSON.stringify(summary, null, 2) + '\n');
  return summary;
}

function measure(baseline, output, rounds) {
  assert(Number.isInteger(rounds) && rounds >= 8 && rounds % 8 === 0, 'use complete eight-arm rotations');
  mkdirSync(dirname(output), { recursive: true });
  mkdirSync(output);
  const scopes = ['compiled', 'evaluator'], versions = ['before', 'after'];
  const modes = ['native', 'sequential', 'parallel256', 'parallel4096'];
  const arms = versions.flatMap(version => modes.map(mode => ({ version, mode })));
  const cases = JSON.parse(readFileSync('benchmarks/collection-performance.json', 'utf8')).filter(workload => workload.family === 'fold');
  const allowed = readFileSync('/proc/self/status', 'utf8').match(/^Cpus_allowed_list:\s*(.+)$/mu)[1];
  const available = allowed.split(',').flatMap(part => { const bounds = part.split('-').map(Number); return bounds.length === 1 ? bounds : Array.from({ length: bounds[1] - bounds[0] + 1 }, (value, index) => bounds[0] + index); });
  assert(available.length >= 4, 'four logical CPUs required');
  const cpus = available.slice(0, 4).join(',');
  const protocol = { schemaVersion: 1, startedAtUtc: new Date().toISOString(), scopes, versions, modes, arms, cases, rounds,
    measuredProcesses: scopes.length * arms.length * rounds, warmupProcesses: scopes.length * arms.length,
    cpuAffinity: { allowed, selected: cpus }, collectionWorkers: 4, evaluatorThreads: 4,
    compiledThreads: 'default Lean pool, at most four chunks, four-CPU affinity',
    baseline: 'captured pre-change executable and FutureProof modules; evaluator prepends frozen lib to LEAN_PATH',
    sources: 'both evaluators run the same captured fixture file; linked binaries use its before/after builds',
    order: 'scope order alternates by round; eight version/policy arms rotate through all eight positions; identical seeds paired per round',
    timing: 'same timeChecked repetition batches and full-result checks as collection-performance; inner reports exclude setup/reference/checks; outer resources include them plus evaluator startup/imports/audits',
    correctness: '24 arbitrary-input fixture equalities and nine used rewrite audits; every batch checks its full final result',
    uncertainty: 'eight independent fresh-process samples per arm/case; paired percentile bootstrap 10000 resamples, seed1729, pointwise without multiplicity adjustment',
    limitations: ['synthetic integer addition, not proof repair', 'scope repetition counts differ', 'fixed operation/case order within each process', 'warm caches, no frequency lock', 'source archives omit dependency checkouts'] };
  const protocolPath = join(output, 'protocol.json');
  writeFileSync(protocolPath, JSON.stringify(protocol, null, 2) + '\n');
  runLogged('lake', ['build', 'futureproofCollectionPerformance'], join(output, 'build.txt'));
  runLogged('lake', ['env', 'lean', '--version'], join(output, 'lean-version.txt'));
  runLogged('lscpu', [], join(output, 'cpu.txt'));
  runLogged('ldd', [join(baseline, 'collection-performance')], join(output, 'before-linkage.txt'));
  sourceArchive(join(output, 'after-sources.tar.gz'), join(output, 'archive.txt'), true);
  cpSync(join(baseline, 'sources.tar.gz'), join(output, 'before-sources.tar.gz'));
  cpSync(join(baseline, 'Runtime.lean'), join(output, 'Runtime.before.lean'));
  cpSync('src/FutureProof/Runtime.lean', join(output, 'Runtime.after.lean'));
  const logs = [];
  function runCase(scope, arm, round) {
    const file = scope + '-' + arm.version + '-' + arm.mode + '-round-' + round + '.txt';
    const fixture = join(baseline, 'CollectionPerformance.lean');
    const executable = scope === 'compiled' ? [arm.version === 'before' ? join(baseline, 'collection-performance') : join(project, '.lake/build/bin/futureproofCollectionPerformance')]
      : arm.version === 'before' ? ['lake', 'env', 'bash', '-c', 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', 'futureproof-frozen-baseline', join(baseline, 'lib'), '--root=' + baseline, '-j4', '--run', fixture]
      : ['lake', 'env', 'lean', '--root=' + baseline, '-j4', '--run', fixture];
    runLogged('timeout', ['--kill-after=10s', '180s', 'uv', 'run', '--no-project', 'benchmarks/time_process.py', 'taskset', '-c', cpus, ...executable,
      arm.mode, scope, protocolPath, round === 'warmup' ? '0' : String(round)], join(output, file));
    logs.push(file);
    console.log(JSON.stringify({ scope, ...arm, round, log: file }));
  }
  for (const scope of scopes) for (const arm of arms) runCase(scope, arm, 'warmup');
  for (let round = 1; round <= rounds; round += 1) {
    const position = (round - 1) % arms.length;
    for (const scope of round % 2 ? scopes : scopes.toReversed()) for (const arm of [...arms.slice(position), ...arms.slice(0, position)]) runCase(scope, arm, round);
  }
  const summary = summarize(output, protocol);
  runLogged('tar', ['-czf', join(output, 'raw-logs.tar.gz'), '-C', output, ...logs], join(output, 'logs-archive.txt'));
  console.log(JSON.stringify({ output, measuredProcesses: summary.measuredProcesses, operationSamples: summary.operationSamples }));
}

if (process.argv[2] === 'capture') captureBaseline(resolve(process.argv[3]));
else {
  assert.equal(process.argv[2], 'run', 'use capture BASELINE or run BASELINE OUTPUT [ROUNDS]');
  measure(resolve(process.argv[3]), resolve(process.argv[4]), Number(process.argv[5] ?? 8));
}
