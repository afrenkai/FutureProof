import assert from 'node:assert/strict';
import { readFile, writeFile } from 'node:fs/promises';
import { availableParallelism, cpus, platform, release } from 'node:os';
import { join } from 'node:path';

import { median, pairedInterval } from './proof-statistics.mjs';

async function main() {
  const [directory, roundsText, threadsText, workersText] = process.argv.slice(2);
  assert(directory);
  const rounds = Number(roundsText);
  assert(Number.isInteger(rounds) && rounds >= 4);
  const modes = ['futureproof-sequential', 'futureproof-parallel', 'lean-have', 'lean-declarations'];
  const samples = [];
  for (let round = 1; round <= rounds; round += 1) {
    for (const mode of modes) {
      const log = mode + '-round-' + round + '.txt';
      const content = await readFile(join(directory, log), 'utf8');
      const line = content.split('\n').find(entry => entry.startsWith('FUTUREPROOF_MEASUREMENT '));
      assert(line, 'missing timing result: ' + log);
      const measurement = JSON.parse(line.slice('FUTUREPROOF_MEASUREMENT '.length));
      assert.equal(measurement.exitCode, 0);
      assert(measurement.wallSeconds > 0);
      samples.push({ mode, round, log, ...measurement });
    }
  }
  const summaries = modes.map(mode => {
    const measurements = samples.filter(sample => sample.mode === mode);
    const wall = measurements.map(sample => sample.wallSeconds);
    return {
      mode,
      medianWallSeconds: median(wall),
      minWallSeconds: Math.min(...wall),
      maxWallSeconds: Math.max(...wall),
      medianUserSeconds: median(measurements.map(sample => sample.userSeconds)),
      medianSystemSeconds: median(measurements.map(sample => sample.systemSeconds)),
      medianPeakRssKiB: median(measurements.map(sample => sample.peakRssKiB)),
    };
  });
  const parallel = samples.filter(sample => sample.mode === 'futureproof-parallel').map(sample => sample.wallSeconds);
  const comparisons = modes.filter(mode => mode !== 'futureproof-parallel').map(baseline => {
    const timings = samples.filter(sample => sample.mode === baseline).map(sample => sample.wallSeconds);
    const confidence95 = pairedInterval(timings, parallel);
    return {
      baseline,
      speedup: median(timings) / median(parallel),
      confidence95,
      conclusion: confidence95.lower > 1 ? 'FutureProof parallel faster' : confidence95.upper < 1 ? 'baseline faster' : 'inconclusive',
    };
  });
  const result = {
    measuredAtUtc: new Date().toISOString(),
    workload: 'synthetic decision-tree correctness; eight padded leaves and seven joins',
    arithmeticPadding: true,
    threads: Number(threadsText),
    proofWorkers: Number(workersText),
    cpu: cpus()[0].model,
    availableLogicalCpus: availableParallelism(),
    platform: platform() + ' ' + release(),
    lean: (await readFile(join(directory, 'lean-version.txt'), 'utf8')).trim(),
    rounds,
    warmupsPerMode: 1,
    cachePolicy: 'warm OS/file caches; separate Lean processes; no forced cache eviction',
    order: 'four-mode cyclic rotation; complete position balance when rounds is divisible by four',
    timingScope: 'whole process including imports, proof construction, axiom audit, and completion of kernel validation',
    resourceScope: 'Python RUSAGE_CHILDREN: CPU time of waited descendants; RSS is the largest child peak, not aggregate concurrent memory',
    limitations: [
      'Synthetic arithmetic-padding stress test, not a real-world or model-generation benchmark.',
      'This four-mode protocol shares FutureProof imports; the separate proof-controls runner measures minimal-import controls.',
      'Native tactics and DSL recipes prove the same obligations but are not identical tactic scripts.',
      'Small-sample bootstrap intervals characterize this run, not all machines or workloads.',
    ],
    summaries,
    comparisons,
    samples,
  };
  await writeFile(join(directory, 'summary.json'), JSON.stringify(result, null, 2) + '\n');
  console.log(JSON.stringify({ directory, summaries, comparisons }, null, 2));
}

await main();
