import assert from 'node:assert/strict';
import { readFile, writeFile } from 'node:fs/promises';
import { availableParallelism, cpus, platform, release } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { median, pairedInterval } from './proof-statistics.mjs';

export async function summarizeControls(directory) {
  const protocol = JSON.parse(await readFile(join(directory, 'protocol.json'), 'utf8'));
  const samples = [];
  for (let round = 1; round <= protocol.rounds; round += 1) {
    for (const mode of protocol.cases) {
      const log = mode.id + '-round-' + round + '.txt';
      const content = await readFile(join(directory, log), 'utf8');
      const measurementLines = content.split('\n').filter(line => line.startsWith('FUTUREPROOF_MEASUREMENT '));
      assert.equal(measurementLines.length, 1, 'expected one measurement in ' + log);
      const measurement = JSON.parse(measurementLines[0].slice('FUTUREPROOF_MEASUREMENT '.length));
      assert.equal(measurement.exitCode, 0, log);
      assert(measurement.wallSeconds > 0, log);
      samples.push({ mode: mode.id, round, log, ...measurement });
    }
  }
  const timings = mode => samples.filter(sample => sample.mode === mode).map(sample => sample.wallSeconds);
  const summaries = protocol.cases.map(mode => {
    const measurements = samples.filter(sample => sample.mode === mode.id);
    const wall = timings(mode.id);
    return {
      ...mode, medianWallSeconds: median(wall), minWallSeconds: Math.min(...wall), maxWallSeconds: Math.max(...wall),
      medianUserSeconds: median(measurements.map(sample => sample.userSeconds)),
      medianSystemSeconds: median(measurements.map(sample => sample.systemSeconds)),
      medianPeakRssKiB: median(measurements.map(sample => sample.peakRssKiB))
    };
  });
  const compare = (numerator, denominator) => ({
    numerator, denominator, ratio: median(timings(numerator)) / median(timings(denominator)),
    confidence95: pairedInterval(timings(numerator), timings(denominator))
  });
  const comparisons = protocol.cases.filter(mode => mode.id !== 'futureproof-parallel').map(mode => {
    const comparison = compare(mode.id, 'futureproof-parallel');
    return { ...comparison, conclusion: comparison.confidence95.lower > 1 ? 'FutureProof parallel faster' : comparison.confidence95.upper < 1 ? 'baseline faster' : 'inconclusive' };
  });
  const contrasts = [];
  for (const solver of ['basic', 'matched']) for (const layout of ['have', 'declarations']) contrasts.push({
    effect: 'shared FutureProof import / minimal import',
    ...compare('lean-' + solver + '-' + layout + '-shared', 'lean-' + solver + '-' + layout + '-minimal')
  });
  for (const imports of ['shared', 'minimal']) for (const layout of ['have', 'declarations']) contrasts.push({
    effect: 'basic solver / matched solver',
    ...compare('lean-basic-' + layout + '-' + imports, 'lean-matched-' + layout + '-' + imports)
  });
  const result = {
    ...protocol, measuredAtUtc: new Date().toISOString(), workload: 'same decision-tree correctness theorem; eight padded leaves and seven joins',
    arithmeticPadding: true, cpu: cpus()[0].model, availableLogicalCpus: availableParallelism(),
    platform: platform() + ' ' + release(), lean: (await readFile(join(directory, 'lean-version.txt'), 'utf8')).trim(),
    resourceScope: 'RUSAGE_CHILDREN waited descendant CPU; peak RSS is the largest child peak, not aggregate concurrent memory',
    summaries, comparisons, contrasts, samples
  };
  await writeFile(join(directory, 'summary.json'), JSON.stringify(result, null, 2) + '\n');
  return result;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  assert(process.argv[2], 'provide the results directory');
  const result = await summarizeControls(process.argv[2]);
  console.log(JSON.stringify({ summaries: result.summaries, comparisons: result.comparisons, contrasts: result.contrasts }, null, 2));
}
