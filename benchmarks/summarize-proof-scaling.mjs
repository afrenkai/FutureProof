import assert from 'node:assert/strict';
import { readFile, writeFile } from 'node:fs/promises';
import { availableParallelism, cpus, platform, release } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { median, pairedInterval } from './proof-statistics.mjs';

export async function summarizeScaling(directory) {
  const protocol = JSON.parse(await readFile(join(directory, 'protocol.json'), 'utf8'));
  const samples = [];
  for (const group of protocol.groups) for (let round = 1; round <= group.rounds; round += 1) for (const mode of group.modes) {
    const log = group.id + '-' + mode.id + '-round-' + round + '.txt';
    const lines = (await readFile(join(directory, log), 'utf8')).split('\n');
    const measurementLines = lines.filter(line => line.startsWith('FUTUREPROOF_MEASUREMENT '));
    const phaseLines = lines.filter(line => line.startsWith('FUTUREPROOF_PHASES '));
    assert.equal(measurementLines.length, 1, log);
    assert.equal(phaseLines.length, 1, log);
    const measurement = JSON.parse(measurementLines[0].slice('FUTUREPROOF_MEASUREMENT '.length));
    const phases = JSON.parse(phaseLines[0].slice('FUTUREPROOF_PHASES '.length));
    assert.equal(measurement.exitCode, 0, log);
    assert(measurement.wallSeconds > 0 && phases.checkedConstructionSeconds > 0, log);
    assert(phases.checkedConstructionSeconds <= measurement.wallSeconds, log);
    assert(Math.abs(phases.submissionSeconds + phases.kernelTailSeconds - phases.checkedConstructionSeconds) < 0.00001, log);
    samples.push({ group: group.id, mode: mode.id, round, log, ...measurement, ...phases });
  }
  assert.equal(samples.length, protocol.measuredProcesses);
  const values = (group, mode, metric) => samples.filter(sample => sample.group === group && sample.mode === mode).map(sample => sample[metric]);
  const metrics = ['wallSeconds', 'userSeconds', 'systemSeconds', 'peakRssKiB', 'submissionSeconds', 'kernelTailSeconds', 'checkedConstructionSeconds'];
  const summaries = protocol.groups.flatMap(group => group.modes.map(mode => {
    const summary = { group: group.id, threads: group.threads, rounds: group.rounds, ...mode };
    for (const metric of metrics) {
      const measurements = values(group.id, mode.id, metric);
      summary[metric] = { median: median(measurements), min: Math.min(...measurements), max: Math.max(...measurements) };
    }
    return summary;
  }));
  function compare(numeratorGroup, numeratorMode, denominatorGroup, denominatorMode, metric) {
    const numerator = values(numeratorGroup, numeratorMode, metric);
    const denominator = values(denominatorGroup, denominatorMode, metric);
    assert.equal(numerator.length, denominator.length);
    const confidence95 = pairedInterval(numerator, denominator);
    return { numeratorGroup, numeratorMode, denominatorGroup, denominatorMode, metric, ratio: median(numerator) / median(denominator), confidence95, conclusion: confidence95.lower > 1 ? 'denominator faster' : confidence95.upper < 1 ? 'numerator faster' : 'inconclusive' };
  }
  const comparisons = protocol.groups.flatMap(group => {
    const reference = group.id === 'stress-workers' ? 'futureproof-workers-4' : 'futureproof-parallel';
    return group.modes.filter(mode => mode.id !== reference).flatMap(mode => ['wallSeconds', 'checkedConstructionSeconds'].map(metric => compare(group.id, mode.id, group.id, reference, metric)));
  });
  const threadScaling = [2, 4, 8].flatMap(threads => protocol.groups[0].modes.flatMap(mode => ['wallSeconds', 'checkedConstructionSeconds'].map(metric => compare('stress-threads-1', mode.id, 'stress-threads-' + threads, mode.id, metric))));
  const result = { ...protocol, measuredAtUtc: new Date().toISOString(), cpu: cpus()[0].model, availableLogicalCpus: availableParallelism(), platform: platform() + ' ' + release(), lean: (await readFile(join(directory, 'lean-version.txt'), 'utf8')).trim(), resourceScope: 'RUSAGE_CHILDREN waited descendant CPU; peak RSS is the largest child peak, not aggregate concurrent memory', summaries, comparisons, threadScaling, samples };
  await writeFile(join(directory, 'summary.json'), JSON.stringify(result, null, 2) + '\n');
  return result;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  assert(process.argv[2], 'provide the results directory');
  const result = await summarizeScaling(process.argv[2]);
  console.log(JSON.stringify({ summaries: result.summaries, comparisons: result.comparisons, threadScaling: result.threadScaling }, null, 2));
}
