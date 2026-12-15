import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from '../proof-statistics.mjs';

const directory = process.argv[2];
const read = file => readFileSync(join(directory, file), 'utf8').trim();
function experiment(profile) {
  if (profile === 'paired') return {
    limits: { six: 6 }, controls: ['declarations'], rounds: 32, threads: 12,
  };
  if (profile === 'native') return {
    limits: { six: 6, twelve: 12, longFirst: 6, four: 4 },
    controls: ['declarations', 'reverse'], rounds: 18, threads: 12,
  };
  return {
    limits: { serial: 1, two: 2, four: 4, six: 6, fifo: 8, serialScan: 8, radix: 8, comparison: 8 },
    controls: ['local', 'declarations', 'reverse', 'nativeSix'], rounds: 12, threads: 8,
  };
}
const {limits, controls, rounds, threads} = experiment(process.argv[3]);
const modes = [...Object.keys(limits), ...controls];

function baselines(mode) {
  if (mode === 'longFirst') return [];
  if (limits.longFirst) return [...controls, 'longFirst'];
  if (!limits.serial) return controls;
  if (mode === 'radix') return modes.filter(name => name !== mode);
  if (mode === 'six') return ['serial', 'declarations', 'nativeSix', 'reverse'];
  return ['fifo', 'two', 'four'].includes(mode) ? ['serial'] : [];
}

function records(log, tag) {
  return log.split('\n').filter(line => line.startsWith(tag + ' ')).map(line => JSON.parse(line.slice(tag.length)));
}
function concurrency(mode) {
  const jobs = records(read(mode + '-trace.log'), 'FUTUREPROOF_JOB');
  assert.deepEqual(jobs.map(job => job.index).sort((a, b) => a - b), Array.from({length:32}, (value, index) => index + 1));
  const peak = Math.max(...jobs.map(({start}) => new Set(jobs.filter(job =>
    job.start <= start && start < job.stop).map(job => job.thread)).size));
  assert(peak <= limits[mode] && (limits[mode] === 1 ? peak === 1 : peak > 1));
  return peak;
}
const samples = {};
const medians = {};
const peaks = {};
const values = (mode, key) => samples[mode].map(row => row[key]);
for (const mode of modes) {
  if (mode in limits) peaks[mode] = concurrency(mode);
  samples[mode] = Array.from({length:rounds}, (slot, index) => {
    const log = read(mode + '-' + (index + 1) + '.log');
    const [phase] = records(log, 'FUTUREPROOF_PHASES');
    const [run] = records(log, 'FUTUREPROOF_MEASUREMENT');
    assert.equal(run.exitCode, 0);
    assert(phase.checkedConstructionSeconds > 0);
    return {checked: phase.checkedConstructionSeconds, wall: run.wallSeconds,
      cpu: run.userSeconds + run.systemSeconds, rssKiB: run.peakRssKiB};
  });
  medians[mode] = Object.fromEntries(Object.keys(samples[mode][0]).map(key => [key, median(values(mode, key))]));
}
const comparisons = [];
for (const mode of Object.keys(limits)) {
  for (const baseline of baselines(mode)) {
    for (const metric of ['checked','wall']) {
      comparisons.push({mode, baseline, metric, speedup: medians[baseline][metric] / medians[mode][metric],
        ...pairedInterval(values(baseline, metric), values(mode, metric))});
    }
  }
}
const report = {toolchain: read('lean-version.txt'), affinity: read('affinity.txt'),
  threads, nativeSixThreads: controls.includes('nativeSix') ? 6 : undefined, rounds,
  warmups:1, limits, peaks, medians, comparisons, samples};
writeFileSync(join(directory, 'summary.json'), JSON.stringify(report, null, 2) + '\n');
console.table(medians);
console.table(comparisons, ['mode','baseline','metric','speedup','lower','upper']);
