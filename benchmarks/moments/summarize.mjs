import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from '../proof-statistics.mjs';

const [directory, threadCount, degree] = process.argv.slice(2);
const read = file => readFileSync(join(directory, file), 'utf8');
function records(log, tag) {
  return log.split('\n').filter(line => line.startsWith(tag + ' ')).map(line => JSON.parse(line.slice(tag.length)));
}

function overlap(parallel) {
  const trace = read('trace-' + parallel + '.log');
  const jobs = records(trace, 'FUTUREPROOF_JOB');
  assert.equal(new Set(jobs.map(job => job.index)).size, Number(degree));
  assert.equal(jobs.length, Number(degree));
  const peak = Math.max(...jobs.map(({ start }) =>
    new Set(jobs.filter(job => job.start <= start && start < job.stop).map(job => job.thread)).size));
  assert(peak <= Number(threadCount));
  if (parallel && Number(threadCount) > 1) assert(peak > 1);
  else assert.equal(peak, 1);
  return peak;
}

const samples = {};
const medians = {};
const metrics = ['checkedConstructionSeconds', 'wallSeconds', 'cpuSeconds', 'peakRssKiB'];
for (const mode of ['futureproof', 'serial', 'repair', 'serialRepair', 'local', 'declarations']) {
  samples[mode] = Array.from({ length: 12 }, (element, index) => {
    const log = read(mode + '-' + (index + 1) + '.log');
    const [measurement] = records(log, 'FUTUREPROOF_MEASUREMENT');
    const [phases] = records(log, 'FUTUREPROOF_PHASES');
    assert.equal(measurement.exitCode, 0);
    assert(phases.checkedConstructionSeconds > 0);
    return { ...measurement, ...phases, cpuSeconds: measurement.userSeconds + measurement.systemSeconds };
  });
  medians[mode] = Object.fromEntries(metrics.map(key => [key, median(samples[mode].map(row => row[key]))]));
}
const comparisons = [];
for (const mode of ['futureproof', 'repair']) {
  for (const baseline of [mode === 'futureproof' ? 'serial' : 'serialRepair', 'local', 'declarations']) {
    for (const metric of ['checkedConstructionSeconds', 'wallSeconds']) {
      const values = variant => samples[variant].map(row => row[metric]);
      const speedup = medians[baseline][metric] / medians[mode][metric];
      const confidence95 = pairedInterval(values(baseline), values(mode));
      comparisons.push({ mode, baseline, metric, speedup, confidence95 });
    }
  }
}
const report = {
  jobId: process.env.SLURM_JOB_ID, toolchain: read('lean-version.txt').trim(), affinity: read('affinity.txt').trim(),
  threads: Number(threadCount), degree: Number(degree), rounds: 12, warmups: 1,
  peakConcurrentThreads: { parallel: overlap(true), serial: overlap(false) },
  medians, comparisons, samples,
};
writeFileSync(join(directory, 'summary.json'), JSON.stringify(report, null, 2) + '\n');
console.table(medians);
console.table(comparisons.map(({ mode, baseline, metric, speedup, confidence95 }) =>
  ({ mode, baseline, metric, speedup, lower: confidence95.lower, upper: confidence95.upper })));
