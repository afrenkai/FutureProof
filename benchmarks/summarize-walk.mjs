import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from './proof-statistics.mjs';

const output = process.argv[2];
const read = name => readFileSync(join(output, name), 'utf8').trim();
const samples = { native: [], tasks: [], serial: [], parallel: [] };
for (let round = 1; round <= 12; round++) {
  const results = read(round + '.jsonl').split('\n').map(line => JSON.parse(line));
  assert.deepEqual(results.map(row => row.mode).sort(), Object.keys(samples).sort());
  for (const row of results) {
    assert.equal(row.paths, 8192);
    assert.equal(row.steps, 1024);
    assert(row.nanoseconds > 0);
    samples[row.mode].push(row.nanoseconds / 1e6);
  }
}
const medians = Object.fromEntries(Object.entries(samples).map(([mode, values]) => [mode, median(values)]));
const comparisons = ['native', 'tasks', 'serial'].map(baseline => ({
  baseline, speedup: medians[baseline] / medians.parallel,
  confidence95: pairedInterval(samples[baseline], samples.parallel),
}));
const report = {
  toolchain: read('lean-version.txt'), affinity: read('affinity.txt'), paths: 8192, steps: 1024,
  rounds: 12, warmups: 1, medianMs: medians, comparisons, samplesMs: samples,
};
writeFileSync(join(output, 'summary.json'), JSON.stringify(report, null, 2) + '\n');
console.log(medians, comparisons);
