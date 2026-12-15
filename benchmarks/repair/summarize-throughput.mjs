import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from '../proof-statistics.mjs';

const output = process.argv[2];
const read = file => readFileSync(join(output, file), 'utf8').trim();
const results = {};
for (const workers of [1, 4]) {
  results[workers] = Array.from({ length: 8 }, (element, index) => {
    const run = JSON.parse(read(workers + '-' + (index + 1) + '/summary.json'));
    assert.equal(run.origin, 'oracle');
    assert.equal(run.budgets.workers, workers);
    assert.equal(run.total, 8);
    assert.equal(run.passed, 8);
    assert.equal(run.timeouts, 0);
    return { wall: run.checkingWallSeconds, cpu: run.checkingCpuSeconds, setup: run.lakeSetupSeconds };
  });
}
const times = workers => results[workers].map(sample => sample.wall);
const report = {
  toolchain: read('lean-version.txt'), affinity: read('affinity.txt'),
  origin: 'oracle', casesPerBatch: 8, threadsPerLean: 1, warmups: 1, rounds: 8, results,
  medianWallSeconds: { serial: median(times(1)), parallel: median(times(4)) },
  speedup: median(times(1)) / median(times(4)),
  confidence95: pairedInterval(times(1), times(4)),
};
writeFileSync(join(output, 'summary.json'), JSON.stringify(report, null, 2) + '\n');
console.log(report.speedup, report.confidence95);
