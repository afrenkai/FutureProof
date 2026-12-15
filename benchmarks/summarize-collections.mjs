import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from './proof-statistics.mjs';

export function distribution(values) {
  const sorted = values.toSorted((first, second) => first - second);
  const percentile = fraction => {
    const position = (sorted.length - 1) * fraction;
    const lower = Math.floor(position);
    return sorted[lower] + (sorted[Math.ceil(position)] - sorted[lower]) * (position - lower);
  };
  const center = median(values);
  return { samples: values.length, median: center, q1: percentile(0.25), q3: percentile(0.75),
    mad: median(values.map(value => Math.abs(value - center))), min: sorted[0], max: sorted.at(-1) };
}

export function summarizeCollections(output) {
  const protocol = JSON.parse(readFileSync(join(output, 'protocol.json'), 'utf8'));
  const rows = [];
  const processes = [];
  const sizes = new Map();
  for (const scope of protocol.scopes) for (const mode of protocol.modes) {
    for (const round of ['warmup', ...Array.from({ length: protocol.rounds }, (value, index) => index + 1)]) {
      const filename = scope + '-' + mode + '-round-' + round + '.txt';
      const lines = readFileSync(join(output, filename), 'utf8').split('\n');
      const measurements = lines.filter(line => line.startsWith('FUTUREPROOF_MEASUREMENT '));
      assert.equal(measurements.length, 1, filename);
      const resources = JSON.parse(measurements[0].slice('FUTUREPROOF_MEASUREMENT '.length));
      assert.equal(resources.exitCode, 0, filename);
      const reports = lines.filter(line => line.startsWith('FUTUREPROOF_COLLECTION ')).map(line => JSON.parse(line.slice('FUTUREPROOF_COLLECTION '.length)));
      assert.equal(reports.length, protocol.operationsPerProcess, filename);
      const seen = new Set();
      for (const report of reports) {
        assert.equal(report.scope, scope);
        assert.equal(report.mode, mode);
        assert.equal(report.checked, true);
        const workload = protocol.cases.find(entry => entry.id === report.case);
        assert(workload, filename);
        assert((workload.family === 'fold' ? ['reduce', 'scan'] : ['map', 'filter', 'flatten']).includes(report.operation));
        const repetitions = scope === 'compiled' ? workload.compiledRepetitions : workload.evaluatorRepetitions;
        assert.equal(report.repetitions, repetitions);
        const key = report.case + ':' + report.operation;
        assert(!seen.has(key), filename + ': duplicate ' + key);
        seen.add(key);
        const sizeKey = String(round) + ':' + key;
        if (sizes.has(sizeKey)) assert.equal(report.outputSize, sizes.get(sizeKey), filename + ': changed output size');
        else sizes.set(sizeKey, report.outputSize);
        const seconds = Number(report.nanoseconds) / 1e9;
        assert(Number.isFinite(seconds) && seconds > 0);
        if (round !== 'warmup') rows.push({ scope, mode, round, case: report.case, operation: report.operation,
          batchSeconds: seconds, repetitions, seconds: seconds / repetitions, outputSize: report.outputSize });
      }
      if (round !== 'warmup') processes.push({ scope, mode, round, ...resources });
    }
  }
  const summaries = [];
  const comparisons = [];
  for (const scope of protocol.scopes) for (const workload of protocol.cases) {
    for (const operation of workload.family === 'fold' ? ['reduce', 'scan'] : ['map', 'filter', 'flatten']) {
      const selected = mode => rows.filter(row => row.scope === scope && row.case === workload.id && row.operation === operation && row.mode === mode).toSorted((first, second) => first.round - second.round);
      for (const mode of protocol.modes) {
        const samples = selected(mode);
        assert.equal(samples.length, protocol.rounds);
        summaries.push({ scope, case: workload.id, operation, mode, secondsPerOperation: distribution(samples.map(row => row.seconds)),
          batchSeconds: distribution(samples.map(row => row.batchSeconds)), repetitions: samples[0].repetitions });
      }
      for (const [baseline, candidate] of [['native', 'sequential'], ['native', 'parallel256'], ['native', 'parallel4096'], ['sequential', 'parallel256'], ['sequential', 'parallel4096']]) {
        const before = selected(baseline).map(row => row.seconds);
        const after = selected(candidate).map(row => row.seconds);
        comparisons.push({ scope, case: workload.id, operation, baseline, candidate,
          ratio: median(before) / median(after), interval: pairedInterval(before, after) });
      }
    }
  }
  const processSummaries = protocol.scopes.flatMap(scope => protocol.modes.map(mode => {
    const samples = processes.filter(row => row.scope === scope && row.mode === mode);
    return { scope, mode, wallSeconds: distribution(samples.map(row => row.wallSeconds)),
      userSeconds: distribution(samples.map(row => row.userSeconds)), systemSeconds: distribution(samples.map(row => row.systemSeconds)),
      peakRssKiB: distribution(samples.map(row => row.peakRssKiB)) };
  }));
  const result = { schemaVersion: 1, completedAtUtc: new Date().toISOString(), measuredProcesses: processes.length,
    warmupProcesses: protocol.modes.length * protocol.scopes.length, operationSamples: rows.length,
    summaries, comparisons, processSummaries, rows, processes };
  writeFileSync(join(output, 'summary.json'), JSON.stringify(result, null, 2) + '\n');
  return result;
}
