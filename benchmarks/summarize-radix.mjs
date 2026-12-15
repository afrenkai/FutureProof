import { readFile, writeFile } from 'node:fs/promises';

function median(values) {
  return values.toSorted((left, right) => left - right)[1];
}

const configurations = ['dsl-1', 'dsl-2', 'dsl-4', 'dsl-8', 'native-1', 'native-2', 'native-4', 'native-8', 'monolithic-1', 'monolithic-8'];
const summary = { kind: 'curated_candidate_replay', holes: 8, candidatesPerHole: 2, leanThreads: 8, solverHeartbeats: 2000, liveModel: false, results: {} };
for (const configuration of configurations) {
  const runs = [];
  for (const round of [1, 2, 3]) {
    const stem = '.lake/benchmarks/radix/' + configuration + '-' + round;
    const timings = (await readFile(stem + '.time', 'utf8')).trim().split(/\s+/).map(Number);
    const log = await readFile(stem + '.log', 'utf8');
    const timing = configuration.startsWith('native')
      ? log.match(/^native holes: (\d+) ms; 8 solved/m)
      : [...log.matchAll(/^futureproof derive: (\d+) ms/gm)].at(-1);
    if (!timing) throw new Error('Missing completed proof timing: ' + configuration);
    runs.push({ wallSeconds: timings[0], cpuSeconds: timings[1] + timings[2], proofMilliseconds: Number(timing[1]) });
  }
  summary.results[configuration] = { medianWallSeconds: median(runs.map(run => run.wallSeconds)), medianCpuSeconds: median(runs.map(run => run.cpuSeconds)), medianProofMilliseconds: median(runs.map(run => run.proofMilliseconds)), runs };
}
await writeFile('.lake/benchmarks/radix/summary.json', JSON.stringify(summary, null, 2) + '\n');
for (const [configuration, result] of Object.entries(summary.results)) {
  console.log(configuration + ': ' + result.medianProofMilliseconds + ' ms proof; ' + result.medianWallSeconds + ' s process; ' + result.medianCpuSeconds.toFixed(3) + ' s CPU');
}
