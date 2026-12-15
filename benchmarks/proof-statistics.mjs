export function median(values) {
  const sorted = values.toSorted((first, second) => first - second);
  const middle = Math.floor(sorted.length / 2);
  return sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2;
}

export function pairedInterval(baseline, parallel) {
  let state = 1729;
  const ratios = [];
  for (let repetition = 0; repetition < 10000; repetition += 1) {
    const baselineDraw = [];
    const parallelDraw = [];
    for (let draw = 0; draw < baseline.length; draw += 1) {
      state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
      const index = Math.floor((state / 4294967296) * baseline.length);
      baselineDraw.push(baseline[index]);
      parallelDraw.push(parallel[index]);
    }
    ratios.push(median(baselineDraw) / median(parallelDraw));
  }
  ratios.sort((first, second) => first - second);
  return { lower: ratios[250], upper: ratios[9749], method: 'paired percentile bootstrap, 10000 resamples, fixed seed 1729' };
}
