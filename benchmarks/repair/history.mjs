import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from '../proof-statistics.mjs';

// Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, replayed on the Lake pin.
// Extract from the installed source so no solved target module is imported.
function source(file) {
  const lines = readFileSync(
    '.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/' + file + '.lean',
    'utf8',
  ).split('\n');
  return (first, last) => lines.slice(first - 1, last).join('\n');
}

function stirling(focus = false) {
  const take = source('Stirling');
  assert.match(take(113, 113), /#adaptation_note/);
  const ratio = take(108, 108).trim().slice('set r := '.length, -' with hr'.length);
  const sum = take(110, 110).trim().slice('suffices '.length, -' by'.length);
  const before = focus
    ? '  intro n r hr1\n  have hr : r = ' + ratio + ' := rfl'
    : '  intro n\n' + take(103, 112);
  const after = take(123, 123);
  const declarations = [
    [130, 142],
    [145, 148],
    [151, 151],
    [154, 159],
    [162, 163],
    [166, 171],
    [179, 186],
    [191, 199],
    [204, 213],
    [216, 220],
  ];
  return {
    namespace: 'Stirling',
    header: take(1, 97),
    input: focus ? 'series' : 'log_stirlingSeq_sdiff_le',
    domain: focus
      ? '∀ n : ℕ, let r := ' + ratio + '; r < 1 → ' + sum
      : '∀ n : ℕ, ' + take(102, 102).trim().split(' :=')[0],
    broken: [before, after].join('\n'),
    fixed: [before, take(116, 122), after].join('\n'),
    downstream: [
      ...(focus ? [take(101, 112) + '\n  exact series n hr1'] : []),
      ...declarations.map(([first, last]) => take(first, last).trim()),
    ],
    goal: take(224, 224).trim().split(' :=')[0],
    conclusion: take(225, 230),
  };
}

function root(lower = false) {
  const take = source('Pow/NthRootLemmas');
  const fixed = lower
    ? '  intro guess fuel hle n a\n' + take(41, 55)
    : '  intro n a guess fuel hlt\n' + take(109, 120);
  assert.match(fixed, /dsimp only/);
  const lowerFacts = [
    take(59, 60).replace(' : nthRoot', ' {n a : ℕ} : nthRoot').replace('nthRoot.pow_go_le', 'lowerBound'),
    'theorem pow_nthRoot_le {n a : ℕ} : n ≠ 0 ∨ a ≠ 0 → nthRoot n a ^ n ≤ a := pow_nthRoot_le_iff.mpr',
  ];
  const setup = lower ? take(1, 38) + '\n' + take(64, 128) : take(1, 105);
  return {
    namespace: 'Nat',
    header: setup + '\nopen Nat.nthRoot',
    input: lower ? 'lowerBound' : 'upperBound',
    domain: lower
      ? '∀ {guess fuel : ℕ}, guess ≤ fuel → ∀ n a : ℕ, go n a fuel guess ^ (n + 2) ≤ a'
      : '∀ {n a guess fuel : ℕ}, a < (guess + 1) ^ (n + 2) → a < (go n a fuel guess + 1) ^ (n + 2)',
    broken: fixed.replace('    dsimp only\n', ''),
    fixed,
    downstream: [
      ...(lower
        ? lowerFacts
        : [
            take(122, 128)
              .trim()
              .replace('nthRoot.lt_pow_go_succ', 'upperBound')
              .replace(' (hn', ' {n : ℕ} (hn'),
          ]),
      take(131, 141).trim().replace(' (hn', ' {n a b : ℕ} (hn'),
    ],
    goal: '∀ {n : ℕ}, n ≠ 0 → ∀ a : ℕ, nthRoot n (a ^ n) = a',
    conclusion: '  intro n hn a\n' + take(149, 151),
  };
}

const [directory, family] = process.argv.slice(2);
const modes = ['local', 'declarations', 'staged', 'factored'];
if (family === 'stirling') modes.push('focused', 'helper');
const indent = (text) => text.replace(/^/gm, '  ');
function document(task, mode, round, evidence) {
  const { header, input, domain, downstream, goal, conclusion } = task;
  const name = 'Replay' + round + mode;
  const facts = downstream.join('\n').replaceAll(/^theorem /gm, 'have ');
  const body = indent(facts) + '\n' + conclusion;
  const premise = `${input} : ${domain}`;
  const proof = `${premise} := by\n${evidence}`;
  const result = `theorem repaired : ${goal} :=`;
  const conditional = `(${premise}) : ${goal} := by\n${body}`;
  const layouts = {
    local: `${result} by\n${indent('have ' + proof)}\n${body}`,
    declarations: `theorem ${proof}\n${downstream.join('\n')}\n${result} by\n${conclusion}`,
    staged: `proof_stage repaired ${conditional}\nproof_finish repaired := by\n${evidence}`,
    factored: `private theorem stable ${conditional}\n${result} stable (by\n${evidence})`,
  };
  return [
    header
      .replace('\nmodule\n', '\nimport FutureProof\n')
      .replaceAll('public import', 'import')
      .replace('@[expose] public section', '')
      .replace('public section', ''),
    'namespace ' + name,
    'set_option maxHeartbeats 4000000',
    layouts[{ focused: 'staged', helper: 'factored' }[mode] ?? mode],
    '#check_proof_axioms repaired',
    '#check repaired',
    'end ' + name,
    'end ' + task.namespace,
    '',
  ].join('\n');
}

mkdirSync(directory, { recursive: true });
const rounds = modes.length * 2;
const rows = [];
for (let id = 0; id <= rounds; id++) {
  for (let slot = 0; slot < modes.length; slot++) {
    const mode = modes[(id + slot) % modes.length];
    const task = {
      stirling: () => stirling(mode === 'focused' || mode === 'helper'),
      root,
      lower: () => root(true),
    }[family]();
    rows.push({
      id,
      mode,
      initial: document(task, mode, id, task.broken),
      retry: document(task, mode, id, task.fixed),
    });
  }
}
if (process.argv[4] !== 'report') {
  writeFileSync(join(directory, 'edits.jsonl'), rows.map((row) => JSON.stringify(row)).join('\n') + '\n');
}

function summarize(samples) {
  const ms = Object.fromEntries(modes.map((mode) => [mode, median(samples[mode])]));
  const comparisons = modes
    .filter((mode) => mode === 'staged' || mode === 'focused')
    .flatMap((target) =>
      modes
        .filter((mode) => mode !== target)
        .map((mode) => ({
          target,
          baseline: mode,
          speedup: ms[mode] / ms[target],
          ...pairedInterval(samples[mode], samples[target]),
        })),
    );
  return { ms, comparisons };
}

if (process.argv[4] === 'report') {
  const timings = readFileSync(join(directory, 'times.jsonl'), 'utf8').trim().split('\n').map(JSON.parse);
  assert.equal(timings.length, rows.length * 2);
  const samples = () => Object.fromEntries(modes.map((mode) => [mode, []]));
  const correction = samples();
  const cycle = samples();
  for (const [index, { id, mode }] of rows.entries()) {
    const broken = timings[index * 2];
    const fixed = timings[index * 2 + 1];
    assert.deepEqual([broken.mode, broken.id, broken.passed], [mode, id, false], JSON.stringify(broken));
    const failure = family === 'stirling' ? /`grind` has failed/ : /`split_ifs` failed/;
    assert.match(broken.error, ['staged', 'focused'].includes(mode) ? /dsl.proof_failed.*binding/ : failure);
    assert.deepEqual([fixed.mode, fixed.id, fixed.passed], [mode, id, true], JSON.stringify(fixed));
    if (id === 0) continue;
    correction[mode].push(fixed.ns / 1e6);
    cycle[mode].push((fixed.ns + broken.ns) / 1e6);
  }
  const report = { family, rounds, warmups: 1, correction: summarize(correction), cycle: summarize(cycle) };
  writeFileSync(join(directory, 'summary.json'), JSON.stringify(report, null, 2) + '\n');
  console.log(report.correction.ms, report.cycle.ms);
}
