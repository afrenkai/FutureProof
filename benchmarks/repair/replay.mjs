import { median, pairedInterval } from '../proof-statistics.mjs';
import { spawnSync } from 'node:child_process';
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';

const directory = process.argv[2];
mkdirSync(directory, { recursive: true });
const write = (name, rows) =>
  writeFileSync(join(directory, name), rows.map((row) => JSON.stringify(row)).join('\n') + '\n');
const menu = [
  'rfl',
  'simp',
  'omega',
  'grind',
  'decide',
  'simp_all',
  'bv_decide',
  'simp [List.reverse_append]',
];
function goals(n) {
  const m = 1 + ((n * 7) % 13);
  return [
    `∀ x : Int, (x + ${n}) * (x - ${n}) = x * x - ${n * n}`,
    `∀ a b : Nat, a + ${n} ≤ b → a + ${Math.floor(n / 2)} ≤ b`,
    `∀ xs : List Nat, (xs ++ [${n}, ${m}]).reverse = [${m}, ${n}] ++ xs.reverse`,
    `∀ x : BitVec 8, (x ^^^ ${n}) ^^^ ${n} = x`,
    `∀ a b : Nat, a = ${n} → b = a + ${m} → b * a = ${n * (n + m)}`,
  ];
}
const cases = Array.from({ length: 100 }, (value, index) => {
  const expressions = goals(index + 1);
  const claims = expressions.map((goal, position) => expressions[(position + index) % expressions.length]);
  const prompt = [
    'Repair five separate Lean 4 proofs. Each failed at exact True.intro (type mismatch).',
    'For each target give your best tactic and a different backup. Each tactic must close the goal alone.',
    'Choose only from this list: ' + menu.join(' | '),
    'Output exactly five lines, in order, each formatted as tactic ; backup. No numbering, markdown or explanations.',
    ...claims.map((goal, position) => position + 1 + '. ' + goal),
  ].join('\n');
  return { id: index + 1, claims, prompt };
});
if (process.argv[3] === 'audit') write('requests.jsonl', cases);

const failure = 'exact True.intro';
const header = ['import FutureProof', 'open FutureProof', 'set_option maxHeartbeats 2000000'];
const read = (name) =>
  readFileSync(join(directory, name), 'utf8')
    .trim()
    .split('\n')
    .map((line) => JSON.parse(line));
function auditMenu() {
  const results = [];
  for (let offset = 0; offset < cases.length; offset += 10) {
    const lines = [...header];
    const trials = [];
    for (const { id, claims } of cases.slice(offset, offset + 10)) {
      claims.forEach((claim, position) => {
        for (const tactic of [failure, ...menu]) {
          const label = 'trial' + trials.length;
          trials.push({ id, position, tactic });
          lines.push('theorem ' + label + ' : ' + claim + ' := by ' + tactic, '#check_proof_axioms ' + label);
        }
      });
    }
    lines.push('#check True.intro');
    const source = join(directory, 'Trial.lean');
    writeFileSync(source, lines.join('\n') + '\n');
    const test = spawnSync('lean', ['-j12', '-DmaxErrors=3000', '--json', source], {
      encoding: 'utf8',
      timeout: 120000,
      maxBuffer: 32 * 1024 ** 2,
    });
    assert.equal(test.status, 1, String(test.error ?? test.stderr));
    assert(test.stdout.includes('True.intro : True'), 'incomplete Lean audit');
    const errors = new Set();
    for (const line of test.stdout.trim().split('\n')) {
      const diagnostic = JSON.parse(line);
      if (diagnostic.severity !== 'error') continue;
      const index = Math.floor((diagnostic.pos.line - header.length - 1) / 2);
      assert(trials[index], line);
      errors.add(index);
    }
    trials.forEach((trial, index) => {
      if (trial.tactic === failure) assert(errors.has(index), JSON.stringify(trial));
      results.push({ ...trial, passed: !errors.has(index) });
    });
    console.log('Audited', results.length, 'tactic applications');
  }
  write('audit.jsonl', results);
}
if (process.argv[3] === 'audit') auditMenu();

function suggestions(text) {
  const lines = text
    .split('\n')
    .map((line) => line.trim())
    .filter((line) => line.includes(';'));
  return Array.from({ length: 5 }, (value, index) => {
    const line = lines[index]?.replace(/^\d+[.)]\s*/, '').replaceAll('`', '') ?? '';
    const pair = line.split(';').map((part) => part.trim());
    return [0, 1].map((rank) => (menu.includes(pair[rank]) ? pair[rank] : failure));
  });
}

const modes = ['local', 'declarations', 'last', 'retained'];
function document(mode, id, facts, retry) {
  const label = 'Replay' + id + mode;
  const source = [...header, 'namespace ' + label];
  const conclusion = facts.map((item) => '(' + item.claim + ')').join(' ∧ ');
  const tuple = '⟨' + facts.map((item) => item.name).join(', ') + '⟩';
  const evidence = (item) => (retry && !item.passed ? item.backup : item.first);
  const binding = (item) => item.name + ' : ' + item.claim + ' := by ' + evidence(item);
  const result = 'theorem repaired : ' + conclusion + ' := ';
  if (mode === 'retained') {
    source.push(
      'proof_stage',
      'proof_theorem repaired() : ' + conclusion + ' := proof {',
      ...facts.map((item) => '  ' + item.name + ' : ' + item.claim + ';'),
      '  ' + tuple,
      '}',
      'proof_try repaired with {',
      ...facts.map((item) => '  ' + item.name + ' from (by ' + item.first + ');'),
      '}',
      'proof_finish repaired with {',
    );
    if (retry)
      for (const item of facts.filter((item) => !item.passed)) {
        source.push('  ' + item.name + ' from (by ' + item.backup + ');');
      }
    source.push('}');
  } else if (mode === 'local') {
    source.push(result + 'by', ...facts.map((item) => '  have ' + binding(item)), '  exact ' + tuple);
  } else {
    const order = mode === 'last' ? facts.toSorted((a, b) => Number(b.passed) - Number(a.passed)) : facts;
    source.push(...order.map((item) => 'theorem ' + binding(item)), result + tuple);
  }
  return [...source, '#check_proof_axioms repaired', '#check repaired', 'end ' + label, ''].join('\n');
}

function prepareReplay(outputs, fallback = false) {
  const audit = read('audit.jsonl');
  const checked = new Map(
    audit.map((item) => [[item.id, item.position, item.tactic].join('/'), item.passed]),
  );
  assert.equal(checked.size, cases.length * 5 * (menu.length + 1));
  const files = [];
  const decisions = [];
  for (const [index, output] of outputs.entries()) {
    const { id, claims } = cases[index];
    assert.equal(output.id, id);
    const choices = suggestions(output.text);
    const facts = claims.map((claim, position) => {
      const [first, suggestion] = choices[position];
      const backup = fallback ? 'grind' : suggestion;
      const valid = (tactic) => checked.get([id, position, tactic].join('/'));
      const passed = valid(first);
      const solved = passed || valid(backup);
      return { id, position, name: 'fact' + position, claim, first, backup, passed, solved };
    });
    decisions.push(...facts);
    const hasNewEvidence = facts.some((item) => !item.passed && item.first !== item.backup);
    for (let slot = 0; slot < modes.length; slot++) {
      const mode = modes[(index + slot) % modes.length];
      const initial = document(mode, id, facts, false);
      const retry = hasNewEvidence ? document(mode, id, facts, true) : initial;
      files.push({ id, mode, initial, retry });
    }
  }
  write('decisions.jsonl', decisions);
  write('files.jsonl', files);
}
if (process.argv[3] === 'prepare') prepareReplay(read('answers.jsonl'), process.argv[4] === 'grind');
if (process.argv[3] === 'smoke') {
  prepareReplay(cases.slice(0, 4).map(({ id }) => ({ id, text: claimsForTest(id) })));
}
function claimsForTest(id) {
  return Array.from(
    { length: 5 },
    (value, position) =>
      [
        'grind ; simp',
        'omega ; grind',
        'simp ; simp [List.reverse_append]',
        'bv_decide ; grind',
        'omega ; simp_all',
      ][(position + id - 1) % 5],
  ).join('\n');
}

if (process.argv[3] === 'control') {
  write(
    'control.jsonl',
    cases.map(({ id, claims }) => {
      const facts = claims.map((claim, position) => ({ claim, name: 'fact' + position, first: 'grind' }));
      const initial = document('declarations', id, facts, false);
      return { id, mode: 'grind', initial, retry: initial };
    }),
  );
}

function report() {
  const outputs = read('answers.jsonl');
  const decisions = read('decisions.jsonl');
  const measurements = read('measurements.jsonl');
  const control = read('control-results.jsonl');
  assert.equal(outputs.length, cases.length);
  assert.equal(control.length, cases.length);
  assert.equal(decisions.length, cases.length * 5);
  const budgets = [10, 30, 60, 300];
  const results = {};
  const durations = {};
  for (const mode of [...modes, 'grind']) {
    const strategy = mode === 'grind' ? control : measurements.filter((row) => row.mode === mode);
    const totals = [];
    const retries = [];
    const solved = [];
    const solves = [];
    let time = 0;
    let generation = 0;
    let attempts = 0;
    let firstPass = 0;
    for (const { id, batch, batch_seconds } of outputs) {
      if (mode !== 'grind' && batch === id - 1) generation += batch_seconds;
      const rows = strategy.filter((row) => row.id === id);
      assert(rows.length === 1 || rows.length === 2);
      assert(!rows[0].passed || rows.length === 1);
      const seconds = rows.reduce((sum, row) => sum + row.ns / 1e9, 0);
      if (rows.length === 2) retries.push(rows[1].ns / 1e6);
      totals.push(seconds);
      time += seconds;
      attempts += rows.length;
      firstPass += Number(rows[0].passed);
      if (rows.at(-1).passed) {
        solved.push(time);
        solves.push(time + generation);
      }
    }
    const atBudget = (times) =>
      Object.fromEntries(budgets.map((limit) => [limit, times.filter((t) => t <= limit).length]));
    durations[mode] = totals;
    results[mode] = {
      firstPass,
      solved: solved.length,
      attempts,
      checkingSeconds: time,
      generationSeconds: generation,
      retryCount: retries.length,
      medianRetryMs: retries.length ? median(retries) : null,
      medianCheckMs: median(totals) * 1000,
      checkerOnly: atBudget(solved),
      withGeneration: atBudget(solves),
    };
  }
  const comparisons = modes
    .filter((mode) => mode !== 'retained')
    .map((mode) => ({
      mode,
      speedup: median(durations[mode]) / median(durations.retained),
      ...pairedInterval(durations[mode], durations.retained),
    }));
  for (const mode of modes) {
    assert.equal(results[mode].attempts, results.local.attempts, mode);
  }
  const summary = {
    groups: cases.length,
    claims: decisions.length,
    malformed: decisions.filter((row) => row.first === failure).length,
    malformedBackups: decisions.filter((row) => row.backup === failure).length,
    repeatedChoices: decisions.filter((row) => row.first === row.backup).length,
    primarySolved: decisions.filter((row) => row.passed).length,
    eitherSolved: decisions.filter((row) => row.solved).length,
    results,
    comparisons,
  };
  writeFileSync(join(directory, 'summary.json'), JSON.stringify(summary, null, 2) + '\n');
  console.log(summary);
}
if (process.argv[3] === 'report') report();

if (process.argv[3] === 'project') {
  const rows = read('project-answers.jsonl');
  const requests = read('project.jsonl');
  assert.equal(rows.length, requests.length);
  const batches = Map.groupBy(rows, (row) => row.batch);
  const candidates = rows.map(({ id, text }, index) => {
    assert.equal(id, requests[index].id);
    const block = text.match(/<proof>([\s\S]*?)<\/proof>/);
    const replacement = block ? block[1].trim() : '';
    const elapsed_seconds = rows[index].batch_seconds / batches.get(rows[index].batch).length;
    return { id, replacement, elapsed_seconds };
  });
  write('project-candidates.jsonl', candidates);
}
