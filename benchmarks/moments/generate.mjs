import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import assert from 'node:assert/strict';

const output = process.argv[2];
const maxDegree = Number(process.argv[3] ?? 32);
assert(Number.isSafeInteger(maxDegree) && maxDegree >= 2, 'At least two jobs are needed to measure overlap');
mkdirSync(output, { recursive: true });

function symmetricMoment(degree) {
  const terms = [];
  let coefficient = 1n;
  for (let power = 0; power <= degree; power++) {
    if (power % 2 === 0) {
      const factors = [];
      if (coefficient > 1n) factors.push(coefficient);
      if (degree > power) factors.push('x^' + (degree - power));
      if (power) factors.push('h^' + power);
      terms.push(factors.join(' * '));
    }
    coefficient = coefficient * BigInt(degree - power) / BigInt(power + 1);
  }
  return {
    name: 'moment' + degree,
    goal: `∀ x h : Int, (x+h)^${degree} + (x-h)^${degree} = 2 * (${terms.join(' + ')})`,
  };
}

const identities = Array.from({ length: maxDegree }, (element, index) => symmetricMoment(index + 1));
const moments = identities.map(({ name }, index) => ({ name, degree: index + 1, goal: 'Moments.' + name }));
writeFileSync(join(output, 'Moments.lean'), ['import Lean', 'namespace Moments',
  ...identities.map(({ name, goal }) => `def ${name} : Prop := ${goal}`), 'end Moments', ''].join('\n'));
const conclusion = moments.map(({ goal }) => '(' + goal + ')').join(' ∧\n    ');
const tuple = '⟨' + moments.map(({ name }) => name).join(', ') + '⟩';
const evidence = goal => 'by unfold ' + goal + '; grind';
const header = 'theorem momentTable :\n    ' + conclusion + ' := ';
function write(mode, body) {
  writeFileSync(join(output, mode + '.lean'), `import FutureProof
import BenchmarkFixtures.ProofTiming
import Moments
${mode === "trace" || mode === "compactTrace" ? "import Trace" : ""}
open FutureProof
set_option maxHeartbeats 2000000
#proof_timer_start
${body}
#check_proof_axioms momentTable
#proof_timer_finish
`);
}

const lemmas = moments.map(({ name, goal }) => `theorem ${name} : ${goal} := ${evidence(goal)}`);
write('declarations', [...lemmas, header + tuple].join('\n'));
write('reverse', [...lemmas.toReversed(), header + tuple].join('\n'));
const locals = moments.map(({ name, goal }) => `  have ${name} : ${goal} := ${evidence(goal)}`);
write('local', [header + 'by', ...locals, '  exact ' + tuple].join('\n'));

function block(proof) {
  const bindings = moments.map(({ name, goal, degree }) => `  const ${name} : ${goal} from ${proof(goal, degree)};`);
  return ['proof {', ...bindings, '  ' + tuple, '}'].join('\n');
}
write('futureproof', header + block(goal => '(' + evidence(goal) + ')'));
const fills = moments.map(({ name, goal }) => `  ${name} from (${evidence(goal)});`);
write('repair', 'proof_fill\nproof_theorem momentTable() :\n    ' + conclusion + ' := ' +
  block(() => 'hole') + ' with {\n' + fills.join('\n') + '\n}');
const trace = header + block((goal, degree) => `(timedEvidence ${degree} (${evidence(goal)}))`);
write('trace', trace);

function compactRepair(traced) {
  const obligations = moments.map(({ name, goal }) => '  ' + name + ' : ' + goal + ';');
  const replacements = moments.map(({ name, goal, degree }) => {
    const proof = '(' + evidence(goal) + ')';
    return '  ' + name + ' from ' + (traced ? '(timedEvidence ' + degree + ' ' + proof + ')' : proof) + ';';
  });
  return ['proof_fill', 'proof_theorem momentTable() :', '    ' + conclusion + ' := proof {',
    ...obligations, '  ' + tuple, '} with {', ...replacements, '}'].join('\n');
}
write('compact', compactRepair(false));
write('compactTrace', compactRepair(true));

if (process.argv[4] === 'edits') {
  const target = Math.floor(maxDegree / 2) - 1;
  const input = moments[target];
  const stable = moments.filter(moment => moment !== input);
  const fixed = stable.map(({name, goal}) => `  ${name} : ${goal} := (${evidence(goal)});`);
  const outline = ['proof_theorem momentTable() :', '    ' + conclusion + ' := proof {',
    `  ${input.name} : ${input.goal};`, ...fixed, '  ' + tuple, '}'].join('\n');
  const candidate = ' with {\n' + fills[target] + '\n}';
  write('staged', 'proof_stage\n' + outline + '\nproof_finish momentTable' + candidate);
  write('ordinary', 'proof_fill\n' + outline + candidate);
  write('last', [...lemmas.filter((lemma, index) => index !== target), lemmas[target], header + tuple].join('\n'));
}

if (process.argv[4] === 'retry') {
  assert.equal(maxDegree, 32);
  const inputs = [8, 16, 24, 32];
  const facts = moments.map(({name, goal, degree}) =>
    `  ${name} : ${goal} := ${inputs.includes(degree) ? 'hole' : '(' + evidence(goal) + ')'};`);
  const stage = ['proof_stage', 'proof_theorem momentTable() :', '    ' + conclusion + ' := proof {',
    ...facts, '  ' + tuple, '}'].join('\n');
  const command = (kind, degrees) => [kind + ' momentTable with {',
    ...degrees.map(degree => fills[degree - 1]), '}'].join('\n');
  write('retained', [stage, command('proof_try', inputs.filter(degree => degree !== 16)),
    command('proof_finish', [16])].join('\n'));
  write('recheck', stage + '\n' + command('proof_finish', inputs));
  write('last', [...lemmas.filter((lemma, index) => index !== 15), lemmas[15], header + tuple].join('\n'));
}
