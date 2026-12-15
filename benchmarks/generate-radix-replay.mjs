import { mkdir, readFile, writeFile } from 'node:fs/promises';

function balanced(items, combine) {
  if (items.length === 1) return items[0];
  const middle = Math.floor(items.length / 2);
  return combine(balanced(items.slice(0, middle), combine), balanced(items.slice(middle), combine));
}

const output = '.lake/benchmarks/radix/';
await mkdir(output, { recursive: true });
const { holes, definitionModule } = JSON.parse(await readFile('benchmarks/radix-holes.json', 'utf8'));
const goal = balanced(holes.map(hole => `(${hole.goal})`), (left, right) => `(${left} ∧ ${right})`);
const alternatives = holes.map(({ broken, solution }) => `any { using (${broken}); using (${solution}); }`);
const candidates = alternatives.map(recipe => `(set_option futureproof.parallel false in derive { ${recipe} })`);
const recipes = balanced(alternatives, (left, right) => `all { ${left}; ${right}; }`);
const monolithic = balanced(candidates, (left, right) => `And.intro (${left}) (${right})`);

function replay(proof) {
  return `import FutureProof
import ${definitionModule}
import BenchmarkFixtures.HoleReplay
open FutureProof RadixPass ProofHoleBench

theorem radixPassCorrect : ${goal} :=
  ${proof}

#check_proof_axioms radixPassCorrect
`;
}

const parallel = replay(`derive { ${recipes} }`);
await writeFile(output + 'RadixHoles.lean', parallel);
await writeFile(output + 'RadixNative.lean', replay(`native_holes [\n${candidates.join(',\n')}\n]`));
await writeFile(output + 'RadixMonolithic.lean', replay(`derive { using (${monolithic}) }`));

const prompts = holes.map(({ id, goal, broken }) =>
  JSON.stringify({ id, imports: [definitionModule], namespace: 'RadixPass', goal, broken }));
await writeFile(output + 'radix-prompts.jsonl', prompts.join('\n') + '\n');

const rejected = holes.map(({ broken, goal }) => `#check_failure ((${broken}) : ${goal})`);
await writeFile(output + 'ReplayChecks.lean', `${parallel}
${rejected.join('\n')}

example : (∀ n : Nat, n = n) ∧ (∀ n : Nat, n + 0 = n) := native_holes [fun n => rfl, fun n => rfl]
#check_failure (native_holes [fun n => rfl] : (∀ n : Nat, n = n) ∧ (∀ n : Nat, n = n))
#check_failure (native_holes [fun n => Nat.le_refl n] : ∀ n : Nat, n < n)
`);
