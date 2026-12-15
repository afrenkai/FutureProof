import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { repairInputs } from './entries.mjs';

const directory = path.dirname(fileURLToPath(new URL('../cases.jsonl', import.meta.url)));
async function entries(name) {
  return (await readFile(path.join(directory, name), 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
}
test('the recipe audit uses the same fixed declarations for oracle and broken controls', async () => {
  const cases = await entries('cases.jsonl');
  const oracle = await entries('oracle.jsonl');
  const broken = await entries('broken.jsonl');
  assert.equal(cases.length, 8);
  assert.deepEqual(oracle.map(entry => entry.id), cases.map(entry => entry.id));
  assert.deepEqual(broken.map(entry => entry.id), cases.map(entry => entry.id));
  assert.equal(repairInputs(cases, oracle).size, 8);
  assert.equal(repairInputs(cases, broken).size, 8);
  assert(cases.every(entry => entry.prefix.includes('import BenchmarkFixtures.RadixPass') && entry.prefix.includes('set_option futureproof.parallel false')));
  assert(cases.every(entry => entry.prefix.includes('proof_theorem repairedCase(') && entry.suffix.trim() === '}'));
  assert(oracle.every(entry => !/\b(sorry|admit|axiom|unsafe|race|any)\b/u.test(entry.replacement)));
  assert(oracle.every((entry, index) => entry.replacement !== broken[index].replacement));
});
