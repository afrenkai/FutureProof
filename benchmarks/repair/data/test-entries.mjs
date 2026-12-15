import assert from 'node:assert/strict';
import test from 'node:test';
import { repairInputs } from './entries.mjs';

const cases = [{ id: 'fixed', prefix: 'before', suffix: 'after' }];
test('missing candidates remain explicit and an empty replacement stays a candidate', () => {
  assert.equal(repairInputs(cases, []).size, 0);
  assert.equal(repairInputs(cases, [{ id: 'fixed', replacement: '' }]).size, 1);
});
test('duplicate or unknown ids cannot silently replace or discard candidates', () => {
  assert.throws(() => repairInputs([...cases, ...cases], []), /Duplicate case id/u);
  assert.throws(() => repairInputs(cases, [{ id: 'fixed', replacement: 'first' }, { id: 'fixed', replacement: 'second' }]), /Duplicate candidate id/u);
  assert.throws(() => repairInputs(cases, [{ id: 'foreign', replacement: 'proof' }]), /Unknown candidate id/u);
});
test('empty evaluations are rejected', () => {
  assert.throws(() => repairInputs([], []), /at least one case/u);
});

test('case boundaries and replacement schemas are fixed', () => {
  assert.throws(() => repairInputs([{ id: 'fixed', suffix: 'after' }], []), /fixed prefix and suffix/u);
  assert.throws(() => repairInputs([{ ...cases[0], replacement_kind: 'declaration' }], []), /Unknown replacement kind/u);
  assert.throws(() => repairInputs(cases, [{ id: 'fixed', replacement: 7 }]), /replacement text/u);
  assert.throws(() => repairInputs([{ ...cases[0], id: '' }], []), /nonempty string id/u);
});
