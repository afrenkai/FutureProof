import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const lines = readFileSync('tests/Frontend/DiagnosticRanges.lean.in', 'utf8').split('\n');
const diagnostics = readFileSync(0, 'utf8').trim().split('\n').map(line => JSON.parse(line))
  .filter(message => message.severity === 'error')
  .map(message => JSON.parse(message.data))
  .sort((first, second) => first.line - second.line);

const ranges = diagnostics.map(({ code, backend, line, column, endLine, endColumn }) => {
  assert.equal(backend, null);
  assert.equal(endLine, line);
  const highlighted = [...lines[line - 1]].slice(column, endColumn).join('');
  return [line, code, highlighted];
});
assert.deepEqual(ranges, [
  [5, 'dsl.type_mismatch', '"é"'],
  [6, 'dsl.universe_arity', 'Nat'],
  [7, 'dsl.interface_required', '3'],
  [10, 'dsl.type_mismatch', '"é"'],
  [12, 'dsl.type_mismatch', 'vec<1>'],
  [13, 'dsl.missing_implementation', 'len(true)'],
  [14, 'dsl.termination', lines[13]],
]);
console.log('Diagnostic codes and source ranges passed.');
