import assert from 'node:assert/strict';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const [project, outputDirectory] = process.argv.slice(2);
if (!project || !outputDirectory) throw new Error('Expected project and test output directory');
await mkdir(outputDirectory, { recursive: true });
const directory = path.join(project, 'benchmarks/repair');
async function run(script, args) {
  const caseOption = args.indexOf('--cases');
  const casePath = caseOption >= 0 ? args[caseOption + 1] : path.join(directory, 'cases.jsonl');
  const timeout = script === 'check.mjs'
    ? 30000 + (await jsonLines(casePath)).length * 60000
    : 180000;
  const workers = script === 'check.mjs' ? ['--workers', '4', '--origin', 'fixture'] : [];
  const result = spawnSync(process.execPath, [path.join(directory, script), ...args, ...workers], {
    cwd: project, encoding: 'utf8', timeout, maxBuffer: 16 * 1024 * 1024,
  });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stdout + result.stderr);
  process.stdout.write(result.stdout);
}
async function jsonLines(filename) {
  return (await readFile(filename, 'utf8')).split('\n').filter(Boolean).map(JSON.parse);
}
const casePath = path.join(outputDirectory, 'cases.jsonl');
await run('prepare.mjs', [project, path.join(directory, 'fixtures/TypedHoles.lean'), casePath]);
const cases = await jsonLines(casePath);
assert.equal(cases.length, 40);
assert(cases.every(entry => !JSON.stringify(entry.draft).includes("invocation")));
assert(cases.every(entry => entry.replacement_kind === 'replacements' && entry.prefix.includes('éπ')));
assert(cases.every(entry => !entry.prefix.includes('#proof_task_json') && !entry.suffix.includes('#proof_task_json')));
const pair = cases.find(entry => entry.draft.name === 'pair');
assert(pair.draft.nodes.some(node => node.path.join() === '0,0,0' && node.context.some(fact => fact.name === 'hp')));
const effect = cases.find(entry => entry.draft.name === 'ioAction');
assert(effect.draft.nodes.every(node => node.goal === 'io[nat]'));
const sum = cases.find(entry => entry.draft.name === 'sum');
assert(sum.draft.nodes.some(node => node.context.some(fact => fact.name === 'sum' && fact.isRecursive)));
assert(cases.find(entry => entry.draft.name === 'localProof').draft.isLocal);
const decrease = cases.find(entry => entry.draft.name === 'missingDecrease');
assert(decrease.draft.nodes.some(node => node.path.join() === '1' && node.goal === '((value - 1) < value)' && node.status === 'open'));
assert(decrease.draft.nodes[decrease.draft.result].status === 'waiting');
const measured = cases.find(entry => entry.draft.name === 'measuredCountdown');
assert(measured.prefix.includes('decreases(value)'));
assert(measured.draft.nodes.some(node => node.context.some(fact => fact.name === 'measuredCountdown' && fact.isRecursive)));

const mutual = cases.find(entry => entry.draft.name === 'mutualEven, mutualOdd');
assert.equal(mutual.draft.declarationKind, 'function_group');
const mutualHoles = mutual.draft.nodes.filter(node => node.status === 'open');
assert.deepEqual(mutualHoles.map(node => node.path), [[0, 0, 0, 0], [1, 0, 0, 0]]);
assert(mutualHoles.every(node => node.goal === 'bool' && node.context.filter(fact => fact.isRecursive).length === 2));
assert(mutual.audit.includes('#check_proof_axioms _root_.RepairTasks.mutualEven'));
assert(mutual.audit.includes('#check_proof_axioms _root_.RepairTasks.mutualOdd'));
const mutualDecrease = cases.find(entry => entry.draft.name === 'mutualMeasuredA, mutualMeasuredB');
assert(mutualDecrease.draft.nodes.some(node => node.path.join() === '1,1' && node.goal === '((value - 1) < value)' && node.status === 'open'));

const measureExpression = cases.find(entry => entry.draft.name === 'measureExpression');
assert(measureExpression.draft.nodes.some(node => node.name === 'measure' && node.path.join() === '2' && node.goal === 'nat' && node.status === 'open'));
const wrongMeasureExpression = cases.find(entry => entry.draft.name === 'wrongMeasureExpression');
assert(wrongMeasureExpression.draft.nodes.some(node => node.name === 'measure' && node.path.join() === '2' && node.goal === 'nat' && node.status === 'failed' && node.context.some(fact => fact.name === 'value' && fact.type === 'nat')));
const qualifiedCount = cases.find(entry => entry.draft.name === 'Functions.qualifiedCount');
assert(qualifiedCount.draft.nodes.some(node => node.context.some(fact => fact.name === 'qualifiedCount' && fact.isRecursive)));
assert(qualifiedCount.audit.includes('#check_proof_axioms _root_.RepairTasks.Functions.qualifiedCount'));
const absoluteResult = cases.find(entry => entry.draft.name === '_root_.RepairAbsolute.absoluteResult');
assert.equal(absoluteResult.audit, '#check_proof_axioms _root_.RepairAbsolute.absoluteResult');

const combinedHeader = cases.find(entry => entry.draft.name === 'combinedHeader');
const combinedHoles = combinedHeader.draft.nodes.filter(node => node.status === 'open');
assert.deepEqual(combinedHoles.map(node => node.path), [[0, 0, 0], [2, 0, 0], [2, 1, 0]]);
assert(combinedHoles.every(node => node.goal === 'nat' && node.parents.length === 0 && node.waitingOn.length === 0));
assert.deepEqual(combinedHeader.draft.nodes[combinedHeader.draft.result].waitingOn, combinedHoles.map(node => node.index));
const returnedHeader = cases.find(entry => entry.draft.name === 'returnedHeader');
const returnedMeasure = returnedHeader.draft.nodes.find(node => node.path.join() === '2');
assert(returnedMeasure.context.some(fact => fact.name === 'value' && fact.type === 'nat'));
assert(returnedMeasure.context.every(fact => fact.type !== 'Unit'));
const mutualHeader = cases.find(entry => entry.draft.name === 'headerEven, headerOdd');
assert.deepEqual(mutualHeader.draft.nodes.filter(node => node.status === 'open').map(node => node.path), [[0, 0, 0, 0], [0, 2], [1, 0, 0, 0], [1, 2]]);
const structuralHeader = cases.find(entry => entry.draft.name === 'structuralHeader');
assert(structuralHeader.draft.nodes.some(node => node.path.join() === '2' && node.goal === 'list[nat]' && node.status === 'open'));

const missingDisplay = cases.find(entry => entry.draft.name === 'missingDisplay');
const interfaceFailure = missingDisplay.draft.nodes.find(node => node.status === 'failed');
assert.equal(interfaceFailure.goal, 'str');
assert.equal(interfaceFailure.diagnostic.code, 'dsl.missing_implementation');
assert.equal(interfaceFailure.diagnostic.requiredInterface, 'RepairTasks.RequiredDisplay(nat)');
assert.equal(interfaceFailure.diagnostic.expectedType, 'str');
assert.equal(interfaceFailure.diagnostic.backend, null);
assert(JSON.parse(missingDisplay.diagnostics).some(diagnostic => diagnostic.requiredInterface === 'RepairTasks.RequiredDisplay(nat)'));

const ambiguousDisplay = cases.find(entry => entry.draft.name === 'ambiguousDisplay');
const ambiguousFailure = ambiguousDisplay.draft.nodes.find(node => node.status === 'failed');
assert.equal(ambiguousFailure.goal, 'str');
assert.equal(ambiguousFailure.diagnostic.code, 'dsl.type_annotation_required');
assert.equal(ambiguousFailure.diagnostic.requiredInterface, 'RepairTasks.RequiredDisplay(list[unresolved])');
assert.equal(ambiguousFailure.diagnostic.expectedType, 'str');

const jointEvidence = cases.find(entry => entry.draft.name === 'jointEvidence');
const jointTasks = jointEvidence.draft.nodes.filter(node => node.status === 'open');
assert.deepEqual(jointTasks.map(node => node.path), [[0, 0, 0], [1]]);
assert.deepEqual(jointEvidence.draft.nodes[jointEvidence.draft.result].waitingOn, jointTasks.map(node => node.index));

const sharedEvidence = cases.find(entry => entry.draft.name === 'sharedEvidence');
const sharedSites = sharedEvidence.draft.nodes.filter(node => node.checks.length);
assert.equal(sharedSites.length, 1);
assert.deepEqual(sharedSites[0].path, [1]);
assert.deepEqual(sharedSites[0].checks.map(check => check.goal), ['((value - 1) < value)', '((value - 2) < value)']);
assert(sharedSites[0].checks.every(check => check.status === 'open'));
assert(!JSON.stringify(sharedEvidence.draft).includes('nativeDraftHole'));

const mutualShared = cases.find(entry => entry.draft.name === 'mutualSharedA, mutualSharedB');
assert.equal(mutualShared.draft.nodes.find(node => node.path.join() === '0,1').checks.length, 2);
assert.equal(mutualShared.draft.nodes.find(node => node.path.join() === '1,1').checks.length, 1);
for (const node of mutualShared.draft.nodes) {
  for (const check of node.checks) {
    assert(check.context.every(fact => fact.node === null || mutualShared.draft.nodes[fact.node]));
  }
}

const firstOnlyEvidence = cases.find(entry => entry.draft.name === 'firstOnlyEvidence');
const inconsistentEvidence = firstOnlyEvidence.draft.nodes.find(node => node.path.join() === '1');
assert.equal(inconsistentEvidence.status, 'failed');
assert.equal(inconsistentEvidence.checks.length, 2);
assert(inconsistentEvidence.checks.some(check => check.status === 'checked'));
assert(inconsistentEvidence.checks.some(check => check.status === 'failed'));

const automaticShared = cases.find(entry => entry.draft.name === 'automaticShared');
const automaticTarget = automaticShared.draft.nodes.find(node => node.path.join() === '1');
assert.equal(automaticTarget.status, 'open');
assert.equal(automaticTarget.repairKind, 'FutureProof.missingEvidence');
assert.equal(automaticTarget.checks.length, 2);
assert(automaticTarget.checks.some(check => check.status === 'checked'));
assert(automaticTarget.checks.some(check => check.status === 'open'));
assert.equal(automaticTarget.diagnostic.code, 'dsl.missing_recursion_proof');
assert(automaticShared.draft.nodes.some(node => node.path.join() === '0,1,0' && node.status === 'open'));
const automaticJoint = cases.find(entry => entry.draft.name === 'automaticJoint');
const automaticJointMeasure = automaticJoint.draft.nodes.find(node => node.path.join() === '2');
const automaticJointProof = automaticJoint.draft.nodes.find(node => node.path.join() === '1');
assert.equal(automaticJointProof.status, 'waiting');
assert(automaticJointProof.waitingOn.includes(automaticJointMeasure.index));
const automaticMutual = cases.find(entry => entry.draft.name === 'automaticLeft, automaticRight');
assert(automaticMutual.draft.nodes.some(node => node.path.join() === '0,1' && node.repairKind === 'FutureProof.missingEvidence'));
assert(automaticMutual.draft.nodes.some(node => node.path.join() === '1,1' && node.repairKind === 'FutureProof.missingEvidence'));

const forestProof = cases.find(entry => entry.draft.name === 'appendForestSize');
const forestTarget = forestProof.draft.nodes.find(node => node.path.join() === '0,1,1');
assert.equal(forestTarget.status, 'open');
assert(forestTarget.goal.includes('RepairTasks.ProofForest.more(tree, rest)'));
assert(forestTarget.context.some(fact => fact.name === 'tree' && fact.type === 'RepairTasks.ProofTree'));
assert(forestTarget.context.some(fact => fact.name === 'rest' && fact.type === 'RepairTasks.ProofForest'));
assert(forestTarget.context.some(fact => fact.name === 'appendForestSize' && fact.isRecursive));
const forestRecursion = forestProof.draft.nodes.find(node => node.name === 'restLaw');
assert.equal(forestRecursion.status, 'checked');
assert(forestTarget.context.some(fact => fact.name === 'restLaw' && fact.node === forestRecursion.index));
assert(forestProof.audit.includes('#check_proof_axioms _root_.RepairTasks.appendForestSize'));
const parityProof = cases.find(entry => entry.draft.name === 'nextParity');
const parityTarget = parityProof.draft.nodes.find(node => node.status === 'open');
assert.equal(parityTarget.goal, 'RepairTasks.ParityOdd((value + 1))');
assert(parityTarget.context.some(fact => fact.name === 'evidence' && fact.type === 'RepairTasks.ParityEven(value)'));

const arrayElement = cases.find(entry => entry.draft.name === 'arrayElement');
assert.equal(arrayElement.draft.goal, 'array[nat]');
const arrayElementHole = arrayElement.draft.nodes.find(node => node.status === 'open');
assert.deepEqual(arrayElementHole.path, [0, 0, 0]);
assert.equal(arrayElementHole.goal, 'nat');
assert(arrayElementHole.context.some(fact => fact.name === 'seed' && fact.type === 'nat'));
const arrayCallback = cases.find(entry => entry.draft.name === 'arrayCallback');
assert(arrayCallback.draft.goal.startsWith('array[fn(value : nat = 7)'));
const arrayCallbackHole = arrayCallback.draft.nodes.find(node => node.status === 'open');
assert.deepEqual(arrayCallbackHole.path, [0, 0, 0]);
assert.equal(arrayCallbackHole.goal, 'nat');
assert(arrayCallbackHole.context.some(fact => fact.name === 'seed' && fact.type === 'nat'));
assert(arrayCallbackHole.context.some(fact => fact.name === 'value' && fact.type === 'nat'));

const scanReducer = cases.find(entry => entry.draft.name === 'scanReducer');
const reducerLaw = cases.find(entry => entry.draft.name === 'reducerLaw');
assert(scanReducer.draft.nodes.some(node => node.path.join() === '0,0,0' && node.goal === 'Reducer(nat)'));
const lawNode = reducerLaw.draft.nodes.find(node => node.status === 'open');
assert.deepEqual(lawNode.path, [0, 0, 0]);
assert(lawNode.goal.includes('first + second') && !lawNode.goal.includes('id(') && !lawNode.goal.includes('lambda'));
assert(['first', 'second', 'third'].every(name => lawNode.context.some(binding => binding.name === name && binding.type === 'nat')));

const solutions = new Map([
  ['scanReducer', 'at [0, 0, 0] from reducers.nat_sum;'],
  ['reducerLaw', 'at [0, 0, 0] from derive { arithmetic [] };'],
  ['arrayElement', 'at [0, 0, 0] from seed + 1;'],
  ['arrayCallback', 'at [0, 0, 0] from seed + value;'],
  ['appendForestSize', 'at [0, 1, 1] from derive { simplify goal [appendProofForest, proofForestSize, restLaw, Nat.add_assoc] };'],
  ['nextParity', 'at [0] from ParityOdd.successor(value, evidence);'],
  ['automaticShared', 'at [0, 1, 0] from 0; at [1] from derive { simplify goal [repairPredecessor, Nat.sub_lt] };'],
  ['automaticJoint', 'at [0, 1, 0] from 0; at [2] from value; at [1] from derive { simplify goal [repairPredecessor, Nat.sub_lt] };'],
  ['automaticLeft, automaticRight', 'at [0, 0, 1, 0] from 0; at [0, 1] from derive { simplify goal [repairPredecessor, Nat.sub_lt] }; at [1, 0, 1, 0] from 0; at [1, 1] from derive { simplify goal [repairPredecessor, Nat.sub_lt] };'],

  ['jointEvidence', 'at [0, 0, 0] from 0; at [1] from derive { arithmetic [] };'],
  ['sharedEvidence', 'at [0, 1, 0] from 1; at [1] from derive { arithmetic [] };'],
  ['mutualSharedA, mutualSharedB', 'at [0, 0, 1, 0] from 1; at [0, 1] from derive { arithmetic [] }; at [1, 0, 0, 0] from 0; at [1, 1] from derive { arithmetic [] };'],
  ['firstOnlyEvidence', 'at [1] from derive { arithmetic [] };'],

  ['ambiguousDisplay', 'at [0] from displayValue(([] : list[nat]), renderer = RequiredDisplay(list[nat])(render = lambda items: "empty"));'],
  ['missingDisplay', 'at [0] from displayValue(value, renderer = RequiredDisplay(nat)(render = lambda item: "repaired"));'],
  ['wrongMeasureExpression', 'at [2] from value;'],
  ['measureExpression', 'at [2] from value;'],
  ['Functions.qualifiedCount', 'at [0, 0, 0] from 0;'],
  ['_root_.RepairAbsolute.absoluteResult', 'at [0] from 7;'],
  ['combinedHeader', 'at [0, 0, 0] from 0; at [2, 0, 0] from value; at [2, 1, 0] from 0;'],
  ['returnedHeader', 'at [2] from value;'],
  ['headerEven, headerOdd', 'at [0, 0, 0, 0] from true; at [0, 2] from value; at [1, 0, 0, 0] from false; at [1, 2] from value;'],
  ['structuralHeader', 'at [2] from values;'],
  ['pair', 'at [0, 0, 0] from hp; at [0, 1, 0] from hq;'],
  ['mutualEven, mutualOdd', 'at [0, 0, 0, 0] from true; at [1, 0, 0, 0] from false;'],
  ['mutualMeasuredA, mutualMeasuredB', 'at [1, 1] from derive { arithmetic [] };'],
  ['measuredCountdown', 'at [0, 0, 0] from 0;'],
  ['missingDecrease', 'at [1] from derive { arithmetic [] };'],
  ['sum', 'at [0, 0, 0] from 0;'],
  ['format', 'at [0, 0, 0] from toString(value);'],
  ['localProof', 'at [0, 0, 0] from True.intro;'],
  ['radix', 'at [0] from derive { simplify [pass, lower, upper, List.filter_filter] };'],
  ['«law.with.dot»', 'at [0] from True.intro;'],
  ['message', 'at [0] from "by any race";'],
  ['ioAction', 'at [1, 0, 0] from pure(value + 1);'],
  ['callbackFactory', 'at [0, 0, 0] from amount + value;'],
  ['aliasCallbackFactory', 'at [0, 0, 0] from value + 1;'],
  ['deferredValue', 'at [0, 0, 0] from offset + 1;'],
  ['delayedProof', 'at [0, 0, 0] from evidence;'],
  ['selectedCallback', 'at [0] from callback(left = 2, right = 3);'],
]);
const candidates = cases.map(entry => ({ id: entry.id, replacement: solutions.get(entry.draft.name) }));
assert(candidates.every(entry => typeof entry.replacement === 'string'));
const oraclePath = path.join(outputDirectory, 'oracle.jsonl');
await writeFile(oraclePath, candidates.map(entry => JSON.stringify(entry)).join('\n') + '\n');
await run('check.mjs', [project, oraclePath, path.join(outputDirectory, 'accepted'), '--cases', casePath]);
const accepted = await jsonLines(path.join(outputDirectory, 'accepted/checked.jsonl'));
assert.equal(accepted.length, 40);
assert(accepted.every(entry => entry.passed));

const rejectedPath = path.join(outputDirectory, 'excluded.jsonl');
await writeFile(rejectedPath, candidates.map(entry => JSON.stringify({ ...entry, replacement: 'at [0] from sorry;' })).join('\n') + '\n');
await run('check.mjs', [project, rejectedPath, path.join(outputDirectory, 'excluded'), '--cases', casePath, '--expect', '0']);
const feedback = await jsonLines(path.join(outputDirectory, 'excluded/feedback.jsonl'));
assert(feedback.every(entry => JSON.parse(entry.diagnostics).every(diagnostic => diagnostic.code === 'dsl.invalid_repair')));

const pairPath = path.join(outputDirectory, 'pair.jsonl');
const incompletePath = path.join(outputDirectory, 'incomplete.jsonl');
await writeFile(pairPath, JSON.stringify(pair) + '\n');
await writeFile(incompletePath, JSON.stringify({ id: pair.id, replacement: 'at [0, 0, 0] from hp;' }) + '\n');
await run('check.mjs', [project, incompletePath, path.join(outputDirectory, 'incomplete'), '--cases', pairPath, '--expect', '0']);
const incomplete = await jsonLines(path.join(outputDirectory, 'incomplete/feedback.jsonl'));
assert.equal(incomplete.length, 1);
assert(JSON.parse(incomplete[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unresolved_hole'));

const groupedCallback = cases.find(entry => entry.draft.name === 'selectedCallback');
const wrongCallCasePath = path.join(outputDirectory, 'wrong-call-case.jsonl');
await writeFile(wrongCallCasePath, JSON.stringify(groupedCallback) + '\n');
const wrongCallPath = path.join(outputDirectory, 'wrong-call.jsonl');
await writeFile(wrongCallPath, JSON.stringify({ id: groupedCallback.id, replacement: 'at [0] from callback(2)(3);' }) + '\n');
await run('check.mjs', [project, wrongCallPath, path.join(outputDirectory, 'wrong-call'), '--cases', wrongCallCasePath, '--expect', '0']);
const wrongCall = await jsonLines(path.join(outputDirectory, 'wrong-call/feedback.jsonl'));
assert.equal(wrongCall.length, 1);
const callDiagnostic = JSON.parse(wrongCall[0].diagnostics).find(diagnostic => diagnostic.code === 'dsl.argument_count');
assert(callDiagnostic);
assert.equal(JSON.parse(wrongCall[0].diagnostics).length, 1);
assert(callDiagnostic.context.some(binding => binding.name === 'callback' && binding.type === 'RepairTasks.selectedCallbackType(true)'));


const missingAuditCasePath = path.join(outputDirectory, 'missing-audit-case.jsonl');
await writeFile(missingAuditCasePath, JSON.stringify({ ...groupedCallback, audit: '#check_proof_axioms _root_.RepairTasks.missingAuditTarget' }) + '\n');
const missingAuditCandidatePath = path.join(outputDirectory, 'missing-audit-candidate.jsonl');
await writeFile(missingAuditCandidatePath, JSON.stringify(candidates.find(candidate => candidate.id === groupedCallback.id)) + '\n');
await run('check.mjs', [project, missingAuditCandidatePath, path.join(outputDirectory, 'missing-audit'), '--cases', missingAuditCasePath, '--expect', '0']);
const missingAudit = await jsonLines(path.join(outputDirectory, 'missing-audit/feedback.jsonl'));
assert.equal(missingAudit.length, 1);
assert(JSON.parse(missingAudit[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unknown_name' && diagnostic.operation === 'kernel verification'));

const secondAuditCasePath = path.join(outputDirectory, 'second-audit-case.jsonl');
await writeFile(secondAuditCasePath, JSON.stringify({
  ...mutual, audit: '#check_proof_axioms _root_.RepairTasks.mutualEven\n#check_proof_axioms _root_.RepairTasks.missingSecondMember',
}) + '\n');
const secondAuditCandidatePath = path.join(outputDirectory, 'second-audit-candidate.jsonl');
await writeFile(secondAuditCandidatePath, JSON.stringify(candidates.find(candidate => candidate.id === mutual.id)) + '\n');
await run('check.mjs', [project, secondAuditCandidatePath, path.join(outputDirectory, 'second-audit'), '--cases', secondAuditCasePath, '--expect', '0']);
const secondAudit = await jsonLines(path.join(outputDirectory, 'second-audit/feedback.jsonl'));
assert.equal(secondAudit.length, 1);
assert(JSON.parse(secondAudit[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unknown_name' && diagnostic.operation === 'kernel verification'));

const partialHeaderCasePath = path.join(outputDirectory, 'partial-header-case.jsonl');
await writeFile(partialHeaderCasePath, JSON.stringify(combinedHeader) + '\n');
const partialHeaderCandidatePath = path.join(outputDirectory, 'partial-header-candidate.jsonl');
await writeFile(partialHeaderCandidatePath, JSON.stringify({id: combinedHeader.id, replacement: 'at [0, 0, 0] from 0; at [2, 0, 0] from value;'}) + '\n');
await run('check.mjs', [project, partialHeaderCandidatePath, path.join(outputDirectory, 'partial-header'), '--cases', partialHeaderCasePath, '--expect', '0']);
const partialHeader = await jsonLines(path.join(outputDirectory, 'partial-header/feedback.jsonl'));
assert.equal(partialHeader.length, 1);
assert(JSON.parse(partialHeader[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unresolved_hole'));

const wrongMeasureCandidatePath = path.join(outputDirectory, 'wrong-measure-candidate.jsonl');
await writeFile(wrongMeasureCandidatePath, JSON.stringify({id: combinedHeader.id, replacement: 'at [0, 0, 0] from 0; at [2] from value;'}) + '\n');
await run('check.mjs', [project, wrongMeasureCandidatePath, path.join(outputDirectory, 'wrong-measure'), '--cases', partialHeaderCasePath, '--expect', '0']);
const wrongMeasure = await jsonLines(path.join(outputDirectory, 'wrong-measure/feedback.jsonl'));
assert.equal(wrongMeasure.length, 1);
assert(JSON.parse(wrongMeasure[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.type_mismatch'));

const missingInterfaceCasePath = path.join(outputDirectory, 'missing-interface-case.jsonl');
await writeFile(missingInterfaceCasePath, JSON.stringify(missingDisplay) + '\n');
const missingInterfaceCandidatePath = path.join(outputDirectory, 'missing-interface-candidate.jsonl');
await writeFile(missingInterfaceCandidatePath, JSON.stringify({ id: missingDisplay.id, replacement: 'at [0] from displayValue(value);' }) + '\n');
await run('check.mjs', [project, missingInterfaceCandidatePath, path.join(outputDirectory, 'missing-interface'), '--cases', missingInterfaceCasePath, '--expect', '0']);
const missingInterfaceFeedback = await jsonLines(path.join(outputDirectory, 'missing-interface/feedback.jsonl'));
assert.equal(missingInterfaceFeedback.length, 1);
const missingInterfaceDiagnostic = JSON.parse(missingInterfaceFeedback[0].diagnostics).find(diagnostic => diagnostic.code === 'dsl.missing_implementation');
assert.equal(missingInterfaceDiagnostic.requiredInterface, 'RepairTasks.RequiredDisplay(nat)');
assert.equal(missingInterfaceDiagnostic.expectedType, 'str');
assert.equal(missingInterfaceDiagnostic.backend, null);

const sharedCasePath = path.join(outputDirectory, 'shared-evidence-case.jsonl');
await writeFile(sharedCasePath, JSON.stringify(sharedEvidence) + '\n');
const wrongSharedPath = path.join(outputDirectory, 'wrong-shared-evidence.jsonl');
await writeFile(wrongSharedPath, JSON.stringify({id: sharedEvidence.id, replacement: 'at [0, 1, 0] from 1; at [1] from proof { const first : ((value - 1) < value) from derive { arithmetic [] }; return first; };'}) + '\n');
await run('check.mjs', [project, wrongSharedPath, path.join(outputDirectory, 'wrong-shared-evidence'), '--cases', sharedCasePath, '--expect', '0']);
const wrongShared = await jsonLines(path.join(outputDirectory, 'wrong-shared-evidence/feedback.jsonl'));
assert.equal(wrongShared.length, 1);
assert(JSON.parse(wrongShared[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.type_mismatch'));

const jointCasePath = path.join(outputDirectory, 'joint-evidence-case.jsonl');
await writeFile(jointCasePath, JSON.stringify(jointEvidence) + '\n');
const missingEvidencePath = path.join(outputDirectory, 'joint-missing-evidence.jsonl');
await writeFile(missingEvidencePath, JSON.stringify({id: jointEvidence.id, replacement: 'at [0, 0, 0] from 0;'}) + '\n');
await run('check.mjs', [project, missingEvidencePath, path.join(outputDirectory, 'joint-missing-evidence'), '--cases', jointCasePath, '--expect', '0']);
const missingEvidence = await jsonLines(path.join(outputDirectory, 'joint-missing-evidence/feedback.jsonl'));
assert.equal(missingEvidence.length, 1);
assert(JSON.parse(missingEvidence[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unresolved_hole'));

const automaticCasePath = path.join(outputDirectory, 'automatic-case.jsonl');
await writeFile(automaticCasePath, JSON.stringify(automaticShared) + '\n');
const automaticWrongPath = path.join(outputDirectory, 'automatic-wrong-proof.jsonl');
await writeFile(automaticWrongPath, JSON.stringify({id: automaticShared.id, replacement: 'at [0, 1, 0] from 0; at [1] from derive { arithmetic [] };'}) + '\n');
await run('check.mjs', [project, automaticWrongPath, path.join(outputDirectory, 'automatic-wrong-proof'), '--cases', automaticCasePath, '--expect', '0']);
const automaticWrong = await jsonLines(path.join(outputDirectory, 'automatic-wrong-proof/feedback.jsonl'));
assert(JSON.parse(automaticWrong[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.proof_failed'));

const automaticMissingPath = path.join(outputDirectory, 'automatic-missing-proof.jsonl');
await writeFile(automaticMissingPath, JSON.stringify({id: automaticShared.id, replacement: 'at [0, 1, 0] from 0;'}) + '\n');
await run('check.mjs', [project, automaticMissingPath, path.join(outputDirectory, 'automatic-missing-proof'), '--cases', automaticCasePath, '--expect', '0']);
const automaticMissing = await jsonLines(path.join(outputDirectory, 'automatic-missing-proof/feedback.jsonl'));
const automaticFailure = JSON.parse(automaticMissing[0].diagnostics).find(diagnostic => diagnostic.code === 'dsl.proof_failed');
assert(automaticFailure);
assert(automaticFailure.message.includes('Automatic reasoning'));

const automaticJointPath = path.join(outputDirectory, 'automatic-joint-case.jsonl');
await writeFile(automaticJointPath, JSON.stringify(automaticJoint) + '\n');
const automaticMeasurePath = path.join(outputDirectory, 'automatic-missing-measure.jsonl');
await writeFile(automaticMeasurePath, JSON.stringify({id: automaticJoint.id, replacement: 'at [0, 1, 0] from 0; at [1] from derive { simplify goal [repairPredecessor, Nat.sub_lt] };'}) + '\n');
await run('check.mjs', [project, automaticMeasurePath, path.join(outputDirectory, 'automatic-missing-measure'), '--cases', automaticJointPath, '--expect', '0']);
const automaticMeasure = await jsonLines(path.join(outputDirectory, 'automatic-missing-measure/feedback.jsonl'));
assert(JSON.parse(automaticMeasure[0].diagnostics).some(diagnostic => diagnostic.code === 'dsl.unresolved_hole'));

for (const [name, entry, replacement, expectedType, actualType] of [
  ['wrong-forest-proof', forestProof, 'at [0, 1, 1] from restLaw;', null, null],
  ['wrong-parity-index', parityProof, 'at [0] from ParityOdd.successor(value + 1, evidence);', 'RepairTasks.ParityEven((value + 1))', 'RepairTasks.ParityEven(value)'],
]) {
  const singleCasePath = path.join(outputDirectory, name + '-case.jsonl');
  const candidatePath = path.join(outputDirectory, name + '-candidate.jsonl');
  await writeFile(singleCasePath, JSON.stringify(entry) + '\n');
  await writeFile(candidatePath, JSON.stringify({ id: entry.id, replacement }) + '\n');
  await run('check.mjs', [project, candidatePath, path.join(outputDirectory, name), '--cases', singleCasePath, '--expect', '0']);
  const failure = await jsonLines(path.join(outputDirectory, name, 'feedback.jsonl'));
  assert.equal(failure.length, 1);
  const diagnostic = JSON.parse(failure[0].diagnostics).find(item => item.code === 'dsl.type_mismatch');
  assert(diagnostic);
  assert.equal(diagnostic.backend, null);
  if (expectedType) assert.equal(diagnostic.expectedType, expectedType);
  if (actualType) assert.equal(diagnostic.actualType, actualType);
}

console.log('Typed DSL export, nested repairs, scoped implementations, and incomplete/forbidden rejection passed.');

for (const [target, label, replacement, expectedCode] of [
  [arrayElement, 'wrong-array-element', 'at [0, 0, 0] from \"bad\";', 'dsl.type_mismatch'],
  [arrayCallback, 'wrong-array-callback', 'at [0, 0, 0] from same(value);', 'dsl.type_mismatch'],
  [scanReducer, 'wrong-scan-reducer', 'at [0, 0, 0] from lambda first, second: first - second;', 'dsl.type_mismatch'],
  [reducerLaw, 'wrong-reducer-law', 'at [0, 0, 0] from derive { reflexive };', 'dsl.not_reflexive'],
  [arrayElement, 'unsupported-array-operation', 'at [0, 0, 0] from true + false;', 'dsl.unsupported_operation'],
]) {
  const targetCasePath = path.join(outputDirectory, label + '-case.jsonl');
  const candidatePath = path.join(outputDirectory, label + '-candidate.jsonl');
  const resultPath = path.join(outputDirectory, label);
  await writeFile(targetCasePath, JSON.stringify(target) + '\n');
  await writeFile(candidatePath, JSON.stringify({ id: target.id, replacement }) + '\n');
  await run('check.mjs', [project, candidatePath, resultPath, '--cases', targetCasePath, '--expect', '0']);
  const feedback = await jsonLines(path.join(resultPath, 'feedback.jsonl'));
  assert.equal(feedback.length, 1);
  assert(JSON.parse(feedback[0].diagnostics).some(diagnostic => diagnostic.code === expectedCode));
}
