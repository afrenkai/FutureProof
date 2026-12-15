import { readFile, writeFile, mkdir } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const [project, sourcePath, outputPath] = process.argv.slice(2);
if (!project || !sourcePath || !outputPath) throw new Error('Expected project, Lean source, and case JSONL output');
const source = await readFile(sourcePath);
const checked = spawnSync('lake', ['env', 'lean', '--json', path.resolve(sourcePath)], {
  cwd: project, encoding: 'utf8', timeout: 30000, maxBuffer: 16 * 1024 * 1024,
});
if (checked.error) throw checked.error;
if (checked.status !== 0) throw new Error(checked.stdout + checked.stderr);
const tasks = checked.stdout.split('\n').filter(Boolean).map(line => JSON.parse(line))
  .filter(message => message.severity === 'information')
  .flatMap(message => {
    try {
      const value = JSON.parse(message.data);
      return value.kind === 'futureproof_repair_task' ? [value] : [];
    } catch (error) {
      if (!(error instanceof SyntaxError)) throw error;
      return [];
    }
  });
if (!tasks.length) throw new Error('No #proof_task_json declarations were found');
const ordered = [...tasks].sort((left, right) => left.commandStart - right.commandStart);
function sourceSegment(start, stop) {
  const parts = [];
  let position = start;
  for (const task of ordered) {
    if (task.commandStart < start || task.commandEnd > stop) continue;
    parts.push(source.subarray(position, task.commandStart));
    position = task.commandEnd;
  }
  parts.push(source.subarray(position, stop));
  return Buffer.concat(parts).toString('utf8');
}
const cases = [];
for (const task of tasks) {
  if (task.draft.complete) continue;
  const { commandStart, commandEnd, declarationStart, declarationEnd } = task;
  if (!(0 <= commandStart && commandStart < declarationStart && declarationStart < declarationEnd &&
      declarationEnd <= commandEnd && commandEnd <= source.length)) throw new Error('Invalid repair task source range');
  const declaration = source.subarray(declarationStart, declarationEnd).toString('utf8');
  const targets = task.draft.nodes.filter(node => node.status === 'open' || node.status === 'failed');
  if (!targets.length) throw new Error('An unfinished draft has no repair targets');
  cases.push({
    id: `${path.basename(sourcePath, '.lean')}:${task.draft.name}:${cases.length}`,
    replacement_kind: 'replacements',
    prefix: sourceSegment(0, commandStart) +
      'set_option futureproof.diagnosticsJson true in\nproof_fill\n' + declaration + '\nwith {\n',
    suffix: '\n}\n' + sourceSegment(commandEnd, source.length),
    broken: targets.map(node => `at [${node.path.join(', ')}] from hole;`).join('\n'),
    diagnostics: JSON.stringify(targets.filter(node => node.diagnostic).map(node => node.diagnostic)),
    draft: task.draft,
    audit: task.audit,
  });
}
await mkdir(path.dirname(outputPath), { recursive: true });
await writeFile(outputPath, cases.map(entry => JSON.stringify(entry)).join('\n') + (cases.length ? '\n' : ''));
console.log(JSON.stringify({ cases: cases.length, inspected: tasks.length, outputPath }));
