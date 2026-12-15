import { spawn } from 'node:child_process';
import { writeFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';

export async function measuredProcess(command, args, { cwd, resourcePath, timeoutMs, env = process.env }) {
  const begin = performance.now();
  const result = await new Promise((resolve, reject) => {
    const timer = fileURLToPath(new URL('../../time_process.py', import.meta.url));
    const child = spawn('uv', ['run', '--no-project', '--python', '3.12', timer, command, ...args], {
      cwd, env, detached: true, stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    let timedOut = false;
    let forceKill;
    function terminate(signal) {
      try { process.kill(-child.pid, signal); } catch (error) {
        if (error.code !== 'ESRCH') throw error;
      }
    }
    const deadline = setTimeout(() => {
      timedOut = true;
      terminate('SIGTERM');
      forceKill = setTimeout(() => terminate('SIGKILL'), 1000);
    }, timeoutMs);
    child.stdout.setEncoding('utf8').on('data', data => { stdout += data; });
    child.stderr.setEncoding('utf8').on('data', data => { stderr += data; });
    child.on('error', error => { clearTimeout(deadline); reject(error); });
    child.on('close', (exitCode, signal) => {
      clearTimeout(deadline);
      clearTimeout(forceKill);
      resolve({ exitCode, signal, timedOut, stdout, stderr });
    });
  });
  const measurementLine = result.stderr.split('\n').find(line => line.startsWith('FUTUREPROOF_MEASUREMENT '));
  const resource = measurementLine ? JSON.parse(measurementLine.slice('FUTUREPROOF_MEASUREMENT '.length)) : null;
  await writeFile(resourcePath, JSON.stringify(resource) + '\n');
  return {
    ...result, wallSeconds: (performance.now() - begin) / 1000,
    userSeconds: resource?.userSeconds ?? null,
    systemSeconds: resource?.systemSeconds ?? null,
    peakRssKiB: resource?.peakRssKiB ?? null,
  };
}
