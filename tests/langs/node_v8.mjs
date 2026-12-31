import { strict as assert } from 'node:assert';
import { execFile } from 'node:child_process';
import { createRequire } from 'node:module';
import { setTimeout } from 'node:timers/promises';
import { promisify } from 'node:util';

const run = createRequire(import.meta.url)(process.argv[2]);
const execute = promisify(execFile);
for (const mode of [0, 8, 16, 32]) {
  run(mode);
  run(1);
  if (process.env.IH_STOP_ACTIVE) process.kill(process.pid, 'SIGSTOP');
  const child = execute(process.execPath, ['-e', `
    const run = require(process.argv[1]);
    run(${mode});
    run(1);
    run(-1);
  `, process.argv[2]]);
  await Promise.all(Array.from({ length: 16 }, async (_, index) => {
    await setTimeout(1);
    try {
      for (let i = 0; i < 5000; ++i) run(1);
      if (index % 4 === 0) global.gc();
      throw new Error('caught');
    } catch (e) {
      if (e.message !== 'caught') throw e;
      run(1);
    }
  }));
  const { stdout, stderr } = await child;
  assert.equal(stdout, '');
  assert.equal(stderr, '');
  run(-(1 + 16 * 5001));
}
console.log('Node V8 passed');
