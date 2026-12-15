export function repairDiagnostics(output) {
  const found = [];
  function collect(value) {
    if (typeof value === 'string') {
      try { collect(JSON.parse(value)); } catch (error) {
        if (!(error instanceof SyntaxError)) throw error;
      }
    } else if (Array.isArray(value)) {
      value.forEach(collect);
    } else if (value && typeof value === 'object') {
      if (typeof value.code === 'string' && value.code.startsWith('dsl.')) found.push(value);
      else if (value.data !== undefined) collect(value.data);
    }
  }
  for (const line of output.split('\n')) collect(line);
  return found.length ? found : [{
    code: 'dsl.verification_failed', operation: 'verification',
    message: 'The repaired source did not pass DSL verification.',
    hint: 'Check the replacement syntax, types, and remaining holes.',
  }];
}
