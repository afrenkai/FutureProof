export function uniqueEntries(entries, description) {
  const indexed = new Map();
  for (const entry of entries) {
    if (!entry || typeof entry.id !== 'string' || !entry.id.trim()) {
      throw new Error(description + ' entries need a nonempty string id');
    }
    if (indexed.has(entry.id)) throw new Error('Duplicate ' + description + ' id: ' + entry.id);
    indexed.set(entry.id, entry);
  }
  return indexed;
}

export function repairInputs(cases, candidates) {
  if (!cases.length) throw new Error('A repair run needs at least one case');
  const caseEntries = uniqueEntries(cases, 'case');
  const candidateEntries = uniqueEntries(candidates, 'candidate');
  for (const entry of cases) {
    if (typeof entry.prefix !== 'string' || typeof entry.suffix !== 'string') {
      throw new Error('Case ' + entry.id + ' needs fixed prefix and suffix strings');
    }
    if (entry.replacement_kind !== undefined && !['recipe', 'replacements'].includes(entry.replacement_kind)) {
      throw new Error('Unknown replacement kind for ' + entry.id);
    }
  }
  for (const candidate of candidates) {
    if (!caseEntries.has(candidate.id)) throw new Error('Unknown candidate id: ' + candidate.id);
    if (typeof candidate.replacement !== 'string') throw new Error('Candidate ' + candidate.id + ' needs replacement text');
  }
  return candidateEntries;
}
