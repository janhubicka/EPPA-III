import assert from 'node:assert/strict';
import {gapDecide} from './residual-coherence-gap.mjs';
// The extension C4 -> C2 on the two-point orbit is nonsplit.
// Adding a point yields a hereditary obstruction even though the larger
// set's own stabilizer acts trivially.
const a=gapDecide(6,[[1,0,3,4,5,2]],[3n,7n,4n]);
assert.deepEqual([a.results.get(3n),a.results.get(7n),a.results.get(4n)],['no','no','yes'],a.diagnostic);
const b=gapDecide(4,[[1,0,2,3],[1,2,3,0]],[3n,7n,15n]);
assert.deepEqual([b.results.get(3n),b.results.get(7n),b.results.get(15n)],['yes','yes','yes'],b.diagnostic);
console.log('RESIDUAL_GAP_EXACT_REGRESSION');
