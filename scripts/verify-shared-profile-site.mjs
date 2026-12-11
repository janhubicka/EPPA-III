import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {openCompact} from '../webapp/compact-catalogue-reader.mjs';
import {loadSharedProfiles,savedCoherence} from '../webapp/shared-profile-reader.mjs';
const root=resolve(process.argv[2]),json=async p=>JSON.parse(await readFile(p,'utf8'));
const reg=(await json(root+'/compact-catalogue/index.json')).orders;
const local=async u=>new Response(await readFile(u));
let total=0,noncoherentHosts26=0;
for(let n=1;n<=27;n++){
  const spec=reg[n],aux=spec.auxiliary,p=aux.shared_profiles;
  assert(p);
  const reader=await openCompact(pathToFileURL(root+'/compact-catalogue/'+spec.file),local,spec.packedManifest??null);
  const base=pathToFileURL(root+'/auxiliary/order'+String(n).padStart(2,'0')+'/');
  const overlay=await loadSharedProfiles(reader,aux,base,local),counts={yes:0,no:0,unknown:0};
  for(let i=0;i<spec.records;i++){
    const r=await reader.detail(i),ss=overlay.statuses(i,r);
    for(const [j,s] of ss.entries()){
      counts[s]++;
      const w=r.witnesses[j];
      assert.equal(savedCoherence(r,w,ss),s);
      if(w.selected_vertices.length>1)assert.equal(savedCoherence(r,{...w,query_embedding:w.selected_vertices.slice(1)},ss),s==='yes'?'yes':'unknown');
    }
    if(n===26&&ss.includes('no'))noncoherentHosts26++;
  }
  assert.deepEqual(counts,{yes:p.maximalYes,no:p.maximalNo,unknown:p.maximalUnknown},'Incorrect marked-set mapping count for '+n);
  total+=spec.records;
}
assert.equal(total,25129);assert(noncoherentHosts26>0);
console.log('SHARED_PROFILE_MARKED_SELECTIONS_VERIFIED',JSON.stringify({total,noncoherentHosts26}));
