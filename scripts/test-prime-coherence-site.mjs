import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {compactBrowse,canBrowseCompact} from '../webapp/compact-browse.mjs';
import {CLASSIFICATION_GROUPS} from '../webapp/core.mjs';
const root=resolve(process.argv[2]),registry=JSON.parse(await readFile(root+'/compact-catalogue/index.json','utf8'));
if(process.argv[3])for(const c of JSON.parse(await readFile(process.argv[3],'utf8')))registry.orders[c.order].auxiliary.coherence_certificate=c;
registry.url=pathToFileURL(root+'/compact-catalogue/index.json');
globalThis.fetch=async u=>new Response(await readFile(u));
for(const n of [43,47]){
 const d={coherence:'yes',mode:'occupancy',min:n,max:n,availableOrders:[n],query:'',ratio:'0',classification:CLASSIFICATION_GROUPS,primitive:true,imprimitive:true,connected:false,coconnected:false,nonhomogeneous:false};
 assert(canBrowseCompact(registry,d));
 const yes=await compactBrowse(registry,d);assert.equal(yes.total,registry.orders[n].records);
 const no=await compactBrowse(registry,{...d,coherence:'no'});assert.equal(no.total,0);
 assert.equal(no.counts.negative,registry.orders[n].records);
 console.log('COMPACT_PRIME_FILTERS_VERIFIED',n,yes.total,no.total);
 const noExtension=await compactBrowse(registry,{...d,coherence:'no',mode:'extension',query:'@'});assert.equal(noExtension.total,0);
}
