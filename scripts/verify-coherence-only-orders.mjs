import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {resolve,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {openCompact,readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock,witnesses,sortedUnique} from '../webapp/orbital-recipes.mjs';
import {loadSharedProfiles} from '../webapp/shared-profile-reader.mjs';
const [site,out,...ns]=process.argv.slice(2),root=resolve(site),src=resolve(out);
const json=async p=>JSON.parse(await readFile(p,'utf8')),local=async u=>new Response(await readFile(u));
const reg=(await json(join(root,'compact-catalogue/index.json'))).orders;
for(const n of ns.map(Number)){
  const spec=reg[n],dir=join(src,'order'+String(n).padStart(2,'0'));
  const p=spec.auxiliary.shared_profiles??await json(join(dir,'manifest.json'));
  const sem=spec.format==='orbital-v1',url=pathToFileURL(join(root,'compact-catalogue',spec.file)),base=pathToFileURL(dir+'/');
  const reader=sem?await openOrbital(url,local):await openCompact(url,local,spec.packedManifest??null);
  const counts={yes:0,no:0,unknown:0};let records=0;
  if(sem){
    const data=JSON.parse(new TextDecoder().decode(await readPacked(base,p.coherence_payload??p.payload,local))),bytes=await readPacked(base,p.locators,local);
    const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
    assert.equal(bytes.length,4*reader.manifest.groups);
    const summaries=data.profiles.map(x=>{const t={yes:0,no:0,unknown:0};for(const s of x.maximal_statuses)t[s]++;return {key:x.maxima.join(','),t,action:x.action};});
    let groups=0;const checkedActions=new Set();
    function check(a,aid,g,ws){
      const id=view.getUint32(4*g,true),x=summaries[id];assert(x);
      assert.equal(x.key,sortedUnique(ws).map(S=>S.toString(16)).join(','),'Semantic marked-set alignment');
      const key=x.action+':'+aid;if(!checkedActions.has(key)){assert.equal(JSON.stringify(data.actions[x.action].gs),JSON.stringify(a.gs),'Ambient action differs');checkedActions.add(key);}
      for(const k of Object.keys(counts))counts[k]+=2*x.t[k];records+=2;
    }
    for(const c of reader.manifest.chunks){
      assert.equal(c.first,groups);
      const a=reader.actions[c.action],rows=decodeBlock(a,await readPacked(new URL('.',url),c,local));
      if(a.mode===0){
        const ws=witnesses(a,rows[0].m,rows[0].wsId),initial=view.getUint32(4*c.first,true);
        check(a,c.action,c.first,ws);
        for(let i=1;i<c.groups;i++){const id=view.getUint32(4*(c.first+i),true);if(id!==initial)check(a,c.action,c.first+i,ws);else{records+=2;for(const k of Object.keys(counts))counts[k]+=2*summaries[initial].t[k];}}
      }else for(const [i,r] of rows.entries())check(a,c.action,c.first+i,witnesses(a,r.m,r.wsId));
      groups+=c.groups;
    }
    assert.equal(groups,reader.manifest.groups);
  }else{
    const overlay=await loadSharedProfiles(reader,{...spec.auxiliary,shared_profiles:p},base,local);
    for(let i=0;i<spec.records;i++){
      const r=await reader.detail(i),ss=overlay.statuses(i,r);for(const s of ss)counts[s]++;records++;
    }
  }
  assert.equal(records,p.records);assert.deepEqual(counts,{yes:p.maximalYes,no:p.maximalNo,unknown:p.maximalUnknown});
  console.log('COHERENCE_ONLY_ALIGNMENT_VERIFIED',n,records,JSON.stringify(counts));
}
