import assert from 'node:assert/strict';
import {readFile,writeFile} from 'node:fs/promises';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {certifyActionCoherence} from '../webapp/coherence-action-certificate.mjs';
const root=resolve(process.argv[2]),out=process.argv[3],orders=process.argv.slice(4).map(Number);
const json=async p=>JSON.parse(await readFile(p,'utf8')),local=async u=>new Response(await readFile(u));
const reg=(await json(root+'/compact-catalogue/index.json')).orders,entries=[];
for(const n of orders){
  assert(Number.isInteger(n)&&n>=2&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d!==0),'Expected prime order');
  const spec=reg[n],aux=spec.auxiliary;assert(spec.format==='orbital-v1'&&aux&&aux.records===spec.records);
  const filename=root+'/compact-catalogue/'+spec.file,hash=createHash('sha256').update(await readFile(filename)).digest('hex');
  assert.equal(hash,aux.archive_manifest_sha256);
  const r=await openOrbital(pathToFileURL(filename),local);
  assert.equal(r.manifest.records,spec.records);
  const hosts=r.actions.map(()=>0);for(const chunk of r.manifest.chunks)hosts[chunk.action]+=2*chunk.groups;
  const actions=r.actions.map((a,i)=>{
    const cert=certifyActionCoherence(a);assert(cert,'No universal coherence certificate for action '+i+' at order '+n);
    assert(hosts[i]>0);
    return {id:i,hosts:hosts[i],...cert};
  });
  assert.equal(hosts.reduce((s,x)=>s+x,0),spec.records);
  const cert={schema:'eppa-universal-coherence-v1',order:n,records:spec.records,source_sha256:spec.source_sha256,archive_manifest_sha256:hash,
    coherenceHosts:spec.records,coherenceComplete:true,maximalYes:aux.maximal_orbits,maximalNo:0,maximalUnknown:0,
    allPositiveCoherent:true,actions};
  entries.push(cert);console.log('UNIVERSAL_COHERENCE_CERTIFICATE',JSON.stringify(cert));
}
await writeFile(out,JSON.stringify(entries,null,2)+'\n');
