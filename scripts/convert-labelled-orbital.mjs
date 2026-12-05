// Convert exact legacy compact payloads without changing their row IDs,
// graph6 numbering, witness representatives, annotations or lookup indices.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {gzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {readPacked,openCompact} from '../webapp/compact-catalogue-reader.mjs';
import {graphMask,graphFromMask,identity,permutationKey} from '../webapp/orbital-recipes.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {dictionary,decodeLabelledGraph,transformLabelledRow} from '../webapp/orbital-labelled.mjs';
import {makeNormalizer} from './orbital-normalizer.mjs';
const [source,out,graphIndex,actionIndex]=process.argv.slice(2);
const m=JSON.parse(await fs.readFile(path.join(source,'manifest.json'),'utf8')),n=m.order;
assert(['eppa-compact-pilot-v1','eppa-compact-groups-v3','eppa-compact-pairs-v2'].includes(m.schema));
const paired=m.schema!=='eppa-compact-pilot-v1',base=pathToFileURL(path.resolve(source)+'/'),fetcher=async u=>new Response(await fs.readFile(u));
const normalizer=makeNormalizer(actionIndex),keys=[],ids=new Map();
async function emit(file,raw){
  const z=gzipSync(raw,{level:9}),dst=path.join(out,file);await fs.mkdir(path.dirname(dst),{recursive:true});await fs.writeFile(dst,z);
  return {file,bytes:raw.length,packedBytes:z.length,sha256:createHash('sha256').update(raw).digest('hex')};
}
await fs.cp(source,out,{recursive:true,errorOnExist:true,force:false});
let encoded=0,literal=0,rowsChecked=0,oldBytes=0,newBytes=0;
const original=structuredClone(m);
for(const c of m.chunks){
  const raw=await readPacked(base,c,fetcher),rows=new TextDecoder().decode(raw).trimEnd().split('\n').map(JSON.parse),codes=new Set();
  const valid=h=>typeof h==='string'&&h.length===1+Math.ceil(n*(n-1)/12)&&h.charCodeAt(0)===n+63;
  for(const row of rows)transformLabelledRow(row,paired,h=>{if(valid(h))codes.add(h);return h;});
  const tokens=new Map(),list=[...codes];
  // For tiny orders a literal graph6 is shorter than any orbital token.
  if(n>=12)for(let off=0;off<list.length;off+=256){
    const batch=list.slice(off,off+256),p=spawnSync(graphIndex,[],{input:batch.join('\n')+'\n',encoding:'utf8',timeout:120000,maxBuffer:128*1024*1024});
    assert.equal(p.status,0,p.stderr);const x=p.stdout.trim().split('\n').map(JSON.parse);assert.equal(x.length,batch.length);
    for(const [i,r] of x.entries()){
      assert.equal(r.graph6,batch[i]);
      const {action:a,order,back}=normalizer.normalize(n,r.generators),mask=graphMask(a,r.graph6,order);
      assert.equal(relabel(graphFromMask(a,mask),back),r.graph6);
      if(!ids.has(a.key)){ids.set(a.key,keys.length);keys.push(a.key);}
      const token=[ids.get(a.key),mask.toString(16),back.every((v,k)=>v===k)?null:permutationKey(back)];
      if(JSON.stringify(token).length<JSON.stringify(r.graph6).length)tokens.set(r.graph6,token);
    }
  }
  const transformed=rows.map(row=>transformLabelledRow(structuredClone(row),paired,h=>{if(!valid(h))return h;const t=tokens.get(h);if(t){encoded++;return t;}literal++;return h;}));
  const dict=dictionary(n,keys);
  // Exact reconstruction of each original packed row, not merely isomorphism.
  for(let i=0;i<rows.length;i++)assert.deepEqual(transformLabelledRow(structuredClone(transformed[i]),paired,h=>decodeLabelledGraph(h,dict)),rows[i]);
  const bytes=Buffer.from(transformed.map(r=>JSON.stringify(r)+'\n').join(''));
  oldBytes+=c.packedBytes;const spec=await emit(c.file,bytes);newBytes+=spec.packedBytes;Object.assign(c,spec);rowsChecked+=c.rows;
}
const dict=await emit('labelled-actions.json.gz',Buffer.from(JSON.stringify(keys)+'\n'));
m.orbitalLabels={schema:'eppa-labelled-orbits-v1',dictionary:dict};
await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify(m)+'\n');
assert.equal(rowsChecked,m.records);
// Public reader independently exercises every full reconstructed record,
// including the exact annotation objects and the first-stage index.
const dst=pathToFileURL(path.resolve(out,'manifest.json'));
const a=await openCompact(new URL('manifest.json',base),fetcher),b=await openCompact(dst,fetcher);
assert.deepEqual(a.index,b.index);
for(let i=0;i<m.records;i++){
  const x=await a.detailWithFacts(i),y=await b.detailWithFacts(i);assert.deepEqual(x,y);
  if(i%512===0||i===m.records-1)assert.equal(await b.exactId(x.record.host_graph6),i);
}
const report={order:n,graphs:m.records,exactRows:true,exactAnnotations:true,allFiveIndexBytesEqual:true,encoded,literal,actions:keys.length,oldDetailBytes:oldBytes,newDetailBytes:newBytes+dict.packedBytes,source_sha256:m.source_sha256};
await fs.writeFile(path.join(out,'labelled-report.json'),JSON.stringify(report)+'\n');console.log('LABELLED_ORBITAL_VERIFIED',JSON.stringify(report));
