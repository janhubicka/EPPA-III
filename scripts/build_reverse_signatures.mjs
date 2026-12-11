#!/usr/bin/env node
// Materialize only a compressed type-set identifier per host. Keep the
// independently checked action dictionary as the exact source of truth.
import assert from 'node:assert/strict';
import {readFile,writeFile} from 'node:fs/promises';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync,gunzipSync} from 'node:zlib';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock} from '../webapp/orbital-recipes.mjs';
import {actionPatternMap,recipeTypes} from '../webapp/orbital-reverse.mjs';
const [site,reverse]=process.argv.slice(2);assert(site&&reverse);
const sha=b=>createHash('sha256').update(b).digest('hex');
const json=async p=>JSON.parse(await readFile(p,'utf8'));
const root=resolve(site,'compact-catalogue'),reg=(await json(join(root,'index.json'))).orders;
const index=await json(join(reverse,'index.json'));
const local=async u=>new Response(await readFile(u));
const unique=xs=>[...new Set(xs)].sort((a,b)=>a-b);
async function emit(dir,file,raw){
  const packed=gzipSync(raw,{level:9});await writeFile(join(dir,file),packed);
  return {file,bytes:raw.length,packedBytes:packed.length,sha256:sha(raw)};
}
function regularTypes(patterns){
  const conditions=new Map();
  function row(t){if(!conditions.has(t))conditions.set(t,{on:0n,off:0n,always:false});return conditions.get(t);}
  for(const p of patterns.values()){
    assert(p.orbitals.length<=1&&p.types.every(Number.isInteger));
    if(!p.orbitals.length)row(p.types[0]).always=true;
    else{
      const b=1n<<BigInt(p.orbitals[0]);
      row(p.types[0]).off|=b;row(p.types[1]).on|=b;
    }
  }
  return (m,c)=>{
    if(c)m=~m;
    return [...conditions].flatMap(([t,p])=>p.always||(m&p.on)!==0n||(~m&p.off)!==0n?[t]:[]).sort((a,b)=>a-b);
  };
}
for(const entry of index.orders){
  const n=entry.order,s=reg[n];assert(s&&s.records===entry.records&&s.source_sha256===entry.source_sha256);
  if(s.format!=='orbital-v1')continue;
  const file=join(root,s.file),dir=join(reverse,'order'+String(n).padStart(2,'0'));
  assert.equal(sha(await readFile(file)),entry.archive_manifest_sha256);
  const raw=gunzipSync(await readFile(join(dir,entry.payload.file)));
  assert.equal(sha(raw),entry.payload.sha256);const data=JSON.parse(raw);
  const url=pathToFileURL(file),base=new URL('.',url),r=await openOrbital(url,local);
  assert(data.schema==='eppa-orbital-reverse-v1'&&data.actions.length===r.actions.length);
  const patterns=data.actions.map(t=>actionPatternMap(t.rows)),compiled=r.actions.map((a,i)=>a.mode===0?regularTypes(patterns[i]):null);
  const sets=[],keys=new Map(),ids=Buffer.alloc(4*entry.records);let checked=0,regression=0;
  function signature(ts){
    assert(ts.length&&ts.every(t=>Number.isInteger(t)&&t>=0&&t<data.types.length));
    const key=ts.join(',');let id=keys.get(key);
    if(id===undefined){id=sets.length;keys.set(key,id);sets.push(ts);}
    return id;
  }
  for(const c of r.manifest.chunks){
    const a=r.actions[c.action],rows=decodeBlock(a,await readPacked(base,c,local)),p=patterns[c.action],fast=compiled[c.action];
    assert.equal(checked,2*c.first);assert.equal(rows.length,c.groups);
    for(const [i,x] of rows.entries())for(const orientation of [false,true]){
      const ts=fast?fast(x.m,orientation):unique(recipeTypes(a,x.m,x.wsId,p,orientation));
      if(fast&&(i===0||i===rows.length-1)){
        assert.deepEqual(ts,unique(recipeTypes(a,x.m,x.wsId,p,orientation)));regression++;
      }
      ids.writeUInt32LE(signature(ts),4*checked++);
    }
  }
  assert.equal(checked,entry.records);
  for(let i=0;i<checked;i++)assert(ids.readUInt32LE(4*i)<sets.length);
  entry.typeSets=await emit(dir,'type-sets.json.gz',Buffer.from(JSON.stringify({schema:'eppa-reverse-type-sets-v1',order:n,sets})+'\n'));
  entry.signatures=await emit(dir,'signatures.bin.gz',ids);
  entry.signatureSets=sets.length;entry.signatureRegression=regression;
  await writeFile(join(dir,'manifest.json'),JSON.stringify(entry,null,2)+'\n');
  console.log('SEMANTIC_REVERSE_SIGNATURES',JSON.stringify({order:n,records:checked,sets:sets.length,regression,packedBytes:entry.typeSets.packedBytes+entry.signatures.packedBytes}));
}
await writeFile(join(reverse,'index.json'),JSON.stringify(index,null,2)+'\n');
