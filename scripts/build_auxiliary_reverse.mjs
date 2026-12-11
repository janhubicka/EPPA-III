#!/usr/bin/env node
// Build the reverse relation from a pinned public snapshot, without duplicating
// semantic hosts or enumerating all labelled copies of their maximal witnesses.
import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir} from 'node:fs/promises';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {spawnSync} from 'node:child_process';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {openCompact,readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock,witnesses} from '../webapp/orbital-recipes.mjs';
import {count} from '../webapp/core.mjs';
import {actionMasks,selectionPatterns,actionPatternMap,recipeTypes} from '../webapp/orbital-reverse.mjs';

const [site,out,native,...requested]=process.argv.slice(2);assert(site&&out&&native);
const hash=b=>createHash('sha256').update(b).digest('hex');
const json=async p=>JSON.parse(await readFile(p,'utf8'));
const root=resolve(site,'compact-catalogue'),registry=await json(join(root,'index.json'));
const wanted=requested.length?requested.map(Number):Object.keys(registry.orders).map(Number);
assert(wanted.every(n=>registry.orders[n])&&wanted.length===new Set(wanted).size);
await mkdir(out,{recursive:true});
const local=async u=>new Response(await readFile(u));
const results=[];
function canonicalizer(){
  const cache=new Map(),types=[],typeIds=new Map();
  function fill(codes){
    const missing=[...new Set(codes)].filter(c=>!cache.has(c));
    for(let i=0;i<missing.length;i+=128){
      const batch=missing.slice(i,i+128),p=spawnSync(native,[],{input:batch.join('\n')+'\n',encoding:'utf8',maxBuffer:64*1024*1024,timeout:120000});
      assert.equal(p.status,0,p.error?.message||p.stderr);
      const rows=p.stdout.trim().split('\n').map(JSON.parse);assert.equal(rows.length,batch.length);
      for(let j=0;j<batch.length;j++){
        const r=rows[j];assert.equal(r.graph6,batch[j]);assert.equal(typeof r.canonical,'string');
        let k=typeIds.get(r.canonical);
        if(k===undefined){k=types.length;types.push(r.canonical);typeIds.set(r.canonical,k);}
        cache.set(r.graph6,k);
      }
    }
    // A cache is not evidence of completeness; clear only the labelled-code
    // optimization, not the exact canonical type dictionary.
    if(cache.size>2_000_000)throw Error('Labelled type cache budget exceeded');
  }
  return {types,fill,id:c=>{assert(cache.has(c));return cache.get(c);}};
}
async function emit(dir,name,obj){
  const raw=Buffer.isBuffer(obj)?obj:Buffer.from(JSON.stringify(obj)+'\n');
  const packed=gzipSync(raw,{level:9});await writeFile(join(dir,name),packed);
  return {file:name,bytes:raw.length,packedBytes:packed.length,sha256:hash(raw)};
}
function selectionCount(r){assert(r.status==='complete'&&r.minimum_vertices===1&&r.witnesses.length);return r.witnesses.length;}
for(const n of wanted){
  const spec=registry.orders[n],file=resolve(root,spec.file),url=pathToFileURL(file),base=new URL('.',url);
  const dir=join(out,'order'+String(n).padStart(2,'0'));await mkdir(dir);
  const C=canonicalizer(),start=Date.now(),semantic=spec.format==='orbital-v1';
  const reader=semantic?await openOrbital(url,local):await openCompact(url,local,spec.packedManifest??null);
  assert.equal(reader.manifest.records,spec.records);assert.equal(reader.manifest.source_sha256,spec.source_sha256);
  let checked=0,orbits=0,independentChecks=0,payload,signatures;
  const candidates=[];
  // The complete ordinary census and browse index are already independently
  // certified. Retain every half-size record for the separate classifier.
  for(let id=0;id<spec.records;id++)if(2*reader.index[5*id]>=n){
    const r=await reader.detail(id);selectionCount(r);
    assert.equal(Math.max(...r.witnesses.map(w=>w.selected_vertices.length)),reader.index[5*id]);
    candidates.push({id,...r});
  }
  if(semantic){
    const tables=reader.actions.map((a,id)=>({id,mode:a.mode,rows:actionMasks(a).map(S=>selectionPatterns(a,S))}));
    C.fill(tables.flatMap(t=>t.rows.flatMap(p=>p.codes.filter(c=>c!==null))));
    for(const t of tables)for(const p of t.rows){p.types=p.codes.map(c=>c===null?null:C.id(c));delete p.codes;}
    const maps=tables.map(t=>actionPatternMap(t.rows)),seenActions=new Set();
    for(const c of reader.manifest.chunks){
      const a=reader.actions[c.action],rows=decodeBlock(a,await readPacked(base,c,local)),P=maps[c.action];
      assert.equal(rows.length,c.groups);assert.equal(checked,2*c.first);
      if(a.mode===0){
        const ws=witnesses(a,rows[0].m,rows[0].wsId);
        const max=Math.max(...ws.map(count));
        assert(ws.every(S=>{const p=P.get(S.toString(16));return p&&p.orbitals.length<=1&&p.types.every(Number.isInteger);}));
        for(let i=0;i<rows.length;i++)assert.equal(reader.index[5*(checked+2*i)],max);
        orbits+=2*rows.length*ws.length;
      }else{
        for(const [i,r] of rows.entries()){
          const ws=witnesses(a,r.m,r.wsId);assert(ws.length);
          assert.equal(Math.max(...ws.map(count)),reader.index[5*(checked+2*i)]);
          const x=recipeTypes(a,r.m,r.wsId,P),y=recipeTypes(a,r.m,r.wsId,P,true);
          assert.equal(x.length,ws.length);assert.equal(y.length,ws.length);orbits+=2*ws.length;
        }
      }
      // Independently decode actual graph records for each action and a
      // deterministic spread of blocks; canonicalize their induced graphs.
      if(!seenActions.has(c.action)||c.first%131072===0||c.first+c.groups===reader.manifest.groups){
        const picks=[0,...(rows.length>1?[rows.length-1]:[])];
        for(const i of picks)for(const orientation of [0,1]){
          const r=await reader.detail(2*(c.first+i)+orientation);selectionCount(r);
          const codes=r.witnesses.map(w=>w.subgraph_graph6);C.fill(codes);
          const actual=codes.map(C.id),predicted=recipeTypes(a,rows[i].m,rows[i].wsId,P,!!orientation);
          assert.deepEqual(actual,predicted,'Factorized reverse type mismatch');independentChecks++;
        }
        seenActions.add(c.action);
      }
      checked+=2*rows.length;
    }
    assert.equal(seenActions.size,reader.actions.length);
    payload=await emit(dir,'reverse.json.gz',{schema:'eppa-orbital-reverse-v1',order:n,types:C.types,actions:tables});
  }else{
    // Exact labelled/mixed legacy orders use a dictionary of canonical
    // maximal types and a shared type-set signature per host. IDs are
    // in the existing compact record order, never a new labelling.
    const ids=Buffer.alloc(4*spec.records),sets=[],keys=new Map();
    for(let lo=0;lo<spec.records;lo+=256){
      const rs=await Promise.all(Array.from({length:Math.min(256,spec.records-lo)},(_,i)=>reader.detail(lo+i)));
      C.fill(rs.flatMap(r=>r.witnesses.map(w=>w.subgraph_graph6)));
      for(const [i,r] of rs.entries()){
        orbits+=selectionCount(r);assert.equal(r.order,n);assert.equal(Math.max(...r.witnesses.map(w=>w.selected_vertices.length)),reader.index[5*(lo+i)]);
        const ts=[...new Set(r.witnesses.map(w=>C.id(w.subgraph_graph6)))].sort((a,b)=>a-b),key=ts.join(',');
        let k=keys.get(key);if(k===undefined){k=sets.length;sets.push(ts);keys.set(key,k);}
        ids.writeUInt32LE(k,4*(lo+i));checked++;
      }
    }
    for(let i=0;i<spec.records;i+=Math.max(1,Math.floor(spec.records/128))){
      const r=await reader.detail(i),ts=[...new Set(r.witnesses.map(w=>C.id(w.subgraph_graph6)))].sort((a,b)=>a-b);
      assert.deepEqual(ts,sets[ids.readUInt32LE(4*i)]);independentChecks++;
    }
    payload=await emit(dir,'reverse.json.gz',{schema:'eppa-labelled-reverse-v1',order:n,types:C.types,sets});
    signatures=await emit(dir,'signatures.bin.gz',ids);
  }
  assert.equal(checked,spec.records);
  const entry={order:n,format:spec.format,source_sha256:spec.source_sha256,archive_manifest_sha256:hash(await readFile(file)),records:checked,maximal_orbits:orbits,types:C.types.length,independentChecks,payload,...(signatures?{signatures}:{}),half_candidates:candidates.length,seconds:(Date.now()-start)/1000};
  // Do not include legacy half candidates in the final publication artifact
  // unless requested by the classifier. All records are source-labelled.
  await writeFile(join(dir,'half-candidates.json'),JSON.stringify(candidates)+'\n');
  await writeFile(join(dir,'manifest.json'),JSON.stringify(entry,null,2)+'\n');
  results.push(entry);console.log('REVERSE_ORDER',JSON.stringify(entry));
}
await writeFile(join(out,'index.json'),JSON.stringify({schema:'eppa-reverse-index-v1',orders:results},null,2)+'\n');
