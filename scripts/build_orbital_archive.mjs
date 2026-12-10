#!/usr/bin/env node
// Full semantic migration pilot. Native canonicalizer at build time;
// independent binary reader at verification time. Never modify inputs.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {gzipSync,gunzipSync,brotliCompressSync,constants} from 'node:zlib';
import {decodeSelection,filterEntry} from '../webapp/compact-catalogue.mjs';
import {unpackGroup,relabel} from '../webapp/compact-pairs.mjs';
import {mask,count,fromMask,imageMask,decode,encode,validGenerator} from '../webapp/core.mjs';
import {graphMask,graphFromMask,canonicalSelection,regularMaxima,usedOrbitals,eligible,prepareTemplates,witnesses,factsFor,record,encodeActions,decodeActions,encodeBlock,decodeBlock,Writer,Reader,sortedUnique,lex,inverse,identity,permutation} from '../webapp/orbital-recipes.mjs';
import {makeNormalizer,locateMask} from './orbital-normalizer.mjs';
import {intrinsicTemplates,IntrinsicBudget} from '../webapp/orbital-intrinsic.mjs';
const [source,out,binary,mode='full',graphIndex,frozen]=process.argv.slice(2);
assert(['full','sample','direct'].includes(mode));
const direct=mode==='direct';if(direct)assert(graphIndex&&frozen);
const full=mode!=='sample',sha=b=>createHash('sha256').update(b).digest('hex');
const gz=b=>gzipSync(b,{level:9}),br=b=>brotliCompressSync(b,{params:{[constants.BROTLI_PARAM_QUALITY]:6}});
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const M=await read(path.join(source,'manifest.json')),n=M.order;
assert.equal(M.schema,direct?'eppa-graph6-only-groups-v1':'eppa-compact-pairs-v2');
const normalizer=makeNormalizer(binary);
// A sampled paired archive has a dense local ordinal space and its own chunks.
// Legacy samples extracted from full archives instead use sample-manifest.json.
const pairedSample=!full&&M.scope==='ordinary-eppa-sample';
const fileList=(full||pairedSample)?M.chunks.map(c=>({path:path.join(source,c.file),c})):
  (await read(path.join(source,'sample-manifest.json'))).sort((a,b)=>lex(a.file,b.file)).map((c,i)=>({path:path.join(source,'sample',String(i).padStart(4,'0')+'.jsonl.gz'),c}));
const expectedGraphs=fileList.reduce((a,{c})=>a+c.rows,0),expectedGroups=expectedGraphs/2;
assert(Number.isInteger(expectedGroups));
await fs.mkdir(out,{recursive:true});
const originalDigest=createHash('sha256'),seen=new Uint8Array(M.records/2),slots=new Map();
let originalBytes=0,groups=0,orbits=0,regular=0,small=0,large=0;
const histogram={},lookupTests=[],pairPos=(i,j)=>{if(i>j)[i,j]=[j,i];return j*(j-1)/2+i;};
const maxOf=ws=>ws.reduce((a,x)=>Math.max(a,count(x)),0);
function parseSparse(q){
  if(q[0]===1){
    const p=q[2],ng=p[5].length/n;
    assert(p[0]===1&&p[3]===n&&p[8]===1&&p[11]==='complete'&&Number.isInteger(ng)&&p[13].length);
    const gs=Array.from({length:ng},(_,i)=>Array.from(p[5].slice(i*n,(i+1)*n),c=>c.charCodeAt(0)-63));
    const ws=p[13].map(w=>mask(decodeSelection(w,n)));
    return {host:p[1],gs,ws,connected:p[6],coconnected:q[7],degree:2*p[4]/n,reversed:q[1],pairMap:q[4]===null?identity(n):Array.from(q[4],c=>c.charCodeAt(0)-63)};
  }
  const rows=unpackGroup(q);assert.equal(rows.length,2);
  const a=rows.find(r=>r.host_graph6===r.computed_from),b=rows.find(r=>r!==a);
  assert(a&&b&&a.order===n&&b.order===n&&a.status==='complete'&&b.status==='complete');
  return {host:a.host_graph6,gs:a.generators,ws:a.witnesses.map(w=>mask(w.selected_vertices)),connected:a.connected,coconnected:b.connected,degree:2*a.edges/n,reversed:rows[0]!==a,pairMap:null};
}
function witnessMasks(a,ws,back){
  const mapped=ws.map(S=>canonicalSelection(a,imageMask(S,back))).sort(lex);
  assert.equal(new Set(mapped).size,mapped.length,'Duplicate source witness orbit');return mapped;
}
function listKey(ws){return ws.map(x=>x.toString(16)).join(',');}
function expectedFacts(r,a,ws){
  const max=maxOf(ws),flags=1|(a.primitive?8:0)|(max===n?16:0);
  assert(Number.isInteger(r.degree)&&r.degree>=0&&r.degree<n);
  return Uint8Array.of(max,1,flags|(r.connected?2:0)|(r.coconnected?4:0),128,r.degree,max,1,flags|(r.coconnected?2:0)|(r.connected?4:0),128,n-1-r.degree);
}
function digest(h,ws,facts){
  // independent reconstruction certificate for an entire normalized
  // record, including every maximal witness representative, not just mu.
  const hash=createHash('sha256');hash.update(h);hash.update('\0'+listKey(ws)+'\0');hash.update(facts);return hash.digest();
}
// Direct mode computes from graph6 only, using the exact full action and
// intrinsic template enumeration, with the frozen ordinary solver as fallback.
const directStats={regular:0,templates:0,fallback:0,templateActions:0,fallbackActions:0};
function connected(A,comp=false){
  const reached=new Set([0]),todo=[0];for(const u of todo)for(let v=0;v<A.length;v++)
    if(u!==v&&Boolean(A[u][v])!==comp&&!reached.has(v)){reached.add(v);todo.push(v);}
  return reached.size===A.length;
}
function directRows(lines){
  const input=lines.map(JSON.parse),p=spawnSync(graphIndex,[],{input:input.map(x=>x[1]).join('\n')+'\n',encoding:'utf8',maxBuffer:128*1024*1024,timeout:120000});
  assert.equal(p.status,0,p.stderr);
  const rows=p.stdout.trim().split('\n').map(JSON.parse);assert.equal(rows.length,input.length);
  const queries=[];
  const computed=rows.map((x,i)=>{
    const [ordinal,h,reversed]=input[i];assert.equal(x.graph6,h);
    const A=decode(h);assert(x.generators.every(g=>validGenerator(A,g)));
    const q=normalizer.normalize(n,x.generators),{action:a,order,back}=q,m=graphMask(a,h,order);
    assert.equal(graphFromMask(a,m),relabel(h,order));
    if(!a.directReady){
      if(a.mode===1)try{
        const t=intrinsicTemplates(a,{maxSteps:3_000_000,maxCandidates:200_000});
        if(t.masks.length>12000)throw new IntrinsicBudget('Template table too large');
        a.templates=t.masks;a.prepared=prepareTemplates(a,t.masks);directStats.templateActions++;
      }catch(e){if(!(e instanceof IntrinsicBudget))throw e;a.mode=2;a.all=null;}
      if(a.mode===2)directStats.fallbackActions++;
      a.directReady=true;
    }
    let ws=null;
    if(a.mode===2){queries.push({id:i,graph6:x.edges>n*(n-1)/4?relabel(h,identity(n),true):h});directStats.fallback++;}
    else {ws=witnesses(a,m);directStats[a.mode===0?'regular':'templates']++;}
    const r={host:h,gs:x.generators,connected:connected(A),coconnected:connected(A,true),degree:2*x.edges/n,reversed,pairMap:null};
    return {ordinal,r,a,order,back,m,ws};
  });
  if(queries.length){
    const p=spawnSync('python3',['scripts/direct-orbital-fallback.py',frozen,'60'],{input:JSON.stringify(queries),encoding:'utf8',maxBuffer:128*1024*1024,timeout:420000});
    assert.equal(p.status,0,p.stderr);
    const replies=p.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);assert.equal(replies.length,queries.length);
    for(const [i,x] of replies.entries()){
      assert.equal(x.id,queries[i].id);
      if(x.status!=='complete')throw Error('Direct archive incomplete: '+JSON.stringify({ordinal:computed[x.id].ordinal,status:x.status}));
      const c=computed[x.id];c.ws=witnessMasks(c.a,x.selections.map(mask),c.back);
    }
  }
  for(const c of computed){assert(c.ws?.length);c.r.ws=c.ws.map(S=>imageMask(S,c.order));}
  return computed;
}
for(const [chunkNo,{path:p,c}] of fileList.entries()){
  const z=await fs.readFile(p);originalBytes+=z.length;
  assert.equal(z.length,c.packedBytes);const bytes=gunzipSync(z);
  assert.equal(bytes.length,c.bytes);assert.equal(sha(bytes),c.sha256);
  originalDigest.update(bytes);
  const lines=bytes.toString('utf8').trimEnd().split('\n');assert.equal(lines.length*2,c.rows);
  const computed=direct?directRows(lines):null;
  for(const [i,line] of lines.entries()){
    const [ordinal,q]=JSON.parse(line);
    assert(Number.isInteger(ordinal)&&ordinal>=0&&ordinal<seen.length&&!seen[ordinal]);seen[ordinal]=1;
    const r=direct?computed[i].r:parseSparse(q),{action:a,order,back}=direct?{action:computed[i].a,order:computed[i].order,back:computed[i].back}:normalizer.normalize(n,r.gs);
    const m=direct?computed[i].m:graphMask(a,r.host,order),ws=direct?computed[i].ws:witnessMasks(a,r.ws,back);
    assert.equal(maxOf(ws),maxOf(r.ws));
    const f=expectedFacts(r,a,ws),h=graphFromMask(a,m);
    // Compare with direct relabelling on a deterministic spread and on
    // every nonregular high-occupancy graph. graphMask already checks all
    // original adjacencies for EVERY graph.
    if(!direct&&(groups%257===0||maxOf(ws)>n/3)){
      assert.equal(h,relabel(r.host,order));
      const rows=unpackGroup(q),x=rows.find(r=>r.host_graph6===r.computed_from);
      assert.equal(x.host_graph6,r.host);
      assert.deepEqual(witnessMasks(a,x.witnesses.map(w=>mask(w.selected_vertices)),back),ws);
      if(r.pairMap){
        const y=rows.find(r=>r!==x),denseOrder=order.map(v=>r.pairMap[v]),denseBack=inverse(denseOrder);
        assert.equal(relabel(y.host_graph6,denseOrder),graphFromMask(a,m,true));
        assert.deepEqual(witnessMasks(a,y.witnesses.map(w=>mask(w.selected_vertices)),denseBack),ws);
      }
    }
    if(a.mode===0){
      assert.deepEqual(ws,a.regular??(a.regular=regularMaxima(a)));
      regular++;
    }else if(a.mode===1){
      for(const S of ws){
        a.selectionTypes??=new Map();let o=a.selectionTypes.get(S);if(!o){o=usedOrbitals(S,a);a.selectionTypes.set(S,o);}
        assert(eligible(o,m));a.templatesSet.add(S);
      }
      small++;
    }else large++;
    const k=maxOf(ws);histogram[k]=(histogram[k]||0)+2;orbits+=ws.length;
    // Store a source-group locator and a small certificate, not the
    // redundant original graph6 or generator list. For exact list fallback
    // preserve the full transported maximal-orbit list.
    a.records.push({m,ws:a.mode===0?null:ws,ordinal,reversed:r.reversed,expected:digest(h,ws,f),f});
    groups++;
    if(lookupTests.length<128&&(groups%Math.max(1,Math.floor(expectedGroups/128))===0||groups===1))
      lookupTests.push({a,m,host:r.host,gs:r.gs,ordinal});
  }
  if((chunkNo+1)%100===0||chunkNo+1===fileList.length)console.log('ORBITAL_SOURCE',n,chunkNo+1,fileList.length,groups,JSON.stringify(normalizer.stats()));
}
assert.equal(groups,expectedGroups);if(full||pairedSample)assert.equal(seen.reduce((a,b)=>a+b,0),seen.length);
const actions=[...normalizer.actions.values()].sort((a,b)=>b.records.length-a.records.length||lex(a.key,b.key));
let templateCount=0,listCount=0,modeFallback=0,graphId=0;
for(const a of actions){
  a.records.sort((x,y)=>lex(x.m,y.m));
  assert(a.records.every((r,i)=>!i||r.m>a.records[i-1].m),'Duplicate recipe mask');
  if(a.mode===1){
    a.templates=[...a.templatesSet].sort(lex);
    // Avoid a quadratic explosion for rare large template dictionaries.
    // Fallback retains the complete canonicalized orbit lists exactly.
    if(a.templates.length>12000){a.mode=2;a.all=null;modeFallback++;}
    else {a.prepared=prepareTemplates(a,a.templates);templateCount+=a.templates.length;}
  }
  if(a.mode===2){
    const map=new Map();a.lists=[];
    for(const r of a.records){
      const key=listKey(r.ws);if(!map.has(key)){map.set(key,a.lists.length);a.lists.push(r.ws);}r.wsId=map.get(key);
    }
    listCount+=a.lists.length;
  }
  a.locator=new Map();
  for(const r of a.records){
    a.locator.set(r.m,r.ordinal);assert(!slots.has(r.ordinal));slots.set(r.ordinal,{id:graphId++,reversed:r.reversed});
  }
}
assert.equal(graphId,groups);
async function emit(file,data){
  const packed=gz(data);const p=path.join(out,file);await fs.mkdir(path.dirname(p),{recursive:true});await fs.writeFile(p,packed);
  return {file,bytes:data.length,packedBytes:packed.length,sha256:sha(data),brotliBytes:br(data).length};
}
const dict=await emit('actions.bin.gz',encodeActions(actions)),decoded=decodeActions(gunzipSync(await fs.readFile(path.join(out,dict.file))));
assert.equal(decoded.length,actions.length);
const chunks=[],browse=new Uint8Array(10*groups),ordinals=new Writer();
let checked=0,decodedOrbits=0,decodedFacts=0,recipeBytes=0,recipeBr=0;
const intrinsicAudit={actions:0,regularActions:0,groups:0,budgetExhausted:0,largeActions:0,steps:0,candidates:0,templates:0};
const verifyDigest=createHash('sha256');
for(const [id,a] of actions.entries()){
  const b=decoded[id];assert.equal(b.key,a.key);assert.equal(b.n,n);assert.equal(b.mode,a.mode);
  // Independently derive a full intrinsic table without using any original
  // graph-level witness list. Keep the decoded original-list table separate.
  let independent=null;
  if(b.mode===0){intrinsicAudit.regularActions++;intrinsicAudit.groups+=a.records.length;}
  else if(b.mode===1){
    try{
      const t=intrinsicTemplates(b,{maxSteps:3_000_000,maxCandidates:200_000});
      if(t.masks.length>12000)throw new IntrinsicBudget('Intrinsic template dictionary too large for this pilot');
      independent={...b,templates:t.masks,prepared:prepareTemplates(b,t.masks)};
      intrinsicAudit.actions++;intrinsicAudit.steps+=t.steps;intrinsicAudit.candidates+=t.candidates;intrinsicAudit.templates+=t.masks.length;
      intrinsicAudit.groups+=a.records.length;
    }catch(e){if(!(e instanceof IntrinsicBudget))throw e;intrinsicAudit.budgetExhausted++;}
  }else intrinsicAudit.largeActions++;
  if(independent)console.log('INTRINSIC_REAL_ACTION',n,id,b.all.length,independent.templates.length,a.records.length);
  // One block per <=4096 complementary pairs. The format is random
  // access, with per-block checksums and no whole-order JSON decoding.
  for(let offset=0;offset<a.records.length;offset+=4096){
    const rows=a.records.slice(offset,offset+4096),raw=encodeBlock(a,rows);
    const c=await emit('blocks/'+String(id).padStart(5,'0')+'/'+String(Math.floor(offset/4096)).padStart(5,'0')+'.bin.gz',raw);
    const received=gunzipSync(await fs.readFile(path.join(out,c.file)));assert.equal(sha(received),c.sha256);
    const ds=decodeBlock(b,received);assert.equal(ds.length,rows.length);
    recipeBytes+=c.packedBytes;recipeBr+=c.brotliBytes;
    chunks.push({...c,action:id,first:checked,groups:ds.length,firstMask:ds[0].m.toString(16),lastMask:ds.at(-1).m.toString(16)});
    for(const [i,x] of ds.entries()){
      const r=rows[i];assert.equal(x.m,r.m);
      const ws=witnesses(b,x.m,x.wsId),facts=factsFor(b,x.m,ws);
      if(independent)assert.deepEqual(witnesses(independent,x.m),ws,'Independently computed intrinsic table disagrees');
      assert.deepEqual(facts,r.f,'Decoded browse facts differ');
      if(r.ws)assert.deepEqual(ws,r.ws,'Decoded maximal witness orbits differ');
      const h=graphFromMask(b,x.m);
      const got=digest(h,ws,facts);assert(got.equals(r.expected),'Decoded semantic record certificate mismatch');
      verifyDigest.update(got);decodedOrbits+=ws.length;decodedFacts++;
      browse.set(facts,10*checked);
      ordinals.var(2*r.ordinal+Number(r.reversed));checked++;
    }
  }
  if(id%100===0)console.log('ORBITAL_DECODE',n,id,actions.length,checked);
}
assert.equal(checked,groups);assert.equal(decodedOrbits,orbits);assert.equal(decodedFacts,groups);
// Test graph lookup after arbitrary relabellings. Use a fresh native
// normalizer (not the original record's cache), then exact mask orbit
// search. The result also carries the map needed to transport a selection
// back to the query labelling.
const queries=makeNormalizer(binary);let lookupChecked=0,lookupMax=0;
for(const t of lookupTests){
  const p=identity(n).map((_,i)=>(i+7)%n).reverse(),back=inverse(p);
  const code=relabel(t.host,p),gs=t.gs.map(g=>p.map(v=>back[g[v]]));
  const {action:q,order}=queries.normalize(n,gs);
  assert.equal(q.key,t.a.key);
  const m=graphMask(q,code,order),hit=locateMask(q,m,x=>t.a.locator.get(x));
  assert(hit&&hit.hit===t.ordinal,'Relabelled graph lookup failed');
  const rec=graphFromMask(t.a,t.m),newToQuery=order.map((_,i)=>order[inverse(hit.vertexMap)[i]]);
  assert.equal(relabel(code,newToQuery),rec,'Lookup isomorphism is not exact');
  lookupChecked++;lookupMax=Math.max(lookupMax,hit.examined);
}
const browseSpec=await emit('search.bin.gz',browse),ordinalSpec=await emit('source-ordinals.bin.gz',ordinals.finish());
const manifest={schema:'eppa-orbital-recipes-v1',order:n,scope:full?'complete-semantic':'sample-semantic',source_commit:M.source_commit,source_sha256:M.source_sha256,records:checked*2,groups:checked,actions:actions.length,dictionary:dict,browse:browseSpec,sourceOrdinals:ordinalSpec,chunks,
  limitations:['Original graph6 labellings and generator lists are not stored.','Native full-action lookup tested; standalone browser graph6 canonicalizer not supplied.','Legacy classification/obstacle sidecars are not part of this ordinary semantic archive.']};
await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify(manifest)+'\n');
const manifestBytes=(await fs.stat(path.join(out,'manifest.json'))).size;
const report={schema:'eppa-orbital-archive-audit-v1',order:n,full,graphs:checked*2,complementGroups:checked,originalDetailBytes:originalBytes,
  ...normalizer.stats(),regularGraphs:2*regular,smallGroupGraphs:2*small,largeGroupGraphs:2*large,templates:templateCount,exactLists:listCount,modeFallback,
  witnessOrbits:orbits,maximumHistogram:histogram,verifiedSemanticSha256:verifyDigest.digest('hex'),sourceSampleSha256:originalDigest.digest('hex'),
  dictionary:dict,recipeBytes,recipeBr,browse:browseSpec,sourceOrdinals:ordinalSpec,manifestBytes,
  semanticGzipBytes:dict.packedBytes+recipeBytes,semanticBrotliBytes:dict.brotliBytes+recipeBr,
  fullGzipBytes:dict.packedBytes+recipeBytes+browseSpec.packedBytes+ordinalSpec.packedBytes+manifestBytes,
  fullBrotliEstimate:dict.brotliBytes+recipeBr+browseSpec.brotliBytes+ordinalSpec.brotliBytes+manifestBytes,
  exactLookupTests:lookupChecked,maxLookupStates:lookupMax,intrinsicAudit,...(direct?{graph6Only:true,directStats}: {})};
await fs.writeFile(path.join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
console.log('ORBITAL_ARCHIVE_VERIFIED',JSON.stringify(report));
