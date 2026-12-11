#!/usr/bin/env node
// Full-archive profile builder. Every record receives a profile locator;
// unresolved profiles and coherence checks remain explicit, never negative.
import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir,mkdtemp,rm} from 'node:fs/promises';
import {openSync,closeSync,writeSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {spawnSync} from 'node:child_process';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {openCompact,readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock,graphFromMask,graphMask,witnesses,canonicalSelection,lex,sortedUnique,identity} from '../webapp/orbital-recipes.mjs';
import {decode,encode,induced,fromMask,mask,count,imageMask,coherent,budget} from '../webapp/core.mjs';
import {downwardProfile,AuxiliaryBudget} from '../webapp/orbital-auxiliary.mjs';
import {selectionPattern,strictCounter,reconstructObstacles} from '../webapp/auxiliary-obstacle-patterns.mjs';
import {makeNormalizer} from './orbital-normalizer.mjs';
import {sharedCoherence} from './shared_coherence.mjs';
import {emitProfilePayload} from './stream_auxiliary_profiles.mjs';

const [site,out,native,setIndex,actionIndex,obstacle,...orders]=process.argv.slice(2);
assert(site&&out&&native&&setIndex&&actionIndex&&obstacle&&orders.length);
const root=resolve(site,'compact-catalogue'),json=async p=>JSON.parse(await readFile(p,'utf8'));
const reg=(await json(join(root,'index.json'))).orders,legacy=new Map((await json(join(site,'analysis/index.json'))).orders.map(x=>[x.order,x]));
const local=async u=>new Response(await readFile(u));
const sha=b=>createHash('sha256').update(b).digest('hex');
await mkdir(out,{recursive:true});
function run(binary,input,timeout=20000){
  const p=spawnSync(binary,[],{input,encoding:'utf8',timeout,maxBuffer:64*1024*1024});
  if(p.error?.code==='ETIMEDOUT')throw new AuxiliaryBudget('Native computation time limit');
  assert.equal(p.status,0,p.error?.message||p.stderr);
  return p.stdout.trimEnd().split('\n');
}
function orbitKeys(code,ss){
  const keys=[];
  for(let i=0;i<ss.length;i+=512){
    const batch=ss.slice(i,i+512);
    keys.push(...run(setIndex,batch.map(S=>code+' '+S.toString(16)).join('\n')+'\n'));
  }
  assert.equal(keys.length,ss.length);return keys;
}
function typeDictionary(){
  const types=[],ids=new Map(),cache=new Map();
  function fill(codes){
    const missing=[...new Set(codes)].filter(c=>!cache.has(c));
    for(let i=0;i<missing.length;i+=128){
      const batch=missing.slice(i,i+128),rows=run(native,batch.join('\n')+'\n').map(JSON.parse);
      assert.equal(rows.length,batch.length);
      rows.forEach((r,j)=>{
        assert.equal(r.graph6,batch[j]);let id=ids.get(r.canonical);
        if(id===undefined){id=types.length;types.push(r.canonical);ids.set(r.canonical,id);}
        cache.set(r.graph6,id);
      });
    }
  }
  return {types,fill,id:c=>{assert(cache.has(c));return cache.get(c);},trim:()=>{if(cache.size>50000)cache.clear();}};
}
function cluster(A,c=false){
  const edge=(i,j)=>i!==j&&A[i][j]!==c;
  for(let v=0;v<A.length;v++)for(let i=0;i<A.length;i++)if(edge(v,i))
    for(let j=i+1;j<A.length;j++)if(edge(v,j)&&!edge(i,j))return false;
  return true;
}
function nativeCheck(code,a,ws,profile,m,types,limit=3000){
  const A=decode(code),max=Math.max(...ws.map(count));
  let comb=1,upper=1;
  for(let k=1;k<=Math.min(a.n,max+1)&&upper<=300000;k++){
    comb=comb*(a.n-k+1)/k;upper+=comb;
  }
  // Do not ask the old labelled enumerator to materialize a huge Boolean lattice.
  if(max!==a.n&&upper>300000)return 'not-attempted-expansion';
  const q=[code,a.gs.length,...a.gs.flat(),ws.length,...ws.map(String)].join(' ')+'\n';
  let actual;
  try{actual=run(obstacle,q,limit).map(JSON.parse);}
  catch(e){if(e instanceof AuxiliaryBudget)return 'timeout';throw e;}
  assert.equal(actual.length,1);assert.equal(actual[0].host_graph6,code);
  const expected=reconstructObstacles(profile,m,types),actualMasks=actual[0].obstacles.map(o=>mask(o.selected_vertices)),predMasks=expected.map(o=>BigInt('0x'+o.mask));
  const keys=orbitKeys(code,[...actualMasks,...predMasks]);
  const left=new Map(actualMasks.map((S,i)=>[keys[i],actual[0].obstacles[i].strict]));
  const right=new Map(predMasks.map((S,i)=>[keys[actualMasks.length+i],expected[i].strict]));
  assert.equal(left.size,actualMasks.length);assert.equal(right.size,predMasks.length);
  assert.deepEqual([...left].sort(),[...right].sort(),'Independent labelled dual discrepancy');
  return 'verified';
}
async function emit(dir,file,raw){
  if(!Buffer.isBuffer(raw))raw=Buffer.from(JSON.stringify(raw)+'\n');
  const z=gzipSync(raw,{level:9});await writeFile(join(dir,file),z);
  return {file,bytes:raw.length,packedBytes:z.length,sha256:sha(raw)};
}
const reports=[];
// Abort a bounded order cleanly before the V8 heap limit. An incomplete order
// cannot emit an index certificate. The next order uses a fresh process.
function memoryCheckpoint(n,where){
  let u=process.memoryUsage();
  if(u.heapUsed>2400*1024*1024&&global.gc){global.gc();u=process.memoryUsage();}
  if(u.heapUsed>2800*1024*1024)throw new AuxiliaryBudget('Heap guard at order '+n+' '+where+' (MiB '+Math.round(u.heapUsed/1048576)+')');
  if(where==='opened')console.log('AUXILIARY_MEMORY',n,where,JSON.stringify(u));
}
for(const n of orders.map(Number)){
  const spec=reg[n];assert(spec&&spec.auxiliary);
  const file=join(root,spec.file),url=pathToFileURL(file),base=new URL('.',url);
  assert.equal(sha(await readFile(file)),spec.auxiliary.archive_manifest_sha256);
  const semantic=spec.format==='orbital-v1';
  console.log('OPEN_AUXILIARY_ORDER',n,spec.records,semantic?'semantic':'labelled');
  const reader=semantic?await openOrbital(url,local):await openCompact(url,local,spec.packedManifest??null);
  memoryCheckpoint(n,'opened');
  assert.equal(reader.manifest.records,spec.records);
  const start=Date.now(),dir=join(out,'order'+String(n).padStart(2,'0'));await mkdir(dir);
  const C=typeDictionary(),normalizer=semantic||n===1?null:makeNormalizer(actionIndex,{maxTransientKeys:2048});
  const actions=[],actionIds=new Map(),profiles=[],profileMap=new Map(),coherenceCaches=new Map();
  const scratch=await mkdtemp(join(tmpdir(),'eppa-profiles-')),spool=join(scratch,'profiles.ndjson'),spoolFd=openSync(spool,'w');
  function coherenceCache(aid){
    let c=coherenceCaches.get(aid);
    if(c){coherenceCaches.delete(aid);if(c.size>20000)c.clear();}
    else c=new Map();
    coherenceCaches.set(aid,c);
    while(coherenceCaches.size>8)coherenceCaches.delete(coherenceCaches.keys().next().value);
    return c;
  }
  function totals(xs){
    const t={yes:0,no:0,unknown:0};
    for(const st of xs) {assert(Object.hasOwn(t,st));t[st]++;}
    return t;
  }
  function finishProfile(p,a){
    const {strict,...stored}=p;
    writeSync(spoolFd,JSON.stringify(stored)+'\n');
    a.cache?.clear();
    const summary={id:p.id,hosts:0,obstaclesComplete:p.obstaclesComplete,coherenceComplete:p.coherenceComplete,
      obstacleCount:p.obstacles?.length??0,strict,maximal:totals(p.maximal_statuses),positive:totals(p.coherence??[])};
    profiles[p.id]=summary;return summary;
  }
  const signatures=Buffer.alloc(4*(semantic?reader.manifest.groups:spec.records));
  // Labelled archive coordinates: canonical profile vertex -> original
  // vertex. This is needed to show the actual marked obstruction.
  const transports=semantic?null:Buffer.alloc(n*spec.records);
  let records=0,groups=0,obstacleHosts=0,coherenceHosts=0,obstacleOrbits=0,strictOrbits=0;
  let maximalYes=0,maximalNo=0,maximalUnknown=0,positiveYes=0,positiveNo=0,positiveUnknown=0;
  let profileUnknown=0,dualVerified=0,dualSkipped=0,coherenceRegression=0;
  let auditedLegacy=0,gapSpent=0;
  const limits={maxOrbits:12000,maxQueries:350000,deadlineMs:25000};
  function registerAction(a){
    if(!actionIds.has(a)){
      actionIds.set(a,actions.length);actions.push(a);
    }
    return actionIds.get(a);
  }
  const trivial={n:1,gs:[[0]],ids:[],pairs:[],all:[[0]],mode:0,key:'',cache:new Map()};
  function profileFor(a,ws,m,code){
    const aid=registerAction(a),maxima=sortedUnique(ws),key=aid+':'+maxima.join(',');
    assert(maxima.length===ws.length,'Duplicate maximal orbit after transport');
    if(profileMap.has(key))return profiles[profileMap.get(key)];
    memoryCheckpoint(n,'profile '+profiles.length);
    // All three are optional memoization caches, not output certificates.
    // Clear between complete profiles, never while a profile is being built.
    a.cache?.clear();
    const restrictionCache=coherenceCache(aid);
    C.trim();
    const id=profiles.length,p={id,action:aid,maxima:maxima.map(S=>S.toString(16)),maximal_statuses:Array(maxima.length).fill('unknown'),hosts:0,status:'unknown',obstaclesComplete:false,coherenceComplete:false};
    profiles.push(p);profileMap.set(key,id);
    code=typeof code==='function'?code():code;
    const A=decode(code),full=(1n<<BigInt(n))-1n,homogeneous=maxima.length===1&&maxima[0]===full;
    // The ordinary census already establishes that a full positive host
    // has no obstacles. Cluster graphs also have coherent sections for
    // every subset, without enumerating a large symmetric group.
    if(homogeneous&&(cluster(A)||cluster(A,true))){
      Object.assign(p,{status:'homogeneous-structural',obstaclesComplete:true,coherenceComplete:true,allPositiveCoherent:true,
        maximal_statuses:['yes'],positive:[],obstacles:[],strict:()=>0});
      return finishProfile(p,a);
    }
    const keyBatch=a.all?ss=>ss.map(S=>canonicalSelection(a,S).toString(16)):ss=>orbitKeys(code,ss);
    try{
      const q=downwardProfile(n,maxima,keyBatch,limits);
      const positive=q.positive.filter(S=>S>0n).map(S=>selectionPattern(a,S,true));
      const bad=q.obstacles.map(S=>selectionPattern(a,S,false));
      C.fill([...positive,...bad].flatMap(x=>x.codes.filter(c=>c!==null)));
      for(const row of [...positive,...bad]){row.types=row.codes.map(c=>c===null?null:C.id(c));delete row.codes;}
      p.positive=positive;p.obstacles=bad;p.strict=strictCounter(p);p.obstaclesComplete=true;
      const gapStart=Date.now();
      const coh=sharedCoherence(a,A,q,restrictionCache,{gap:gapSpent<240000,gapTimeout:5000,maxGapSets:64});
      gapSpent+=Date.now()-gapStart;
      const byKey=new Map(keyBatch(q.positive).map((k,i)=>[k,i]));
      p.maximal_statuses=keyBatch(maxima).map(k=>{assert(byKey.has(k));return coh.status[byKey.get(k)];});
      p.coherence=coh.status.filter((_,i)=>q.positive[i]>0n);
      p.coherence_methods=coh.method.filter((_,i)=>q.positive[i]>0n);
      p.coherenceComplete=!p.coherence.includes('unknown');
      p.status='complete-obstacles';p.queried=q.queried;
      // Independently check profile type tables at this actual colouring.
      const expected=reconstructObstacles(p,m,C.types);
      assert.equal(p.strict(m),expected.filter(o=>o.strict).length);
      const codes=[...positive,...bad].map(x=>encode(induced(A,fromMask(BigInt('0x'+x.mask),n))));
      C.fill(codes);
      const predicted=[...positive,...bad].map(x=>{
        let c=0;for(const [i,o] of x.orbitals.entries())if(m&(1n<<BigInt(o)))c|=1<<i;
        return x.types[c];
      });
      assert.deepEqual(predicted,codes.map(C.id));
      // Compare a deterministic sample against the original independent
      // labelled dual and browser coherence checker. All profiles are
      // constructed exactly; these comparisons are extra regression checks.
      if(dualVerified<64&&id<256){
        p.nativeDual=nativeCheck(code,a,maxima,p,m,C.types);
        if(p.nativeDual==='verified')dualVerified++;else dualSkipped++;
      }
      if(a.all&&coherenceRegression<500){
        for(const [i,S] of q.positive.entries()){
          if(!S||count(S)>6||coherenceRegression>=500)continue;
          const r=coherent(A,fromMask(S,n),a.gs,true,budget(100,500000),1000,false);
          if(r.status!=='unknown'&&coh.status[i]!=='unknown')assert.equal(r.status,coh.status[i],'Independent coherence regression');
          coherenceRegression++;
        }
      }
    }catch(e){
      if(!(e instanceof AuxiliaryBudget))throw e;
      p.reason=e.message;profileUnknown++;
      if(homogeneous){p.obstaclesComplete=true;p.obstacles=[];p.strict=()=>0;}
      // No partial profile is advertised as a complete obstacle or
      // coherence result. The complete ordinary census remains unchanged.
    }
    if(id%100===0)console.log('PROFILE_PROGRESS',n,id+1,actions.length,records,profileUnknown,Date.now()-start);
    return finishProfile(p,a);
  }
  function account(p,m,weight,legacyCount=null){
    p.hosts+=weight;records+=weight;
    if(p.obstaclesComplete){
      obstacleHosts+=weight;obstacleOrbits+=weight*p.obstacleCount;
      const strict=p.strict(m);assert(strict>=0&&strict<=p.obstacleCount);
      strictOrbits+=weight*strict;
      if(legacyCount!==null){assert.equal(p.obstacleCount,legacyCount,'Legacy per-host obstacle count differs');auditedLegacy++;}
    }
    if(p.coherenceComplete)coherenceHosts+=weight;
    maximalYes+=weight*p.maximal.yes;maximalNo+=weight*p.maximal.no;maximalUnknown+=weight*p.maximal.unknown;
    positiveYes+=weight*p.positive.yes;positiveNo+=weight*p.positive.no;positiveUnknown+=weight*p.positive.unknown;
  }
  if(semantic){
    let previousAction=null;
    for(const c of reader.manifest.chunks){
      memoryCheckpoint(n,'chunk '+c.first);
      if(previousAction!==null&&previousAction!==c.action){
        const previous=reader.actions[previousAction];previous.cache?.clear();delete previous.prepared;
      }
      previousAction=c.action;
      const a=reader.actions[c.action],rows=decodeBlock(a,await readPacked(base,c,local));
      assert.equal(c.first,groups);assert.equal(rows.length,c.groups);
      const all=(1n<<BigInt(a.pairs.length))-1n;
      let regularProfile=null;
      for(const row of rows){
        const ws=witnesses(a,row.m,row.wsId);
        const p=regularProfile??profileFor(a,ws,row.m,()=>graphFromMask(a,row.m));
        if(a.mode===0)regularProfile=p;
        signatures.writeUInt32LE(p.id,4*groups++);
        // Strictness and coherence are complement invariant. Check a
        // deterministic sample of the actual complementary colourings.
        if(p.obstaclesComplete&&(groups%32768===1))assert.equal(p.strict(row.m),p.strict(all^row.m));
        account(p,row.m,2);
      }
    }
    assert.equal(groups,reader.manifest.groups);
  }else{
    for(let lo=0;lo<spec.records;lo+=128){
      memoryCheckpoint(n,'record '+lo);
      const rows=await Promise.all(Array.from({length:Math.min(128,spec.records-lo)},(_,i)=>legacy.has(n)?reader.detailWithFacts(lo+i):reader.detail(lo+i)));
      for(const [i,item] of rows.entries()){
        const r=item.record??item,id=lo+i;assert.equal(records,id);
        assert(r.status==='complete'&&r.minimum_vertices===1&&r.witnesses.length);
        const norm=n===1?{action:trivial,order:[0],back:[0]}:normalizer.normalize(n,r.generators),a=norm.action;
        const m=n===1?0n:graphMask(a,r.host_graph6,norm.order);
        const code=n===1?r.host_graph6:graphFromMask(a,m);
        const ws=r.witnesses.map(w=>mask(w.selected_vertices.map(v=>norm.back[v])));
        // Only small groups are explicitly canonicalized here. For a
        // large group an exact raw-mask key is safe (less sharing only).
        const maxima=a.all?ws.map(S=>canonicalSelection(a,S)):ws;
        const p=profileFor(a,maxima,m,code);
        signatures.writeUInt32LE(p.id,4*id);
        transports.set(norm.order,n*id);
        account(p,m,1,legacy.has(n)?item.facts.obstacle_count:null);
      }
    }
  }
  assert.equal(records,spec.records);
  assert.equal(profiles.reduce((s,p)=>s+p.hosts,0),records);
  assert.equal(maximalYes+maximalNo+maximalUnknown,spec.auxiliary.maximal_orbits,'Maximal coherence coverage differs from reverse index');
  if(legacy.has(n)&&obstacleHosts===records){
    assert.equal(obstacleOrbits,legacy.get(n).obstacle_orbits,'Legacy obstacle orbit total differs');
    assert.equal(strictOrbits,legacy.get(n).strict_orbits,'Legacy strict orbit total differs');
  }
  memoryCheckpoint(n,'serialize');
  closeSync(spoolFd);
  const payload=await emitProfilePayload(dir,spool,{schema:'eppa-shared-obstacles-coherence-v1',order:n,source_sha256:spec.source_sha256,
    archive_manifest_sha256:spec.auxiliary.archive_manifest_sha256,semantic,types:C.types,
    actions:actions.map(a=>({n:a.n,gs:a.gs,ids:Array.from(a.ids),mode:a.mode}))},profiles);
  await rm(scratch,{recursive:true,force:true});
  const locators=await emit(dir,'profile-ids.bin.gz',signatures);
  const transport=transports?await emit(dir,'transports.bin.gz',transports):null;
  const entry={order:n,records,source_sha256:spec.source_sha256,archive_manifest_sha256:spec.auxiliary.archive_manifest_sha256,format:spec.format,
    profiles:profiles.length,actions:actions.length,profileUnknown,obstacleHosts,obstacleOrbits,strictOrbits,obstaclesComplete:obstacleHosts===records,
    coherenceHosts,coherenceComplete:coherenceHosts===records,maximalYes,maximalNo,maximalUnknown,positiveYes,positiveNo,positiveUnknown,
    dualVerified,dualSkipped,coherenceRegression,auditedLegacy,types:C.types.length,payload,locators,...(transport?{transport}:{}),
    packedBytes:payload.packedBytes+locators.packedBytes+(transport?.packedBytes??0),seconds:(Date.now()-start)/1000};
  await writeFile(join(dir,'manifest.json'),JSON.stringify(entry,null,2)+'\n');
  reports.push(entry);await writeFile(join(out,'index.json'),JSON.stringify({schema:'eppa-shared-auxiliary-index-v1',orders:reports},null,2)+'\n');
  console.log('FULL_AUXILIARY_PROFILE_ORDER',JSON.stringify(entry));
}
