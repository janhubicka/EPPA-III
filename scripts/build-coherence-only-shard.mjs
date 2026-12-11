#!/usr/bin/env node
// Independent bounded shards of the coherence-only catalogue. Each shard
// processes a disjoint half-open range (semantic complement pairs or
// labelled records). No obstacle enumeration or canonical type computation.
import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir,rename} from 'node:fs/promises';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {spawnSync} from 'node:child_process';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {openCompact,readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock,graphFromMask,graphMask,witnesses,canonicalSelection,sortedUnique} from '../webapp/orbital-recipes.mjs';
import {decode,fromMask,mask,count,coherent,budget} from '../webapp/core.mjs';
import {AuxiliaryBudget} from '../webapp/orbital-auxiliary.mjs';
import {makeNormalizer} from './orbital-normalizer.mjs';
import {makeActionCoherence} from './action-coherence-cache.mjs';

const [site,out,setIndex,actionIndex,n0,lo0,hi0]=process.argv.slice(2),n=Number(n0),lo=Number(lo0),hi=Number(hi0);
assert(site&&out&&setIndex&&actionIndex&&Number.isInteger(n)&&Number.isInteger(lo)&&Number.isInteger(hi)&&lo>=0&&hi>lo);
const root=resolve(site,'compact-catalogue'),json=async p=>JSON.parse(await readFile(p,'utf8'));
const spec=(await json(join(root,'index.json'))).orders[n],local=async u=>new Response(await readFile(u));
const sha=b=>createHash('sha256').update(b).digest('hex');
const archive=join(root,spec.file),url=pathToFileURL(archive),base=new URL('.',url);
assert.equal(sha(await readFile(archive)),spec.auxiliary.archive_manifest_sha256);
const semantic=spec.format==='orbital-v1',reader=semantic?await openOrbital(url,local):await openCompact(url,local,spec.packedManifest??null);
const weight=semantic?2:1,total=spec.records/weight;
assert.equal(reader.manifest.records,spec.records);assert(hi<=total);
const start=Date.now(),dir=join(out,'order'+n,'shard-'+lo+'-'+hi),temp=dir+'.tmp';
await mkdir(temp,{recursive:true});
function orbitKeys(code,ss){
  assert(code);const keys=[];
  for(let i=0;i<ss.length;i+=512){
    const batch=ss.slice(i,i+512),p=spawnSync(setIndex,[],{input:batch.map(S=>code+' '+S.toString(16)).join('\n')+'\n',encoding:'utf8',timeout:20000,maxBuffer:16*1024*1024});
    if(p.error?.code==='ETIMEDOUT')throw new AuxiliaryBudget('Native marked orbit time limit');
    assert.equal(p.status,0,p.error?.message||p.stderr);
    const k=p.stdout.trimEnd().split('\n');assert.equal(k.length,batch.length);keys.push(...k);
  }
  return keys;
}
const normalizer=semantic?null:makeNormalizer(actionIndex,{maxTransientKeys:2048});
const actions=[],actionIds=new Map(),profiles=[],profileMap=new Map(),solver=[];
const signatures=Buffer.alloc(4*(hi-lo)),transports=semantic?null:Buffer.alloc(n*(hi-lo));
let records=0,completeHosts=0,yes=0,no=0,unknown=0,regression=0;
function register(a){
  if(!actionIds.has(a)){
    const id=actions.length;actionIds.set(a,id);actions.push(a);
    solver.push(makeActionCoherence(a,orbitKeys,{allowExpensive:()=>Date.now()-start<15*60*1000}));
  }
  return actionIds.get(a);
}
function profileFor(a,ws,graph){
  const aid=register(a),maxima=sortedUnique(ws),key=aid+':'+maxima.join(',');
  assert.equal(maxima.length,ws.length,'Duplicate maximal selection');
  if(profileMap.has(key))return profiles[profileMap.get(key)];
  const result=solver[aid].lookup(maxima,graph),statuses=result.map(x=>x.status),complete=statuses.every(s=>s==='yes')||result.every(x=>x.complete);
  const id=profiles.length,p={id,action:aid,maxima:maxima.map(S=>S.toString(16)),maximal_statuses:statuses,hosts:0,
    status:'coherence-only',obstaclesComplete:false,coherenceComplete:complete,allPositiveCoherent:statuses.every(s=>s==='yes')};
  const totals={yes:0,no:0,unknown:0};for(const s of statuses){assert(Object.hasOwn(totals,s));totals[s]++;}
  // Keep aggregate weights separate from the persisted record.
  profiles.push({p,totals,id});profileMap.set(key,id);
  if(a.all&&regression<128){
    const {A}=graph();
    for(const [i,S] of maxima.entries()){
      if(count(S)>6||regression>=128)continue;
      const r=coherent(A,fromMask(S,n),a.gs,true,budget(100,500000),1000,false);
      if(r.status!=='unknown'&&statuses[i]!=='unknown')assert.equal(r.status,statuses[i],'Independent coherence regression');
      regression++;
    }
  }
  return profiles[id];
}
function account(p,first,num){
  assert.equal(first,lo+records/weight);
  for(let i=first;i<first+num;i++)signatures.writeUInt32LE(p.id,4*(i-lo));
  const w=num*weight;p.p.hosts+=w;records+=w;
  if(p.p.coherenceComplete)completeHosts+=w;
  yes+=w*p.totals.yes;no+=w*p.totals.no;unknown+=w*p.totals.unknown;
}
function graphOnce(a,m){
  let g;return ()=>g??=(()=>{const code=graphFromMask(a,m);return {code,A:decode(code)};})();
}
if(semantic){
  // The ordinary archive already audits each recipe. A regular full
  // action has one universal marked list, independent of edge colours.
  for(const c of reader.manifest.chunks){
    const first=Math.max(lo,c.first),end=Math.min(hi,c.first+c.groups);if(first>=end)continue;
    const a=reader.actions[c.action];
    if(a.mode===0){
      // Obtain a real graph for the independent regression sample.
      const rows=decodeBlock(a,await readPacked(base,c,local)),m=rows[first-c.first].m;
      account(profileFor(a,witnesses(a,m,rows[first-c.first].wsId),graphOnce(a,m)),first,end-first);
    }else{
      const rows=decodeBlock(a,await readPacked(base,c,local));
      for(let i=first;i<end;i++){
        const row=rows[i-c.first],ws=witnesses(a,row.m,row.wsId);
        account(profileFor(a,ws,graphOnce(a,row.m)),i,1);
      }
    }
    if(records%131072===0||end===hi)console.log('COHERENCE_SHARD_PROGRESS',n,lo,hi,records,profiles.length,actions.length,Date.now()-start);
  }
}else{
  for(let first=lo;first<hi;first+=128){
    const size=Math.min(128,hi-first),rs=await Promise.all(Array.from({length:size},(_,i)=>reader.detail(first+i)));
    for(const [i,r] of rs.entries()){
      assert(r.status==='complete'&&r.minimum_vertices===1&&r.witnesses.length);
      const norm=normalizer.normalize(n,r.generators),a=norm.action;
      const ws=r.witnesses.map(w=>mask(w.selected_vertices.map(v=>norm.back[v])));
      const maxima=a.all?ws.map(S=>canonicalSelection(a,S)):ws;
      let graph;const getGraph=()=>graph??=graphOnce(a,graphMask(a,r.host_graph6,norm.order))();
      const p=profileFor(a,maxima,getGraph);
      transports.set(norm.order,n*(first+i-lo));
      account(p,first+i,1);
    }
    if((first-lo)%8192===0||first+size===hi)console.log('COHERENCE_SHARD_PROGRESS',n,lo,hi,records,profiles.length,actions.length,Date.now()-start);
  }
}
assert.equal(records,(hi-lo)*weight);
assert.equal(profiles.reduce((s,p)=>s+p.p.hosts,0),records);
assert(yes+no+unknown>0);
async function emit(file,value){
  const raw=Buffer.isBuffer(value)?value:Buffer.from(JSON.stringify(value)+'\n'),z=gzipSync(raw,{level:6});
  await writeFile(join(temp,file),z);
  return {file,bytes:raw.length,packedBytes:z.length,sha256:sha(raw)};
}
const payload=await emit('profiles.json.gz',{schema:'eppa-shared-obstacles-coherence-v1',order:n,source_sha256:spec.source_sha256,
  archive_manifest_sha256:spec.auxiliary.archive_manifest_sha256,semantic,types:[],coherenceOnly:true,
  actions:actions.map((a,i)=>({n:a.n,gs:a.gs,mode:a.mode,universal:solver[i].universal,marked_coherence:solver[i].marked()})),
  profiles:profiles.map(x=>x.p)});
const locators=await emit('profile-ids.bin.gz',signatures),transport=transports?await emit('transports.bin.gz',transports):null;
const entry={schema:'eppa-coherence-only-shard-v1',order:n,lo,hi,total,records,source_sha256:spec.source_sha256,
  archive_manifest_sha256:spec.auxiliary.archive_manifest_sha256,format:spec.format,profiles:profiles.length,actions:actions.length,
  coherenceHosts:completeHosts,coherenceComplete:completeHosts===records,maximalYes:yes,maximalNo:no,maximalUnknown:unknown,
  coherenceRegression:regression,payload,locators,...(transport?{transport}:{}),seconds:(Date.now()-start)/1000,
  solverStats:solver.map(x=>x.stats())};
// Rename only after all digests and counts exist. A timeout leaves at most
// an uncommitted .tmp directory, which is never consumed by the merger.
await writeFile(join(temp,'manifest.json'),JSON.stringify(entry,null,2)+'\n');
await rename(temp,dir);
console.log('COHERENCE_SHARD_COMPLETE',JSON.stringify({...entry,solverStats:undefined}));
