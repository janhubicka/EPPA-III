#!/usr/bin/env node
// Pilot shared dual/coherence profiles in a fixed published semantic archive.
// No claim of complete auxiliary analysis is made by a sampled run.
import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir} from 'node:fs/promises';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {spawnSync} from 'node:child_process';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeBlock,graphFromMask,witnesses,canonicalSelection,lex} from '../webapp/orbital-recipes.mjs';
import {decode,encode,induced,fromMask,mask,count,coherent,budget} from '../webapp/core.mjs';
import {downwardProfile,AuxiliaryBudget} from '../webapp/orbital-auxiliary.mjs';
const [site,out,native,setIndex,obstacle,...orders]=process.argv.slice(2);
assert(site&&out&&native&&setIndex&&obstacle);
const local=async u=>new Response(await readFile(u));
const reg=JSON.parse(await readFile(join(site,'compact-catalogue/index.json'),'utf8')).orders;
const report=[];
await mkdir(out,{recursive:true});
function run(binary,input,timeout=20000){
  const p=spawnSync(binary,[],{input,encoding:'utf8',timeout,maxBuffer:32*1024*1024});
  if(p.error?.code==='ETIMEDOUT')throw new AuxiliaryBudget('Native verification time limit');
  assert.equal(p.status,0,p.error?.message||p.stderr);return p.stdout.trimEnd().split('\n');
}
function orbitKeys(code,ss){
  const keys=[];
  for(let i=0;i<ss.length;i+=512){
    const batch=ss.slice(i,i+512);
    keys.push(...run(setIndex,batch.map(S=>code+' '+S.toString(16)).join('\n')+'\n'));
  }
  assert.equal(keys.length,ss.length);return keys;
}
function canonCodes(codes){
  const cache=new Map(),unique=[...new Set(codes)];
  for(let i=0;i<unique.length;i+=128){
    const batch=unique.slice(i,i+128),rows=run(native,batch.join('\n')+'\n').map(JSON.parse);
    assert.equal(rows.length,batch.length);
    rows.forEach((r,j)=>{assert.equal(r.graph6,batch[j]);cache.set(r.graph6,r.canonical);});
  }
  return codes.map(c=>cache.get(c));
}
function strictness(A,p){
  const n=A.length,good=p.positive.filter(S=>S>0n),bad=p.obstacles;
  const code=S=>encode(induced(A,fromMask(S,n)));
  const all=canonCodes([...good,...bad].map(code)),positive=new Set(all.slice(0,good.length));
  return all.slice(good.length).map(c=>!positive.has(c));
}
function independentDual(code,a,ws,p,strict){
  const q=[code,a.gs.length,...a.gs.flat(),ws.length,...ws.map(String)].join(' ')+'\n';
  const result=run(obstacle,q,10000).map(JSON.parse);assert.equal(result.length,1);
  const r=result[0];assert.equal(r.host_graph6,code);
  const got=r.obstacles.map(o=>mask(o.selected_vertices)),expected=p.obstacles;
  const keys=orbitKeys(code,[...got,...expected]);
  const left=new Map(keys.slice(0,got.length).map((k,i)=>[k,r.obstacles[i].strict]));
  const right=new Map(keys.slice(got.length).map((k,i)=>[k,strict[i]]));
  assert.equal(left.size,got.length);assert.equal(right.size,expected.length);
  assert.deepEqual([...left].sort(),[...right].sort(),'Independent native dual disagrees');
  const A=decode(code);
  for(const o of r.obstacles){
    assert.equal(o.subgraph_graph6,encode(induced(A,o.selected_vertices)));
    if(!o.strict){assert(o.positive_vertices?.length===o.selected_vertices.length);
      const [x,y]=canonCodes([o.subgraph_graph6,encode(induced(A,o.positive_vertices))]);assert.equal(x,y);}
  }
}
for(const n of orders.map(Number)){
  const spec=reg[n];assert.equal(spec.format,'orbital-v1');
  const url=pathToFileURL(resolve(site,'compact-catalogue',spec.file)),base=new URL('.',url);
  const reader=await openOrbital(url,local),profiles=[],seen=new Set(),actionGroups=new Map();
  let verified=0,limited=0,coherenceChecks=0,coherenceUnknown=0,coherenceYes=0,coherenceNo=0,oracleLimited=0;
  for(const c of reader.manifest.chunks)actionGroups.set(c.action,(actionGroups.get(c.action)||0)+c.groups);
  // Every regular action, then a bounded spread of closed and larger actions.
  const byMode=[0,1,2].map(mode=>reader.actions.flatMap((a,i)=>a.mode===mode?[i]:[]));
  const chosen=new Set([...byMode[0],...byMode[1].slice(0,24),...byMode[2].slice(0,12)]);
  for(const c of reader.manifest.chunks){
    if(!chosen.has(c.action)||seen.has(c.action))continue;
    seen.add(c.action);
    const a=reader.actions[c.action],rows=decodeBlock(a,await readPacked(base,c,local));
    const row=rows[0],ws=witnesses(a,row.m,row.wsId),code=graphFromMask(a,row.m),A=decode(code);
    const entry={action:c.action,mode:a.mode,sourceGroup:c.first,groupsForAction:actionGroups.get(c.action),
      graphMask:row.m.toString(16),maxima:ws.map(S=>S.toString(16))};
    try{
      const p=downwardProfile(n,ws,ss=>a.all?ss.map(S=>canonicalSelection(a,S).toString(16)):orbitKeys(code,ss),
          {maxOrbits:4000,maxQueries:120000,deadlineMs:15000});
      const strict=strictness(A,p);
      // Native oracle expands labelled sets, so it has a hard timeout.
      // A skipped or timed-out comparison is not labelled independently verified.
      // A large-group labelled oracle can exhaust RAM before its timeout.
      // Bound its possible orbit expansion using the sum of binomial sizes.
      const maxSize=Math.max(...ws.map(count));
      let combinations=1,upper=1;
      for(let k=1;k<=Math.min(n,maxSize+1)&&upper<=300000;k++){
        combinations=combinations*(n-k+1)/k;upper+=combinations;
      }
      if(!a.all&&maxSize!==n&&upper>300000){entry.nativeDual='not-attempted-large-labelled-expansion';oracleLimited++;}
      else try{independentDual(code,a,ws,p,strict);entry.nativeDual='verified';verified++;}
      catch(e){if(!(e instanceof AuxiliaryBudget))throw e;entry.nativeDual='unknown';oracleLimited++;}
      entry.positive=p.positive.map(S=>S.toString(16));entry.obstacles=p.obstacles.map(S=>S.toString(16));
      entry.strictAtRepresentative=strict;
      entry.queried=p.queried;entry.uniqueQueries=p.uniqueQueries;
      entry.status='complete-profile';
      entry.coherence=[];
      for(const S of p.positive){
        if(!S)continue;
        let r;
        if(a.mode===0){
          // In a regular action an EPPA pair has an involution swapping
          // its two points; no positive set has more than two vertices.
          assert(count(S)<=2);
          r={status:'yes',reason:'Regular-action involution certificate'};
          if(coherenceChecks<4000){
            const q=coherent(A,fromMask(S,n),a.gs,true,budget(1000,1e6),1000,false);
            assert.equal(q.status,'yes');coherenceChecks++;
          }
        }else if(coherenceChecks<4000){
          r=coherent(A,fromMask(S,n),a.gs,true,budget(50,200000),4000,true);
          coherenceChecks++;
        }else r={status:'unknown',reason:'Global pilot budget exhausted'};
        if(r.status==='yes')coherenceYes++;
        else if(r.status==='no')coherenceNo++;
        else {assert.equal(r.status,'unknown');coherenceUnknown++;}
        entry.coherence.push({mask:S.toString(16),...r});
      }
    }catch(e){
      if(!(e instanceof AuxiliaryBudget))throw e;
      entry.status='unknown';entry.reason=e.message;limited++;
    }
    profiles.push(entry);
    if(profiles.length%10===0)console.log('AUXILIARY_PROFILE_PROGRESS',n,profiles.length,chosen.size,verified,limited);
  }
  const raw=Buffer.from(JSON.stringify({schema:'eppa-shared-auxiliary-pilot-v1',order:n,source_sha256:spec.source_sha256,profiles})+'\n');
  const packed=gzipSync(raw,{level:9}),file='order'+n+'-profiles.json.gz';await writeFile(join(out,file),packed);
  const entry={order:n,records:spec.records,actions:reader.actions.length,sampledActions:profiles.length,
    fullProfiles:profiles.length-limited,limited,nativeDualVerified:verified,nativeDualUnknown:oracleLimited,
    coherenceChecks,coherenceYes,coherenceNo,coherenceUnknown,bytes:raw.length,packedBytes:packed.length,
    file,sha256:createHash('sha256').update(raw).digest('hex'),complete:false};
  report.push(entry);console.log('AUXILIARY_PROFILE_PILOT',JSON.stringify(entry));
}
await writeFile(join(out,'index.json'),JSON.stringify({schema:'eppa-auxiliary-profile-pilot-index-v1',complete:false,orders:report},null,2)+'\n');
