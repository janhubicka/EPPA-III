// Independent comparison of actual published pair payloads with decoded
// semantic blocks, using the source-ordinal permutation, not builder hashes.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import fs from 'node:fs/promises';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {decodeSelection,inducedCode} from '../webapp/compact-catalogue.mjs';
import {unpackGroup,relabel} from '../webapp/compact-pairs.mjs';
import {decodeActions,decodeBlock,Reader,graphFromMask,graphMask,witnesses,identity,inverse,lex} from '../webapp/orbital-recipes.mjs';
import {mask,imageMask,validGenerator,decode} from '../webapp/core.mjs';
import {makeNormalizer,locateMask} from './orbital-normalizer.mjs';
const [oldRoot,newRoot,binary,out,setIndex]=process.argv.slice(2);
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const local=async u=>new Response(await fs.readFile(u));
const base=p=>pathToFileURL(resolve(p)+'/');
const old=await read(resolve(oldRoot,'manifest.json')),m=await read(resolve(newRoot,'manifest.json'));
assert.equal(old.schema,'eppa-compact-pairs-v2');
const sample=old.scope==='ordinary-eppa-sample';
assert.equal(m.scope,sample?'sample-semantic':'complete-semantic');
for(const k of ['order','records','source_commit','source_sha256'])assert.equal(old[k],m[k]);
const n=m.order,G=m.groups;assert.equal(G*2,m.records);
const [oldIndex,newIndex,actionBytes,ordBytes]=await Promise.all([readPacked(base(oldRoot),old.index,local),readPacked(base(newRoot),m.browse,local),readPacked(base(newRoot),m.dictionary,local),readPacked(base(newRoot),m.sourceOrdinals,local)]);
assert.equal(oldIndex.length,5*m.records);assert.equal(newIndex.length,oldIndex.length);
const actions=decodeActions(actionBytes),loc=new Uint32Array(G),reverse=new Uint8Array(G),r=new Reader(ordBytes);
loc.fill(0xffffffff);for(let i=0;i<G;i++){const k=r.var(),ord=Math.floor(k/2);assert(ord<G&&loc[ord]===0xffffffff);loc[ord]=i;reverse[ord]=k%2;}r.end();
const am=new Uint32Array(G),ms=new BigUint64Array(G),wsIds=new Uint32Array(G);let cursor=0;
for(const c of m.chunks){assert.equal(c.first,cursor);const a=actions[c.action],ds=decodeBlock(a,await readPacked(base(newRoot),c,local));assert.equal(ds.length,c.groups);for(const x of ds){am[cursor]=c.action;ms[cursor]=x.m;wsIds[cursor]=x.wsId;cursor++;}}
assert.equal(cursor,G);
const normalizer=makeNormalizer(binary),seen=new Uint8Array(G),hist={},witnessCounts={sparse:0,other:0};let checked=0,orbits=0;
// A separate representative computation (no builder digest). Large groups
// use exact stored representatives when possible, otherwise checked orbit
// membership with an explicit finite bound, never guessed equality.
function repr(a,S){if(!a.all)return S;const cache=a.auditCache??=new Map();if(cache.has(S))return cache.get(S);const images=a.all.map(g=>imageMask(S,g));const v=images.reduce((x,y)=>x<y?x:y,S);if(cache.size>100000)cache.clear();for(const x of images)cache.set(x,v);return v;}
function compare(a,expected,actual,target){
  assert.equal(expected.length,actual.length,'Orbit count differs');
  const e=expected.map(S=>repr(a,S)).sort(lex),f=actual.map(S=>repr(a,S)).sort(lex);
  if(e.every((x,i)=>x===f[i]))return;
  assert(!a.all,'Closed action witness orbit differs');
  if(setIndex){
    const p=spawnSync(setIndex,[],{input:[...e,...f].map(S=>target+' '+S.toString(16)).join('\n')+'\n',encoding:'utf8',timeout:30000,maxBuffer:64*1024*1024});
    assert.equal(p.status,0,p.stderr);const keys=p.stdout.trim().split('\n'),k=e.length;
    assert.equal(keys.length,2*k);assert.equal(new Set(keys.slice(0,k)).size,k);
    assert.deepEqual(keys.slice(0,k).sort(),keys.slice(k).sort(),'Exact coloured orbit certificate differs');return;
  }

  const remaining=new Set(f);
  for(const S of e){let hit=null;const todo=[S],seen=new Set(todo);for(const x of todo){if(remaining.has(x)){hit=x;break;}for(const g of a.gs){const y=imageMask(x,g);if(!seen.has(y)){seen.add(y);todo.push(y);assert(todo.length<=1000000,'Large witness orbit audit exceeded bound');}}}assert(hit!==null,'Large action orbit differs');remaining.delete(hit);}
  assert.equal(remaining.size,0);
}
const readPerm=s=>s===null?identity(n):Array.from(s,c=>c.charCodeAt(0)-63);
function verifyOrientation(a,expected,oldHost,gs,oldWs,target,oldToNew){
  assert.equal(relabel(oldHost,inverse(oldToNew)),target,'Labelled adjacency differs');
  compare(a,expected,oldWs.map(S=>imageMask(S,oldToNew)),target);
}
function normalizeTo(a,oldHost,gs,targetMask){
  const q=normalizer.normalize(n,gs);assert.equal(q.action.key,a.key,'Full action differs');
  const sm=graphMask(a,oldHost,q.order);
  if(sm===targetMask)return q.back;
  const hit=locateMask(q.action,sm,x=>x===targetMask?true:undefined);assert(hit,'Source ordinal graph is not isomorphic');
  return q.back.map(v=>hit.vertexMap[v]);
}
for(const [ci,c] of old.chunks.entries()){
  const data=await readPacked(base(oldRoot),c,local),lines=new TextDecoder().decode(data).trimEnd().split('\n');assert.equal(lines.length*2,c.rows);
  for(const line of lines){const [ordinal,q]=JSON.parse(line);assert(ordinal>=0&&ordinal<G&&!seen[ordinal]);seen[ordinal]=1;
    const g=loc[ordinal],a=actions[am[g]],mm=ms[g],all=(1n<<BigInt(a.pairs.length))-1n,expected=witnesses(a,mm,wsIds[g]);
    const targets=[graphFromMask(a,mm),graphFromMask(a,mm,true)];
    if(q[0]===1){const p=q[2],gs=Array.from({length:p[5].length/n},(_,j)=>Array.from(p[5].slice(j*n,(j+1)*n),c=>c.charCodeAt(0)-63));
      const oldWs=p[13].map(w=>mask(decodeSelection(w,n))),back=normalizeTo(a,p[1],gs,mm);
      assert.equal(Number(q[1]),reverse[ordinal]);
      verifyOrientation(a,expected,p[1],gs,oldWs,targets[0],back);
      const P=readPerm(q[4]),inv=inverse(P),dense=relabel(p[1],inv,true);const denseBack=inv.map(v=>back[v]);
      verifyOrientation(a,expected,dense,null,oldWs.map(S=>imageMask(S,P)),targets[1],denseBack);
      witnessCounts.sparse++;
    }else{
      const rows=unpackGroup(q);assert.equal(rows.length,2);
      for(let j=0;j<2;j++){const oldR=rows[j],orientation=j^reverse[ordinal],targetMask=orientation?all^mm:mm;const back=normalizeTo(a,oldR.host_graph6,oldR.generators,targetMask);
        for(const w of oldR.witnesses)assert.equal(inducedCode(oldR.host_graph6,w.selected_vertices),w.subgraph_graph6);
        verifyOrientation(a,expected,oldR.host_graph6,oldR.generators,oldR.witnesses.map(w=>mask(w.selected_vertices)),targets[orientation],back);
      }witnessCounts.other++;
    }
    for(let j=0;j<2;j++){const k=2*g+(j^reverse[ordinal]);for(let i=0;i<5;i++)assert.equal(oldIndex[5*(2*checked+j)+i],newIndex[5*k+i],'Published search facts differ');const v=newIndex[5*k];hist[v]=(hist[v]||0)+1;}
    checked++;orbits+=expected.length*2;
  }
  if(ci%200===0)console.log('MIGRATION_AUDIT_PROGRESS',n,ci,checked);
}
assert.equal(checked,G);assert(seen.every(x=>x===1));
const report={order:n,graphs:2*checked,witnessOrbits:orbits,source:old.source_sha256,actions:actions.length,allFiveIndexBytesEqual:true,allSourceOrdinalsUnique:true,verifiedBothOrientations:true,maximumHistogram:hist,witnessCounts};
await fs.writeFile(out,JSON.stringify(report,null,2)+'\n');console.log('MIGRATION_AUDIT_VERIFIED',JSON.stringify(report));
