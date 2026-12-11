// Source-bound, resumable action-level retries. Output only changes to
// unknown entries; no alteration of old profiles or ordinary census data.
import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir,rename} from 'node:fs/promises';
import {join} from 'node:path';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {gapDecide} from './residual-coherence-gap.mjs';
import {count} from '../webapp/core.mjs';
const [site,merged,out,n0,lane0,lanes0,timeout0='90000']=process.argv.slice(2),n=Number(n0),lane=Number(lane0),lanes=Number(lanes0),timeout=Number(timeout0);
assert(site&&merged&&out&&Number.isInteger(n)&&Number.isInteger(lane)&&lane>=0&&lane<lanes&&timeout>0);
const sha=b=>createHash('sha256').update(b).digest('hex'),json=async p=>JSON.parse(await readFile(p));
const aux=(await json(join(site,'auxiliary/index.json'))).orders.find(o=>o.order===n);
const dir=join(aux.shared_profiles?join(site,'auxiliary'):merged,'order'+String(n).padStart(2,'0'));
const m=aux.shared_profiles??await json(join(dir,'manifest.json'));
assert(m.records===aux.records&&m.source_sha256===aux.source_sha256&&m.archive_manifest_sha256===aux.archive_manifest_sha256);
const raw=gunzipSync(await readFile(join(dir,m.payload.file)));assert.equal(sha(raw),m.payload.sha256);
const data=JSON.parse(raw);assert.equal(data.order,n);assert.equal(data.profiles.length,m.profiles);
const groups=new Map(),actions=data.actions.map((a,i)=>{
 const key=JSON.stringify(a.gs);let g=groups.get(key);
 if(!g){g={gs:a.gs,ids:[],unknown:new Set(),known:new Map(),weights:new Map()};groups.set(key,g);}
 g.ids.push(i);return g;
});
function add(g,S,s,w){
 S=BigInt('0x'+S);assert(['yes','no','unknown'].includes(s));
 if(s==='unknown'){g.unknown.add(S);g.weights.set(S,(g.weights.get(S)??0)+w);}
 else{
  const old=g.known.get(S);assert(!old||old===s,'Conflicting existing hereditary statuses');
  g.known.set(S,s);
 }
}
for(const p of data.profiles){
 const g=actions[p.action];
 for(let i=0;i<p.maxima.length;i++)add(g,p.maxima[i],p.maximal_statuses[i],p.hosts);
 for(let i=0;i<(p.coherence??[]).length;i++)add(g,p.positive[i].mask,p.coherence[i],p.hosts);
}
for(const [i,a] of data.actions.entries())for(const [S,s] of a.marked_coherence??[])if(s!=='unknown')add(actions[i],S,s,0);
const candidates=[...groups.values()].filter(g=>g.unknown.size).map(g=>({...g,weight:[...g.weights.values()].reduce((a,b)=>a+b,0)})).sort((a,b)=>b.weight-a.weight||b.unknown.size-a.unknown.size||a.ids[0]-b.ids[0]);
const selected=candidates.filter((g,i)=>i%lanes===lane);
await mkdir(out,{recursive:true});const resultFile=join(out,'order'+n+'-lane'+lane+'.json');
const summary={schema:'eppa-residual-coherence-results-v1',order:n,lane,lanes,source_sha256:m.source_sha256,archive_manifest_sha256:m.archive_manifest_sha256,base_payload_sha256:m.payload.sha256,actions:[],totalActions:selected.length};
let resolved=0,weighted=0;
async function save(){await writeFile(resultFile+'.tmp',JSON.stringify(summary)+'\n');await rename(resultFile+'.tmp',resultFile);}
await save();
const started=Date.now();
for(const g of selected){
 if(Date.now()-started>65*60*1000){console.log('RESIDUAL_LANE_TIME_CAP',n,lane);break;}
 const marks=[...g.unknown],results=new Map();
 const remaining=[];
 for(const S of marks){if(g.known.has(S))results.set(S,g.known.get(S));else remaining.push(S);}
 const maxSize=remaining.reduce((k,S)=>Math.max(k,count(S)),0);
 const seeds=new Map([...g.known].filter(([S])=>count(S)<=maxSize));
 let diag='',timedOut=false;
 if(remaining.length){
  const r=gapDecide(n,g.gs,remaining,seeds,timeout);
  for(const [S,s] of r.results)if(s!=='unknown')results.set(S,s);
  diag=r.diagnostic;timedOut=r.timeout;
 }
 let w=0;for(const S of results.keys())w+=g.weights.get(S)??0;
 resolved+=results.size;weighted+=w;
 summary.actions.push({ids:g.ids,tests:marks.length,resolved:results.size,weighted:w,timeout:timedOut,diagnostic:diag,results:[...results].map(([S,s])=>[S.toString(16),s])});
 await save();
 console.log('RESIDUAL_ACTION',n,lane,g.ids[0],marks.length,results.size,w,timedOut,`progress ${summary.actions.length}/${selected.length}`,diag.slice(-300));
}
console.log('RESIDUAL_LANE',n,lane,selected.length,resolved,weighted);
