#!/usr/bin/env node
// Bounded, read-only prototype benchmark on pinned, verified public catalogue.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gzipSync,gunzipSync} from 'node:zlib';
import {performance} from 'node:perf_hooks';
import {packRecord,unpackRecord,filterEntry,screen,scanIndex} from '../webapp/compact-catalogue.mjs';
import {hash32,lookupIds,openCompact} from '../webapp/compact-catalogue-reader.mjs';
import {classificationGroups,CLASSIFICATION_GROUPS} from '../webapp/core.mjs';
const repo='janhubicka/EPPA-III';
const data=process.env.EPPA_ARCHIVE_SHA||'3181a416687e90103948fa54ec81a7ecf2329ef3',pages=process.env.EPPA_PAGES_SHA||'a05331586b367deb4d5c612fcf4142be3ccba302';
assert(/^[0-9a-f]{40}$/.test(data)&&/^[0-9a-f]{40}$/.test(pages));
const raw='https://raw.githubusercontent.com/'+repo+'/';
const dest=path.resolve(process.argv[2]??'compact-pilot');
const requested=process.argv.slice(3).length?process.argv.slice(3):['18','22','30','37'];
const sha=b=>createHash('sha256').update(b).digest('hex'),gz=b=>gzipSync(b,{level:6});
const pad=n=>String(n).padStart(2,'0');
const CHUNK=512;
const json=b=>JSON.parse(b.toString('utf8'));
async function get(commit,file){
  const local=commit===data?process.env.EPPA_PILOT_ARCHIVE:commit===pages?process.env.EPPA_PILOT_SITE:null;
  if(local)return fs.readFile(path.join(local,file));
  const r=await fetch(raw+commit+'/'+file,{signal:AbortSignal.timeout(120000)});
  assert(r.ok,'Fetch failed '+file+' '+r.status);
  return Buffer.from(await r.arrayBuffer());
}
const manifest=json(await get(pages,'catalogue/index.json'));
const archive=json(await get(data,'catalogue/index.json'));
const orders=requested[0]==='all'?manifest.orders.map(o=>o.order):requested.map(Number);
const storage=json(await get(pages,'site-storage.json'));
const checkBytes=gunzipSync(await get(pages,'storage-checksums.json.gz'));
assert.equal(sha(checkBytes),storage.checksums_sha256);
const checks=json(checkBytes);
async function side(file){
  const b=await get(pages,file+'.gz'),a=b[0]===31&&b[1]===139?gunzipSync(b):b;
  assert.equal(sha(a),checks[file][0]);assert.equal(a.length,checks[file][1]);
  return a;
}
async function emit(root,file,bytes,extra={}){
  const b=Buffer.from(bytes),z=gz(b);
  const p=path.join(root,file);await fs.mkdir(path.dirname(p),{recursive:true});await fs.writeFile(p,z);
  assert.deepEqual(gunzipSync(z),b);
  return {file,sha256:sha(b),bytes:b.length,packedBytes:z.length,...extra};
}
function legacy(r,f,groups,q){
  if((q.connected&&!f.connected)||(q.coconnected&&!f.coconnected)||(f.primitive&&!q.primitive)||(!f.primitive&&!q.imprimitive)||(q.nonhomogeneous&&f.homogeneous))return 'excluded';
  const chosen=CLASSIFICATION_GROUPS.filter((k,i)=>q.classMask&(1<<i));
  if(!groups.some(k=>chosen.includes(k)))return groups.includes('unknown')?'unknown':'excluded';
  if(q.mode==='host')return 'candidate';
  if(q.querySize!==null&&q.querySize<q.required)return 'excluded';
  if(r.status!=='complete')return 'unknown';
  const required=q.querySize??q.required;
  const eligible=r.witnesses.some(w=>w.selected_vertices.length>=required);
  if(!eligible)return r.minimum_vertices>required?'unknown':'negative';
  return q.querySize===null&&q.coherence==='all'?'match':'candidate';
}
const baseQuery={mode:'occupancy',querySize:null,required:1,connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
const variants=[{}, {connected:true,coconnected:true},{primitive:false},{imprimitive:false},{nonhomogeneous:true},{classMask:32},{classMask:64},{classMask:128},{classMask:63},{coherence:'yes'},{mode:'extension',querySize:3},{mode:'extension',querySize:8},{mode:'host'}];
function testScreenFixtures(){
  const f={connected:true,coconnected:true,primitive:false,homogeneous:false};
  for(const status of ['complete','timeout'])for(const minimum_vertices of [1,3])for(const groups of [['unknown'],['other'],['4','unknown']]){
    const r={order:4,edges:4,status,minimum_vertices,witnesses:[{selected_vertices:[0,1]}]};
    const i=filterEntry(r,f,groups);
    for(let required=1;required<=4;required++)for(const v of variants){
      const q={...baseQuery,...v,required};assert.equal(screen(i,0,q),legacy(r,f,groups,q));
    }
  }
  // Collision safety: a hash range contains all candidate IDs.
  const b=Buffer.alloc(24);for(const [i,h,id] of [[0,5,1],[1,5,2],[2,9,7]]){b.writeUInt32LE(h,i*8);b.writeUInt32LE(id,i*8+4);}
  assert.deepEqual(lookupIds(b,5),[1,2]);assert.deepEqual(lookupIds(b,6),[]);
}
testScreenFixtures();
const reports=[],registry={schema:'eppa-compact-registry-v1',orders:{}};
await fs.mkdir(dest,{recursive:true});
for(const n of orders){
  const root=path.join(dest,'order'+pad(n));await fs.mkdir(root,{recursive:true});
  const o=manifest.orders.find(x=>x.order===n),a=archive.orders.find(x=>x.order===n);
  assert(o&&a&&o.sha256===a.sha256&&o.hosts===a.hosts&&o.statuses.complete===o.hosts);
  const source=await get(data,'catalogue/'+o.file);assert.equal(sha(source),o.sha256);
  const fbytes=await side('analysis/filters'+pad(n)+'.json'),cbytes=await side('cases/cases'+pad(n)+'.json');
  const meta=json(fbytes),cases=json(cbytes);
  const rows=source.toString('utf8').trimEnd().split('\n').map(JSON.parse);
  assert.equal(rows.length,o.hosts);assert.equal(Object.keys(meta).length,o.hosts);
  const seen=new Set();
  const prep=rows.map((r,i)=>{
    assert.equal(r.order,n);assert(!seen.has(r.host_graph6));seen.add(r.host_graph6);
    const f=meta[r.host_graph6],groups=classificationGroups(cases[r.host_graph6]);
    return {r,f,groups,entry:filterEntry(r,f,groups),i};
  });
  assert(Object.keys(meta).every(k=>seen.has(k)));
  prep.sort((a,b)=>b.entry[0]-a.entry[0]||a.entry[2]-b.entry[2]||a.entry[3]-b.entry[3]||a.entry[4]-b.entry[4]||a.i-b.i);
  const index=Buffer.alloc(5*prep.length);prep.forEach((p,i)=>index.set(p.entry,i*5));
  const indexSpec=await emit(root,'search.bin.gz',index);
  const chunks=[];let compactRaw=0,legacySameShards=0,packedRecords=0,witnessMasks=0,witnesses=0;
  for(let i=0;i<prep.length;i+=CHUNK){
    const batch=prep.slice(i,i+CHUNK);
    const strings=batch.map(({r})=>{
      const p=packRecord(r),s=JSON.stringify(p);
      assert.deepEqual(unpackRecord(JSON.parse(s)),r);
      packedRecords+=p[0]===1;witnesses+=r.witnesses.length;
      if(p[0]===1)witnessMasks+=p[13].filter(w=>typeof w==='string').length;
      return s;
    });
    const compact=Buffer.from(strings.join('\n')+'\n');
    compactRaw+=compact.length;
    legacySameShards+=gz(Buffer.from(batch.map(p=>JSON.stringify(p.r)).join('\n')+'\n')).length;
    const j=String(chunks.length).padStart(6,'0');
    const chunk=await emit(root,'details/'+j+'.jsonl.gz',compact,{rows:batch.length});
    chunk.facts=await emit(root,'facts/'+j+'.json.gz',Buffer.from(JSON.stringify(batch.map(({r,f})=>[f,cases[r.host_graph6]??null]))));
    chunks.push(chunk);
  }
  const buckets=Math.max(1,Math.min(256,Math.ceil(prep.length/4096))),groups=Array.from({length:buckets},()=>[]);
  prep.forEach(({r},id)=>{const h=hash32(r.host_graph6);groups[h%buckets].push([h,id]);});
  const lookupFiles=[];
  for(let j=0;j<buckets;j++){
    const g=groups[j].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),b=Buffer.alloc(8*g.length);
    g.forEach(([h,id],k)=>{b.writeUInt32LE(h,k*8);b.writeUInt32LE(id,k*8+4);});
    lookupFiles.push(await emit(root,'lookup/'+String(j).padStart(3,'0')+'.bin.gz',b,{rows:g.length}));
    for(const [h,id] of g)assert(lookupIds(b,h).includes(id));
  }
  const spec={schema:'eppa-compact-pilot-v1',order:n,records:prep.length,chunkSize:CHUNK,source_sha256:o.sha256,filters_sha256:sha(fbytes),cases_sha256:sha(cbytes),index:indexSpec,chunks,lookup:{buckets,files:lookupFiles}};
  await fs.writeFile(path.join(root,'manifest.json'),JSON.stringify(spec)+'\n');
  registry.orders[n]={order:n,source_sha256:o.sha256,records:o.hosts,file:'order'+pad(n)+'/manifest.json'};
  let regressions=0;
  // Independently compare exact metadata-based decisions for every threshold.
  for(let required=1;required<=n;required++)for(const v of variants){
    const q={...baseQuery,...v,required};const got=scanIndex(index,q);
    const expected={match:0,candidate:0,negative:0,excluded:0,unknown:0},ids=[];
    prep.forEach((p,i)=>{const s=legacy(p.r,p.f,p.groups,q);expected[s]++;if(s==='match'||s==='candidate')ids.push(i);});
    assert.deepEqual(got.counts,expected);assert.deepEqual(got.ids,ids);regressions++;
  }
  // Exercise the actual browser-compatible reader in Node against generated files,
  // including digest checking, page loading and exact lookup of sampled labellings.
  const loaded=await openCompact(new URL('file://'+path.join(root,'manifest.json')),async u=>new Response(await fs.readFile(u)));
  const example={...baseQuery,required:Math.ceil(n/2),connected:true,coconnected:true};
  const result=loaded.search(example);
  const ids=result.ids.slice(0,25);
  assert.deepEqual(await loaded.page(result.ids,0,25),ids.map(i=>prep[i].r));
  for(const i of ids)assert.deepEqual(await loaded.detailWithFacts(i),{record:prep[i].r,facts:prep[i].f,annotation:cases[prep[i].r.host_graph6]??null});
  for(let i=0;i<prep.length;i+=Math.max(1,Math.floor(prep.length/100)))assert.deepEqual(await loaded.exact(prep[i].r.host_graph6),prep[i].r);
  const relevant=Object.entries(checks).filter(([k])=>k==='catalogue/'+o.file||k.startsWith('browser-catalogue/'+pad(n)+'/')&&k.endsWith('.jsonl'));
  const legacyDownload=relevant.reduce((s,[,x])=>s+x[2],0)+checks['analysis/filters'+pad(n)+'.json'][2]+checks['cases/cases'+pad(n)+'.json'][2];
  const firstChunks=new Set(ids.map(i=>Math.floor(i/CHUNK)));
  const firstPageBytes=indexSpec.packedBytes+[...firstChunks].reduce((s,i)=>s+chunks[i].packedBytes+chunks[i].facts.packedBytes,0);
  const sumPacked=xs=>xs.reduce((s,x)=>s+x.packedBytes,0);
  function median(values){return values.sort((a,b)=>a-b)[Math.floor(values.length/2)];}
  const oldTimes=[],newTimes=[];
  for(let repeat=0;repeat<3;repeat++){
    let t=performance.now();
    const rr=source.toString('utf8').trimEnd().split('\n').map(JSON.parse),ff=json(fbytes),cc=json(cbytes);
    const matches=rr.filter(r=>legacy(r,ff[r.host_graph6],classificationGroups(cc[r.host_graph6]),example)==='match').length;
    oldTimes.push(performance.now()-t);assert.equal(matches,result.counts.match);
    t=performance.now();const parsed=gunzipSync(gz(index));const got=scanIndex(parsed,example);newTimes.push(performance.now()-t);
    assert.deepEqual(got.counts,result.counts);
  }
  const report={order:n,graphs:prep.length,regressions,packedRecords,witnesses,witnessMasks,legacyRaw:source.length,compactRaw,legacySameShardsGzip:legacySameShards,compactDetailGzip:sumPacked(chunks),compactFactsGzip:sumPacked(chunks.map(c=>c.facts)),indexRaw:index.length,indexGzip:indexSpec.packedBytes,lookupGzip:sumPacked(lookupFiles),legacySearchDownload:legacyDownload,firstPageBytes,halfConnectedMatches:result.counts.match,legacyParseAndFilterMs:median(oldTimes),indexGzipRoundtripAndScanMs:median(newTimes)};
  reports.push(report);console.log(JSON.stringify(report));
}
await fs.writeFile(path.join(dest,'report.json'),JSON.stringify({schema:'eppa-compact-pilot-report-v1',source:data,site:pages,orders:reports},null,2)+'\n');

await fs.writeFile(path.join(dest,'index.json'),JSON.stringify(registry)+'\n');
