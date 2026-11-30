#!/usr/bin/env node
// Full index scan of every published order, using exact integer inequalities.
// Decode only the selected chunks and the small orders used for exact reductions.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {unpackRecord} from '../webapp/compact-catalogue.mjs';
import {unpackPair} from '../webapp/compact-pairs.mjs';
import {primitiveAction} from '../webapp/compact-primitive.mjs';
import {fileURLToPath} from 'node:url';
const [site,partial,out,mode='strict']=process.argv.slice(2);
assert(['strict','boundary'].includes(mode));
const wantedRatio=(k,n)=>mode==='strict'?3*k>n&&2*k<n:3*k===n;
const sha=b=>createHash('sha256').update(b).digest('hex');
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const legacy=await read(path.join(site,'catalogue/index.json'));
const extra=await read(path.join(site,'large-ordinary.json'));
const reg=await read(path.join(site,'compact-catalogue/index.json'));
const orders=[...legacy.orders,...extra.orders].sort((a,b)=>a.order-b.order);
assert.deepEqual(orders.map(x=>x.order),Array.from({length:37},(_,i)=>i+1));
assert.equal(orders.reduce((s,x)=>s+x.hosts,0),2906365);
assert.equal(Object.keys(reg.orders).length,37);
await fs.mkdir(out,{recursive:true});
const counts=[],candidates=[],small=[],partialCandidates=[];
const max=r=>Math.max(0,...r.witnesses.map(w=>w.selected_vertices.length));
async function payload(root,spec){
  const packed=await fs.readFile(path.join(root,spec.file));
  assert.equal(packed.length,spec.packedBytes);
  const bytes=gunzipSync(packed);assert.equal(bytes.length,spec.bytes);assert.equal(sha(bytes),spec.sha256);
  return bytes;
}
function state(r){
  assert.equal(r.status,'complete');assert.equal(r.minimum_vertices,1);assert(r.witnesses.length);
  return max(r);
}
function fact(r,flags,degree,k){
  assert.equal(r.order,Number(r.host_graph6.charCodeAt(0)-63));
  assert.equal(state(r),k);assert.equal(r.edges*2,r.order*degree);
  assert.equal(r.connected,!!(flags&2));
  assert.equal(primitiveAction(r.order,r.generators),!!(flags&8));
  return {record:r,primitive:!!(flags&8),both:!!(flags&2)&&!!(flags&4),maximum:k};
}
for(const o of orders){
  const n=o.order,s=reg.orders[n],folder=path.join(site,'compact-catalogue','order'+String(n).padStart(2,'0')),m=await read(path.join(folder,'manifest.json'));
  assert.equal(m.records,o.hosts);assert.equal(m.order,n);assert.equal(s.records,o.hosts);assert.equal(m.source_sha256,o.sha256);assert.equal(s.source_sha256,o.sha256);
  const index=await payload(folder,m.index);assert.equal(index.length,5*o.hosts);
  const bins={},ids=[],want=new Set();
  let band=0,both=0,prim=0,boundary=0,half=0,below=0,boundaryBoth=0,boundaryPrim=0;
  for(let i=0;i<o.hosts;i++){
    const [k,minimum,flags,cm,d]=index.subarray(5*i,5*i+5);
    assert(minimum===1&&(flags&1)&&k>0&&k<=n&&d<n);
    bins[k]=(bins[k]||0)+1;
    if(3*k===n){boundary++;if((flags&6)===6){boundaryBoth++;if(flags&8)boundaryPrim++;}}
    if(2*k>=n)half++;
    if(3*k<n)below++;
    if(3*k>n&&2*k<n){
      band++;if((flags&6)===6){both++;if(flags&8)prim++;}
    }
    if(wantedRatio(k,n)){ids.push(i);want.add(Math.floor(i/m.chunkSize));}
    if(n<=19)want.add(Math.floor(i/m.chunkSize));
  }
  assert.equal(band+boundary+half+below,o.hosts);
  const wanted=new Set(ids);
  let emitted=0,smallEmitted=0;
  for(const j of [...want].sort((a,b)=>a-b)){
    const c=m.chunks[j],rows=(await payload(folder,c)).toString('utf8').trimEnd().split('\n').map(JSON.parse);
    const paired=m.schema==='eppa-compact-pairs-v2';
    assert.equal(rows.length*(paired?2:1),c.rows);
    for(let i=0;i<rows.length;i++){
      const decoded=paired?unpackPair(rows[i][1]):[unpackRecord(rows[i])];
      for(const [z,r] of decoded.entries()){
        const id=j*m.chunkSize+i*(paired?2:1)+z,[k,,flags,,d]=index.subarray(id*5,id*5+5);
        if(n<=19||wanted.has(id)){
          const item=fact(r,flags,d,k);
          if(n<=19){small.push(item);smallEmitted++;}
          if(wanted.has(id)){candidates.push(item);emitted++;}
        }
      }
    }
  }
  assert.equal(emitted,mode==='strict'?band:boundary);if(n<=19)assert.equal(smallEmitted,o.hosts);
  counts.push({order:n,records:o.hosts,complete:true,strict:band,strict_both:both,strict_primitive_both:prim,boundary,boundary_both:boundaryBoth,boundary_primitive_both:boundaryPrim,at_least_half:half,below_third:below,maximum_histogram:bins,source_sha256:o.sha256,decoded_chunks:want.size});
  console.log('THIRD_SCAN_ORDER',JSON.stringify(counts.at(-1)));
}
// A pinned partial order is not promoted to full coverage. Read every stored
// record and retain exactly the same strict positive filter, no extrapolation.
if(partial!=='-'){
  assert.equal(mode,'strict','partial scan implemented only for strict ratios');
  const s=await read(path.join(partial,'summary.json')),n=s.order;
  assert.equal(n,38);assert.equal(s.complete,false);
  const seen=new Set(),degreeCounts={},bins={};let records=0,completed=0,strict=0,both=0,prim=0,boundary=0,half=0,below=0;
  for(const d of (await fs.readdir(partial)).filter(x=>/^degree\d\d$/.test(x)).sort()){
    let degreeComplete=0;
    for(const name of (await fs.readdir(path.join(partial,d))).filter(x=>/^shard\d{4}\.jsonl\.gz$/.test(x)).sort()){
      const rows=gunzipSync(await fs.readFile(path.join(partial,d,name))).toString('utf8').trimEnd().split('\n').map(JSON.parse);
      assert.equal(rows.length%2,0);
      for(let i=0;i<rows.length;i+=2){
        const a=rows[i],b=rows[i+1];assert.equal(a.complement_graph6,b.host_graph6);assert.equal(b.complement_graph6,a.host_graph6);
        for(const [r,other] of [[a,b],[b,a]]){
          assert(!seen.has(r.host_graph6));seen.add(r.host_graph6);records++;
          if(r.status!=='complete')continue;
          completed++;degreeComplete++;
          const k=state(r);bins[k]=(bins[k]||0)+1;
          if(3*k===n)boundary++;if(2*k>=n)half++;if(3*k<n)below++;
          if(3*k>n&&2*k<n){
            strict++;const primitive=primitiveAction(n,r.generators),c=r.connected&&other.connected;
            if(c){both++;if(primitive)prim++;}
            partialCandidates.push({record:r,primitive,both:c,maximum:k});
          }
        }
      }
    }
    degreeCounts[Number(d.slice(6))]=degreeComplete;
  }
  assert.equal(completed,s.complete_graphs);assert.equal(strict+boundary+half+below,completed);
  for(const x of s.strata)assert.equal(degreeCounts[x.degree]??0,x.complete_pairs*2);
  counts.push({order:n,records:completed,stored:records,source_total:s.source_graphs,complete:false,strict,strict_both:both,strict_primitive_both:prim,boundary,at_least_half:half,below_third:below,maximum_histogram:bins,source_sha256:s.source_archive_sha256,pass:s.pass});
  console.log('THIRD_SCAN_PARTIAL',JSON.stringify(counts.at(-1)));
}
function checkComplement(rows){
  const map=new Map(rows.map(x=>[x.record.host_graph6,x]));assert.equal(map.size,rows.length);
  for(const a of rows){const b=map.get(a.record.complement_graph6);assert(b,'missing complement candidate');assert.equal(b.maximum,a.maximum);assert.equal(b.primitive,a.primitive);assert.equal(b.both,a.both);}
}
checkComplement(candidates);checkComplement(partialCandidates);
await fs.writeFile(path.join(out,'scan.json'),JSON.stringify({schema:mode==='strict'?'eppa-strict-third-scan-v1':'eppa-exact-third-scan-v1',mode,counts,complete_orders:37,complete_graphs:2906365,...(mode==='strict'?{strict_count:candidates.length,partial_strict_count:partialCandidates.length}:{boundary_count:candidates.length})},null,2)+'\n');
await fs.writeFile(path.join(out,'candidates.jsonl'),[...candidates,...partialCandidates].map(x=>JSON.stringify(x)+'\n').join(''));
await fs.writeFile(path.join(out,'small.jsonl'),small.map(x=>JSON.stringify(x)+'\n').join(''));
console.log('THIRD_SCAN_COMPLETE',JSON.stringify({complete:candidates.length,partial:partialCandidates.length,small:small.length}));
