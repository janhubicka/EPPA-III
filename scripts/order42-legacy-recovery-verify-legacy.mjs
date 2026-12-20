import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {relabel} from './webapp/compact-pairs.mjs';
import {inducedCode} from './webapp/compact-catalogue.mjs';
const root=path.dirname(fileURLToPath(import.meta.url)), dir=path.join(root,'legacy-original');
const sha=b=>createHash('sha256').update(b).digest('hex');
const oid=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const src=fs.readFileSync(path.join(root,'source-inventory.tsv')), idx=fs.readFileSync(path.join(root,'index-inventory.tsv'));
const source_inventory_sha256=sha(src),index_inventory_sha256=sha(idx);
assert.equal(source_inventory_sha256,'60d5d4faf0527d3c97f719c0b6f916f100ae3f96bfadd2d5ae225620b7dd647b');
assert.equal(index_inventory_sha256,'908e9e1c9dffc70e90142f5b528b81b31faf50f8a45e51d07b0048d5e66d3743');
const scan=b=>b.toString().trimEnd().split('\n').map(l=>l.split('\t'));
const all=scan(src), indexed=new Set(scan(idx).map(x=>x[0]));
const shards=all.filter(x=>x[0].endsWith('.gz')&&!indexed.has(x[0]));
assert.equal(shards.length,103);assert.deepEqual(shards,all.filter(x=>x[0].endsWith('.gz')).slice(0,103));
const metadata=all.filter(([p])=>p==='summary.json'||/^degree(0[0-9]|10)\/summary\.json$/.test(p));
assert.equal(metadata.length,12);
function checkBlob([p,o,size]){const data=fs.readFileSync(path.join(dir,p));assert.equal(data.length,Number(size));assert.equal(oid(data),o,p);return data}
const meta=metadata.map(row=>{const b=checkBlob(row);return {path:row[0],bytes:b.length,sha256:sha(b),git_oid:row[1]}});
const summary=JSON.parse(fs.readFileSync(path.join(dir,'summary.json')));
assert.equal(summary.order,42);assert.equal(summary.complete_pairs,4731113);assert.equal(summary.source_graphs,9462226);assert(summary.complete);
assert.equal(summary.source_archive_sha256,'f0f54218fcca44ef521072c8e7173e28ecce91dfbbe632f648c0c2952dfae36e');
const stream=createHash('sha256'),seen=new Set(),counts=Array(11).fill(0),report=[];let packed=0,bytes=0,pairs=0,witnesses=0;
function native(labels){
 const a=spawnSync(path.join(root,'graph-index'),[],{input:labels.join('\n')+'\n',encoding:'utf8',timeout:120000,maxBuffer:64*1024*1024,env:{...process.env,LD_LIBRARY_PATH:path.join(root,'native-lib')}});
 assert.equal(a.status,0,JSON.stringify({error:a.error?.message,stderr:a.stderr,signal:a.signal}));
 const rows=a.stdout.trimEnd().split('\n').map(JSON.parse);assert.deepEqual(rows.map(x=>x.graph6),labels);return rows;
}
function selections(r){
 const ws=r.witnesses.map(w=>{const S=w.selected_vertices;assert(S.every((x,i)=>Number.isInteger(x)&&x>=0&&x<42&&(!i||S[i-1]<x)));assert.equal(inducedCode(r.host_graph6,S),w.subgraph_graph6);return S.join(',')});
 assert.equal(ws.length,new Set(ws).size);witnesses+=ws.length;return ws.sort();
}
for(const row of shards){
 const p=row[0],b=checkBlob(row),raw=gunzipSync(b);assert.equal(raw.at(-1),10);
 const rs=raw.toString('ascii').trimEnd().split('\n').map(JSON.parse);
 assert(rs.length&&rs.length%2===0);
 const d=Number(p.slice(6,8));
 for(let k=0;k<rs.length;k+=256){
  const rr=rs.slice(k,k+256), nn=native(rr.map(r=>r.host_graph6));
  for(let i=0;i<rr.length;i+=2){
    const order=rr[i].edges<rr[i+1].edges?[i,i+1]:[i+1,i];const [a,b]=order.map(j=>rr[j]),[A,B]=order.map(j=>nn[j]);
    for(const [r,n] of [[a,A],[b,B]]){
      assert.equal(r.order,42);assert.equal(r.schema,'eppa-catalogue-v1');assert.equal(r.status,'complete');assert.equal(r.minimum_vertices,1);
      assert(!seen.has(r.host_graph6));seen.add(r.host_graph6);
      assert.equal(r.canonical_graph6,n.canonical);assert.equal(r.edges,n.edges);assert.equal(r.complement_graph6,r===a?b.host_graph6:a.host_graph6);
    }
    assert.equal(a.edges,d*21);assert.equal(a.edges+b.edges,861);
    assert.equal(A.canonical,B.complement_canonical);assert.equal(A.complement_canonical,B.canonical);
    assert.equal(a.computed_from,a.host_graph6);assert.equal(b.computed_from,a.host_graph6);assert.equal(a.complement_transport,false);assert.equal(b.complement_transport,true);assert.equal(a.method,b.method);
    const P=Array(42);A.lab.forEach((v,j)=>P[v]=B.complement_lab[j]);
    assert.equal(new Set(P).size,42);assert.equal(relabel(b.host_graph6,P,true),a.host_graph6);
    selections(a);const dense=selections(b);
    const transported=a.witnesses.map(w=>w.selected_vertices.map(v=>P[v]).sort((a,b)=>a-b).join(',')).sort();
    assert.deepEqual(transported,dense,'exact witness complement transport '+p+' pair '+(k+i)/2);
  }
 }
 stream.update(raw);bytes+=raw.length;packed+=b.length;pairs+=rs.length/2;counts[d]+=rs.length/2;
 report.push({path:p,pairs:rs.length/2,packed_bytes:b.length,packed_sha256:sha(b),raw_bytes:raw.length,raw_sha256:sha(raw),git_oid:row[1]});
 if(report.length%10===0)console.error('verified',report.length,pairs);
}
assert.equal(packed,28631458);assert.equal(seen.size,pairs*2);assert.deepEqual(counts,summary.source_degree_counts.slice(0,11));
for(let d=0;d<11;d++){const q=JSON.parse(fs.readFileSync(path.join(dir,'degree'+String(d).padStart(2,'0')+'/summary.json')));assert.equal(q.complete_pairs,counts[d]);assert.equal(q.stored_graphs,counts[d]*2);assert(q.complete);}
const result={schema:'eppa-order42-legacy-exact-recovery-v1',order:42,source:'e244744a5d35af40e29580c8bbe7d93af9291cda',index:'78ac25133a83e2bf063c98ceaa092e742fcb7936',source_inventory_sha256,index_inventory_sha256,graph_index_sha256:sha(fs.readFileSync(path.join(root,'graph-index'))),first_shard:0,stop_shard:103,shards:report,metadata:meta,pairs,graphs:pairs*2,packed_bytes:packed,raw_bytes:bytes,prefix_sha256:stream.digest('hex'),counts,witnesses,exact_packed:true,exact_raw:true,exact_metadata:true,complements_checked:true,exact_witness_transport:true,index_rows_created:0};
console.log(JSON.stringify(result,null,2));
