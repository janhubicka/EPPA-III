// Regression against two independently pinned, completed order-46 shards.
// The fixture files come from the exact source/index checkpoints shown below,
// not from the reconstructed output. No census solving is performed.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import {reconstructPair,bytes} from './order46-recovery-codec.mjs';
import {encodeSelection} from '../webapp/compact-catalogue.mjs';
const [root,binary]=process.argv.slice(2);
assert(root&&binary,'Usage: test-order46-recovery-codec.mjs FIXTURE_DIRECTORY GRAPH_INDEX');
const fixtures=[
  ['06','ac2536d0afcc931bcdec84ed2c314d5a80cc3de1','49392a6e2439b1c1ff207d342b36a681a7f0aa9c',497],
  ['21','cf6439fd53084a298a29c58a026282b79dcc2e0d','b995cfe42195426fbed56f9a4666fab56aa814da',4096]
];
const sha=b=>createHash('sha256').update(b).digest('hex');
const oid=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const rows=b=>{assert.equal(b.at(-1),10);return b.toString('ascii').trimEnd().split('\n').map(JSON.parse);};
const reports=[];
for(const [d,rs,is,count] of fixtures){
  const packed=fs.readFileSync(path.join(root,'order46_degree'+d+'_shard0000.jsonl.gz'));
  const ip=fs.readFileSync(path.join(root,'order46-index_degree'+d+'_shard0000.jsonl.gz'));
  assert.equal(oid(packed),rs);assert.equal(oid(ip),is);
  const raw=gunzipSync(packed),ir=gunzipSync(ip),original=rows(raw),labels=rows(ir);
  assert.equal(labels.length,count);assert.equal(original.length,2*count);
  assert.equal(new Set(labels.flat()).size,2*count);
  assert(bytes(labels).equals(ir));
  const output=[];
  for(let i=0;i<count;i+=128){
    const l=labels.slice(i,i+128),flat=l.flat();
    const p=spawnSync(binary,[],{input:flat.join('\n')+'\n',encoding:'utf8',timeout:120000,maxBuffer:64*1024*1024});
    assert.equal(p.status,0,p.stderr);const info=p.stdout.trimEnd().split('\n').map(JSON.parse);
    assert.deepEqual(info.map(x=>x.graph6),flat);
    for(let j=0;j<l.length;j++){
      const a=original[2*(i+j)],b=original[2*(i+j)+1],[h,c]=l[j];
      assert.equal(a.host_graph6,h);assert.equal(b.host_graph6,c);
      const ws=a.witnesses.map(w=>encodeSelection(w.selected_vertices,46));assert(ws.every(s=>s!==null));
      output.push(...reconstructPair(h,c,info.slice(2*j,2*j+2),a.method,ws,46));
    }
  }
  assert(bytes(output).equals(raw),'raw mismatch degree '+d);
  for(const [b,z] of [[raw,packed],[ir,ip]]){
    const p=spawnSync('python3',['-c','import sys,gzip; f=gzip.GzipFile(filename="",fileobj=sys.stdout.buffer,mode="wb",mtime=0,compresslevel=5);f.write(sys.stdin.buffer.read());f.close()'],{input:b,maxBuffer:64*1024*1024,timeout:60000});
    assert.equal(p.status,0,p.stderr?.toString());assert(p.stdout.equals(z),'packed mismatch degree '+d);
  }
  reports.push({degree:Number(d),pairs:count,graphs:2*count,result_git_oid:rs,index_git_oid:is,result_raw_sha256:sha(raw),index_raw_sha256:sha(ir),result_packed_sha256:sha(packed),index_packed_sha256:sha(ip)});
}
console.log(JSON.stringify({schema:'eppa-order46-recovery-regression-v1',source:'a83ab3cea9308b1aa4cb2b92112de05afd7c0b25',index:'5b3bb5a9a5123fe30e302f7b492c4d39587c76cf',graph_index_sha256:sha(fs.readFileSync(binary)),exact_packed:true,exact_raw:true,complements_checked:true,fixtures:reports},null,2));
