// Extract graph6-only input with the original source ordinal permutation.
// The solver receives this directory, not the reference witness archive.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {readPacked} from '../webapp/compact-catalogue-reader.mjs';
import {unpackGroup} from '../webapp/compact-pairs.mjs';
const [root,out]=process.argv.slice(2),m=JSON.parse(await fs.readFile(path.join(root,'manifest.json'),'utf8'));
assert.equal(m.schema,'eppa-compact-pairs-v2');
await fs.mkdir(out,{recursive:true});
const chunks=[],seen=new Uint8Array(m.records/2);
for(const [i,c] of m.chunks.entries()){
  const raw=await readPacked(pathToFileURL(path.resolve(root)+'/'),c,async u=>new Response(await fs.readFile(u)));
  const rows=new TextDecoder().decode(raw).trimEnd().split('\n').map(l=>{
    const [ordinal,q]=JSON.parse(l);assert(Number.isInteger(ordinal)&&ordinal>=0&&ordinal<seen.length&&!seen[ordinal]);seen[ordinal]=1;
    if(q[0]===1)return [ordinal,q[2][1],Boolean(q[1])];
    const group=unpackGroup(q),a=group.find(r=>r.host_graph6===r.computed_from);
    assert(a&&group.length===2);return [ordinal,a.host_graph6,group[0]!==a];
  });
  assert.equal(rows.length*2,c.rows);
  const bytes=Buffer.from(rows.map(x=>JSON.stringify(x)+'\n').join('')),z=gzipSync(bytes),file='input-'+String(i).padStart(6,'0')+'.jsonl.gz';
  await fs.writeFile(path.join(out,file),z);
  chunks.push({file,bytes:bytes.length,packedBytes:z.length,rows:c.rows,sha256:createHash('sha256').update(bytes).digest('hex')});
}
assert(seen.every(x=>x===1));
await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify({schema:'eppa-graph6-only-groups-v1',order:m.order,records:m.records,source_commit:m.source_commit,source_sha256:m.source_sha256,chunks})+'\n');
console.log('GRAPH6_ONLY_INPUT',m.order,m.records,chunks.length);
