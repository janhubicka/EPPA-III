import assert from 'node:assert/strict';
import {mkdtemp,writeFile,readFile,rm} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import {emitProfilePayload} from './stream_auxiliary_profiles.mjs';
const dir=await mkdtemp(join(tmpdir(),'eppa-spool-test-'));
try{
  const header={schema:'eppa-shared-obstacles-coherence-v1',order:24,types:['A_'],actions:[{n:24}]};
  const rows=[{id:0,hosts:0,maximal_statuses:['yes'],positive:[]},{id:1,hosts:0,reason:'časový limit',maximal_statuses:['unknown'],obstacles:[]}];
  const spool=join(dir,'rows.ndjson');
  await writeFile(spool,rows.map(p=>JSON.stringify(p)).join('\n')+'\n');
  const profiles=[{hosts:15},{hosts:901}];
  const out=await emitProfilePayload(dir,spool,header,profiles);
  const compressed=await readFile(join(dir,out.file)),raw=gunzipSync(compressed);
  const expected=Buffer.from(JSON.stringify({...header,profiles:rows.map((p,i)=>({...p,hosts:profiles[i].hosts}))})+'\n');
  assert.deepEqual(raw,expected);
  assert.equal(out.bytes,raw.length);assert.equal(out.packedBytes,compressed.length);
  assert.equal(out.sha256,createHash('sha256').update(raw).digest('hex'));
  await assert.rejects(()=>emitProfilePayload(dir,spool,header,[{hosts:1}]));
  console.log('STREAMED_PROFILE_PAYLOAD_VERIFIED');
}finally{await rm(dir,{recursive:true,force:true});}
