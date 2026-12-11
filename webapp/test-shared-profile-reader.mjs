import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {loadSharedProfiles,savedCoherence} from './shared-profile-reader.mjs';
const n=4,source_sha256='a'.repeat(64),archive_manifest_sha256='b'.repeat(64);
const data={schema:'eppa-shared-obstacles-coherence-v1',order:n,source_sha256,archive_manifest_sha256,semantic:false,
  actions:[{n,mode:0,gs:[[1,2,3,0]]}],
  profiles:[{id:0,action:0,maxima:['3','5'],maximal_statuses:['no','yes']}]};
// Deliberately synthetic marked statuses, to test the transport machinery,
// not a certificate for an actual graph. The order maps profile->record.
const files=new Map();
function pack(file,b){
  const raw=Buffer.isBuffer(b)?b:Buffer.from(JSON.stringify(b));
  files.set(file,gzipSync(raw));return {file,bytes:raw.length,sha256:createHash('sha256').update(raw).digest('hex')};
}
const aux={order:n,records:2,source_sha256,archive_manifest_sha256};
aux.shared_profiles={...aux,profiles:1,actions:1,payload:pack('profiles.json.gz',data),
  locators:pack('profile-ids.bin.gz',Buffer.alloc(8)),
  transport:pack('transports.bin.gz',Buffer.from([0,1,2,3,2,0,1,3]))};
const get=async url=>new Response(files.get(url.pathname.split('/').at(-1)));
const overlay=await loadSharedProfiles({},aux,new URL('https://example.com/'),get);
const r={order:n,witnesses:[{selected_vertices:[0,2]},{selected_vertices:[1,2]}]};
assert.deepEqual(overlay.statuses(0,r),['yes','no']);
const reordered={order:n,witnesses:[{selected_vertices:[0,2]},{selected_vertices:[1,2]}]};
assert.deepEqual(overlay.statuses(1,reordered),['no','yes']);
assert.equal(savedCoherence(r,{...r.witnesses[0],query_embedding:[0]},['yes','no']),'yes');
assert.equal(savedCoherence(r,{...r.witnesses[1],query_embedding:[2]},['yes','no']),'unknown');
assert.equal(savedCoherence(r,r.witnesses[1],['yes','no']),'no');
assert.throws(()=>overlay.statuses(0,{order:n,witnesses:[{selected_vertices:[0,1]}]}),/does not match/);
const old={total:2,runs:Uint32Array.of(0,2,0),counts:{match:2,candidate:0,negative:0,excluded:0,unknown:0}};
for(const wanted of ['yes','no']){
  const result=overlay.filterRuns(old,2,wanted);assert.equal(result.total,2);assert.deepEqual([...result.runs],[0,2,0]);
  assert.equal(overlay.filterRuns(old,3,wanted).counts.negative,2);
}
data.profiles[0].maximal_statuses=['unknown','yes'];
aux.shared_profiles.payload=pack('profiles.json.gz',data);
const bounded=await loadSharedProfiles({},aux,new URL('https://example.com/'),get);
assert.equal(bounded.filterRuns(old,2,'no').counts.unknown,2);
assert.equal(bounded.filterRuns(old,2,'yes').total,2);
assert.equal(bounded.filterRuns(old,3,'no').counts.negative,2);
console.log('SHARED_PROFILE_READER_TRANSPORT_AND_INDEX_VERIFIED');
