import assert from 'node:assert/strict';
import {reconstructPair,perm,decodePerm,bytes,verifyRecoveryBinary} from './order4042-recovery-codec.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {encodeSelection,inducedCode} from '../webapp/compact-catalogue.mjs';
// Use a matching and its
// complement, with a nontrivial dense relabelling.
const n=4, h='C`', p=[2,0,3,1], d=relabel(h,p,true);
// Graph6 for matching edges 01,23 is C`; native metadata here is just
// a deterministic fixture, not a certificate of a full automorphism group.
const P=[];p.forEach((v,i)=>P[v]=i);
const ident=[0,1,2,3],info=[{graph6:h,canonical:h,complement_canonical:relabel(h,ident,true),edges:2,lab:ident,generators:[[1,0,3,2]]},{graph6:d,canonical:relabel(h,ident,true),complement_canonical:h,edges:4,complement_lab:P,generators:[]}];
const S=[[0,1],[2,3]], W=S.map(s=>encodeSelection(s,n));
const rows=reconstructPair(h,d,info,'fixture',W,n);
assert.deepEqual(rows[0].witnesses,S.map(s=>({selected_vertices:s,subgraph_graph6:inducedCode(h,s)})));
assert.deepEqual(rows[1].witnesses.map(w=>w.selected_vertices),[[0,2],[1,3]]);
assert.equal(rows[0].connected,false);assert.equal(rows[1].connected,true);
assert.equal(rows[1].computed_from,h);assert.equal(rows[0].complement_graph6,d);
assert.equal(bytes(rows).toString(),rows.map(x=>JSON.stringify(x)+'\n').join(''));
assert.deepEqual(decodePerm(perm(p),n),p);assert.equal(perm(ident),null);
assert.throws(()=>decodePerm('????',n));assert.throws(()=>reconstructPair(h,d,info,'fixture',[W[0],W[0]],n));
assert.throws(()=>reconstructPair(h,d,[info[0],{...info[1],complement_lab:ident}],'fixture',W,n));
// Verify both the ordinary exact binary path and the explicit portable rebuild path.
const fs=await import('node:fs/promises'),os=await import('node:os'),path=await import('node:path'),crypto=await import('node:crypto');
const temp=await fs.mkdtemp(path.join(os.tmpdir(),'eppa-recovery-test-'));
try{
  const original=path.join(temp,'original'),rebuilt=path.join(temp,'rebuilt');
  await fs.writeFile(original,'original native bytes');await fs.writeFile(rebuilt,'portable bytes');
  const m={graph_index_sha256:crypto.createHash('sha256').update('original native bytes').digest('hex')};
  await verifyRecoveryBinary(m,original);
  await verifyRecoveryBinary(m,rebuilt,original);
  await assert.rejects(verifyRecoveryBinary(m,rebuilt));
  await assert.rejects(verifyRecoveryBinary(m,original,rebuilt));
  await assert.rejects(verifyRecoveryBinary(m,original,original));
  await assert.rejects(verifyRecoveryBinary(m,path.join(temp,'missing'),original));
}finally{await fs.rm(temp,{recursive:true,force:true});}
console.log('ORDER4042_RECOVERY_FIXTURE_PASSED');
