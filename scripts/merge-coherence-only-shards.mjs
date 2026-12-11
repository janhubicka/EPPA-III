import assert from 'node:assert/strict';
import {readFile,writeFile,mkdir,readdir,mkdtemp,rm} from 'node:fs/promises';
import {openSync,closeSync,writeSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {createHash} from 'node:crypto';
import {gzipSync,gunzipSync} from 'node:zlib';
import {emitProfilePayload} from './stream_auxiliary_profiles.mjs';
const [site,input,out,...ns]=process.argv.slice(2);assert(site&&input&&out&&ns.length);
const json=async p=>JSON.parse(await readFile(p,'utf8')),sha=b=>createHash('sha256').update(b).digest('hex');
const reg=(await json(join(site,'compact-catalogue/index.json'))).orders;
const manifests=[];
async function search(root){
  for(const e of await readdir(root,{withFileTypes:true})){
    const p=join(root,e.name);
    if(e.isDirectory()&&!e.name.endsWith('.tmp'))await search(p);
    else if(e.isFile()&&e.name==='manifest.json'){
      const m=await json(p);
      if(m.schema==='eppa-coherence-only-shard-v1')manifests.push({m,dir:root});
    }
  }
}
await search(input);await mkdir(out,{recursive:true});
const orders=[];
for(const n of ns.map(Number)){
  const spec=reg[n],aux=spec.auxiliary,semantic=spec.format==='orbital-v1',weight=semantic?2:1,total=spec.records/weight;
  assert.equal(sha(await readFile(join(site,'compact-catalogue',spec.file))),aux.archive_manifest_sha256);
  const shards=manifests.filter(x=>x.m.order===n).sort((a,b)=>a.m.lo-b.m.lo);
  const dir=join(out,'order'+String(n).padStart(2,'0'));await mkdir(dir,{recursive:true});
  const scratch=await mkdtemp(join(tmpdir(),'coherence-merge-')),spool=join(scratch,'profiles.ndjson'),fd=openSync(spool,'w');
  const actions=[],profiles=[],ids=Buffer.alloc(4*total),transport=semantic?null:Buffer.alloc(n*spec.records);
  const counts={records:0,coherenceHosts:0,maximalYes:0,maximalNo:0,maximalUnknown:0,coherenceRegression:0};
  let offset=0,seconds=0,profileUnknown=0;
  for(const {m,dir:src} of shards){
    assert(m.lo===offset&&m.hi>m.lo&&m.hi<=total&&m.total===total&&m.records===weight*(m.hi-m.lo),'Noncontiguous or overlapping shards');
    assert(m.source_sha256===aux.source_sha256&&m.archive_manifest_sha256===aux.archive_manifest_sha256&&m.format===spec.format,'Stale shard');
    async function load(desc){
      const z=await readFile(join(src,desc.file)),b=gunzipSync(z);
      assert(z.length===desc.packedBytes&&b.length===desc.bytes&&sha(b)===desc.sha256,'Shard digest mismatch');return b;
    }
    const data=JSON.parse(await load(m.payload)),loc=await load(m.locators);
    assert(data.schema==='eppa-shared-obstacles-coherence-v1'&&data.coherenceOnly===true&&data.order===n&&data.semantic===semantic&&data.source_sha256===aux.source_sha256&&data.archive_manifest_sha256===aux.archive_manifest_sha256);
    assert.equal(data.profiles.length,m.profiles);assert.equal(data.actions.length,m.actions);assert.equal(loc.length,4*(m.hi-m.lo));
    const pOffset=profiles.length,aOffset=actions.length,freq=new Uint32Array(m.profiles);
    for(let i=0;i<m.hi-m.lo;i++){
      const p=loc.readUInt32LE(4*i);assert(p<m.profiles);freq[p]++;
      ids.writeUInt32LE(pOffset+p,4*(m.lo+i));
    }
    const tc={coherenceHosts:0,maximalYes:0,maximalNo:0,maximalUnknown:0};
    for(const [i,p] of data.profiles.entries()){
      assert(p.id===i&&p.action>=0&&p.action<m.actions&&p.hosts===weight*freq[i]&&p.hosts>0);
      assert(p.obstaclesComplete===false&&p.maxima.length===p.maximal_statuses.length&&new Set(p.maxima).size===p.maxima.length);
      for(const st of p.maximal_statuses){assert(['yes','no','unknown'].includes(st));tc['maximal'+st[0].toUpperCase()+st.slice(1)]+=p.hosts;}
      if(p.coherenceComplete){assert(!p.maximal_statuses.includes('unknown'));tc.coherenceHosts+=p.hosts;}
      if(p.maximal_statuses.includes('unknown'))profileUnknown++;
      writeSync(fd,JSON.stringify({...p,id:i+pOffset,action:p.action+aOffset})+'\n');
      profiles.push({hosts:p.hosts});
    }
    for(const [k,v] of Object.entries(tc))assert.equal(m[k],v,'Shard aggregate mismatch '+k);
    assert.equal(m.coherenceComplete,m.coherenceHosts===m.records);
    if(transport){const b=await load(m.transport);assert.equal(b.length,n*m.records);b.copy(transport,n*m.lo);}
    else assert(!m.transport);
    actions.push(...data.actions);
    for(const k of Object.keys(counts))counts[k]+=m[k];seconds+=m.seconds;offset=m.hi;
    console.log('MERGED_COHERENCE_SHARD',n,m.lo,m.hi,m.records,m.maximalUnknown);
  }
  assert.equal(offset,total,'Missing final shard');
  assert.equal(counts.records,spec.records);
  assert.equal(counts.maximalYes+counts.maximalNo+counts.maximalUnknown,aux.maximal_orbits,'Maximal-orbit reverse census mismatch');
  closeSync(fd);
  const payload=await emitProfilePayload(dir,spool,{schema:'eppa-shared-obstacles-coherence-v1',order:n,source_sha256:aux.source_sha256,archive_manifest_sha256:aux.archive_manifest_sha256,semantic,types:[],coherenceOnly:true,actions},profiles);
  await rm(scratch,{recursive:true,force:true});
  async function emit(file,raw){
    const z=gzipSync(raw,{level:9});await writeFile(join(dir,file),z);
    return {file,bytes:raw.length,packedBytes:z.length,sha256:sha(raw)};
  }
  const locators=await emit('profile-ids.bin.gz',ids),tr=transport?await emit('transports.bin.gz',transport):null;
  const m={order:n,format:spec.format,source_sha256:aux.source_sha256,archive_manifest_sha256:aux.archive_manifest_sha256,
    ...counts,coherenceOnly:true,positiveCountsAvailable:false,coherenceComplete:counts.coherenceHosts===counts.records,profiles:profiles.length,actions:actions.length,profileUnknown,
    obstaclesComplete:false,obstacleHosts:0,obstacleOrbits:0,strictOrbits:0,types:0,dualVerified:0,dualSkipped:0,auditedLegacy:0,
    positiveYes:0,positiveNo:0,positiveUnknown:0,payload,locators,...(tr?{transport:tr}:{}),
    packedBytes:payload.packedBytes+locators.packedBytes+(tr?.packedBytes??0),seconds,shards:shards.map(({m})=>[m.lo,m.hi])};
  await writeFile(join(dir,'manifest.json'),JSON.stringify(m,null,2)+'\n');orders.push(m);
  console.log('COHERENCE_ONLY_ORDER',JSON.stringify(m));
}
await writeFile(join(out,'index.json'),JSON.stringify({schema:'eppa-shared-auxiliary-index-v1',orders},null,2)+'\n');
