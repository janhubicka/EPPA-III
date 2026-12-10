#!/usr/bin/env node
import {dictionary,decodeLabelledGraph,transformLabelledRow} from '../webapp/orbital-labelled.mjs';
// Build a lossless, searchable archive from immutable complementary census shards.
// Pair sorting uses disk buckets, never a whole-order array of decoded records.
// restore independently reconstructs the exact original JSONL bytes and summaries.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {gzipSync,gunzipSync,brotliCompressSync,constants} from 'node:zlib';
import {packGroup,unpackGroup,groupSize,checkPair} from '../webapp/compact-pairs.mjs';
import {packRecord,filterEntry} from '../webapp/compact-catalogue.mjs';
import {hash32,lookupIds} from '../webapp/compact-catalogue-reader.mjs';
import {primitiveAction} from '../webapp/compact-primitive.mjs';
const sha=b=>createHash('sha256').update(b).digest('hex');
const gz=b=>gzipSync(b,{level:6});
const pad=(n,k=2)=>String(n).padStart(k,'0');
const json=b=>JSON.parse(b.toString('utf8'));
const asBytes=s=>Buffer.from(s,'utf8');
const CHUNK_PAIRS=256;
async function files(root,dir=''){
  const result=[];
  for(const ent of await fs.readdir(path.join(root,dir),{withFileTypes:true})){
    const p=path.join(dir,ent.name);
    if(ent.isDirectory())result.push(...await files(root,p));
    else if(ent.isFile())result.push(p);
    else throw Error('Unexpected source entry '+p);
  }
  return result.sort();
}
async function emit(root,file,raw,extra={}){
  const b=Buffer.from(raw),z=gz(b);
  const target=path.join(root,file);await fs.mkdir(path.dirname(target),{recursive:true});await fs.writeFile(target,z);
  assert.deepEqual(gunzipSync(z),b);
  return {file,sha256:sha(b),bytes:b.length,packedBytes:z.length,...extra};
}
function nativeIndex(rows,index){
  const p=spawnSync(index,[],{input:rows.map(r=>r.host_graph6).join('\n')+'\n',encoding:'utf8',maxBuffer:64*1024*1024,timeout:120000});
  if(p.error)throw p.error;
  assert.equal(p.status,0,p.stderr);
  const result=p.stdout.trim().split('\n').map(JSON.parse);
  assert.deepEqual(result.map(r=>r.graph6),rows.map(r=>r.host_graph6));
  return result;
}
function verifySummary(s,n){
  assert.equal(s.order,n);assert.equal(s.complete,true);assert.equal(s.complete_graphs,s.source_graphs);
  if(s.schema==='eppa-odd-sharded-v1'){
    assert.equal(n%2,1);
    assert(Number.isSafeInteger(s.self_complementary)&&s.self_complementary>=0&&s.self_complementary<=s.source_groups);
    assert.equal(s.complete_groups,s.source_groups);
    assert.equal(2*s.source_groups-s.self_complementary,s.source_graphs);
    assert.deepEqual(s.statuses,{complete:s.source_graphs});assert.deepEqual(s.failed_groups,[]);
    return;
  }
  assert.equal(s.complete_pairs*2,s.source_graphs);
  assert.equal(s.strata.length,n/2);
  // The older order-32 verified summary records counts in its strata.
  const counts=s.source_degree_counts??s.strata.map(x=>x.source_pairs);
  assert.equal(counts.length,n/2);
  assert.equal(s.strata.reduce((a,x)=>a+x.source_pairs,0),s.source_pairs);
  for(const [i,x] of s.strata.entries()){
    assert.equal(x.degree,i);assert.equal(x.complement_degree,n-1-i);assert.equal(x.complete,true);
    assert.equal(x.source_pairs,counts[i]);assert.equal(x.complete_pairs,x.source_pairs);
    assert.deepEqual(x.statuses,{complete:2*x.source_pairs});
  }
}
function pairText(rows){return rows.map(r=>JSON.stringify(r)+'\n').join('');}
function bucketKey(e){
  // Complementary orientations stay together. Maximal sizes are shared;
  // group by size, primitivity and connectivity before grouping by degree.
  const b=e[1]??e[0];return [pad(62-e[0][0]),pad(e[0][2]&31),pad(b[2]&31),pad(Math.min(e[0][4],b[4]))].join('-');
}
async function build(source,out,index,commit,sample){
  assert(/^[0-9a-f]{40}$/.test(commit));await fs.mkdir(out,{recursive:true});
  const spool=path.join(out,'.spool');await fs.mkdir(spool);
  const sourceFiles=await files(source);
  const meta={};for(const p of sourceFiles.filter(x=>/(^|\/)summary\.json$/.test(x)))meta[p]=await fs.readFile(path.join(source,p),'utf8');
  const s=JSON.parse(meta['summary.json']),n=s.order;verifySummary(s,n);
  const odd=s.schema==='eppa-odd-sharded-v1',mixed=odd&&s.self_complementary>0;
  const sourcePairs=odd?s.source_groups:s.source_pairs,shardPairs=odd?s.shard_groups:Math.max(s.shard_pairs??0,s.large_shard_pairs??0);
  const shards=sourceFiles.filter(x=>odd?/^shard\d{4}\.jsonl\.gz$/.test(x):/^degree\d\d\/shard\d{4}\.jsonl\.gz$/.test(x));
  assert(shards.length>0);assert.equal(sourceFiles.length,shards.length+Object.keys(meta).length);
  if(odd){assert(!sample,'odd sample not supported');assert.equal(shards.length,Math.ceil(sourcePairs/shardPairs));assert(shards.every((p,i)=>p==='shard'+pad(i,4)+'.jsonl.gz'));}
  const sourceDigest=createHash('sha256'),sourceShards=[],seen=new Set(),degreeCounts=Array(Math.ceil(n/2)).fill(0);
  const originalPairHashes=Buffer.alloc(32*(sample?shards.length*shardPairs:sourcePairs));
  let pairs=0,singletons=0,oldPacked=0,oldRaw=0,individualPacked=0,sharedPackedOriginalOrder=0,paired=0,fallback=0,rawFallback=0,both=0;
  let individualRaw=0,pairedRaw=0,codecBrotli=0;
  for(const [k,p] of shards.entries()){
    const packed=await fs.readFile(path.join(source,p)),raw=gunzipSync(packed);
    const text=raw.toString('utf8');assert(text.endsWith('\n'));
    const lines=text.slice(0,-1).split('\n'),rows=lines.map(JSON.parse);
    assert(rows.length>0&&rows.length<=2*shardPairs);
    if(!mixed)assert.equal(rows.length%2,0);
    const d=odd?null:Number(p.slice(6,8));if(!odd)assert(Number.isInteger(d)&&d>=0&&d<n/2);
    const indexed=nativeIndex(rows,index),groups=new Map(),pairLines=[],compactLines=[];
    const first=pairs;
    for(let i=0;i<rows.length;){
      const length=mixed&&rows[i].host_graph6===rows[i].complement_graph6?1:2;
      const pair=rows.slice(i,i+length),info=indexed.slice(i,i+length),a=pair.find(r=>r.host_graph6===r.computed_from);
      assert.equal(pair.length,length);
      if(length===2){
        assert.equal(checkPair(pair),n);assert(a&&(odd?pair[0]===a&&a.edges<=n*(n-1)/4:a.edges===n*d/2));
        assert(info[0].canonical===info[1].complement_canonical&&info[1].canonical===info[0].complement_canonical,'native complement pairing mismatch');
      }else{
        assert.equal(info[0].canonical,info[0].complement_canonical);
        assert.equal(pair[0].order,n);singletons++;
      }
      for(const r of pair){
        assert.equal(r.status,'complete');assert.equal(r.minimum_vertices,1);assert(r.witnesses.length>0);
        assert(!seen.has(r.host_graph6),'duplicate original graph6');seen.add(r.host_graph6);
      }
      const old=lines.slice(i,i+length).join('\n')+'\n';
      assert.equal(pairText(pair),old,'Noncanonical source JSONL; cannot claim byte-exact restore');
      const q=packGroup(pair,info);
      assert.equal(pairText(unpackGroup(q)),old,'Pair compression changed original records');
      const prim=primitiveAction(n,pair[0].generators);
      if(length===2)assert.equal(prim,primitiveAction(n,pair[1].generators),'Complement group primitivity disagreement');
      const entries=pair.map((r,j)=>Array.from(filterEntry(r,{connected:r.connected,coconnected:pair[length-1-j].connected,primitive:prim,homogeneous:r.witnesses.some(w=>w.selected_vertices.length===n)},['unknown'])));
      if(pair.every(r=>r.connected))both+=length;
      // All pairs precede all singleton groups. The even record chunk size
      // ensures a pair never straddles a chunk boundary, even at the
      // transition to a tail containing one-record groups.
      const key=(mixed?(length===2?'0-':'1-'):'')+bucketKey(entries),line=JSON.stringify([pairs,q,entries,pair.map(r=>hash32(r.host_graph6))])+'\n';
      if(!groups.has(key))groups.set(key,[]);groups.get(key).push(line);
      pairLines.push(JSON.stringify([pairs,q])+'\n');
      compactLines.push(...pair.map(r=>JSON.stringify(packRecord(r))+'\n'));
      assert((pairs+1)*32<=originalPairHashes.length,'Too many source pairs');
      createHash('sha256').update(old).digest().copy(originalPairHashes,pairs*32);
      pairs++;i+=length;if(!odd)degreeCounts[d]++;
      if(length===2){if(q[0]===1)paired++;else if(q[0]===0)fallback++;else rawFallback++;}
    }
    if(odd)assert.equal(pairs-first,Math.min(shardPairs,sourcePairs-k*shardPairs));
    for(const [key,lines] of groups)await fs.appendFile(path.join(spool,key+'.jsonl'),lines.join(''));
    const compact=asBytes(compactLines.join('')),shared=asBytes(pairLines.join(''));
    individualRaw+=compact.length;pairedRaw+=shared.length;individualPacked+=gz(compact).length;sharedPackedOriginalOrder+=gz(shared).length;
    // Bounded Brotli comparison only in the representative sample; gzip is
    // the shared browser/archive codec, so no extra decompressor is needed.
    if(sample)codecBrotli+=brotliCompressSync(shared,{params:{[constants.BROTLI_PARAM_QUALITY]:5}}).length;
    oldRaw+=raw.length;oldPacked+=packed.length;sourceDigest.update(raw);
    sourceShards.push({path:p,start:first,...(mixed?{groups:pairs-first,records:rows.length}:{pairs:pairs-first}),sha256:sha(raw),bytes:raw.length,packedBytes:packed.length});
    if((k+1)%20===0||k+1===shards.length)console.log('SOURCE_PAIRS',n,k+1,shards.length,pairs);
  }
  if(!sample){assert.equal(pairs,sourcePairs);if(!odd)assert.deepEqual(degreeCounts,s.source_degree_counts??s.strata.map(x=>x.source_pairs));}
  else assert(pairs<sourcePairs,'Sample must not be reported as full coverage');
  assert.equal(singletons,odd?s.self_complementary:0);assert.equal(seen.size,2*pairs-singletons);seen.clear();
  const records=2*pairs-singletons,source_sha256=sourceDigest.digest('hex'),indexData=Buffer.alloc(5*records);
  const bucketCount=Math.max(1,Math.min(1024,Math.ceil(records/8192))),lookup=Array.from({length:bucketCount},()=>[]);
  const chunks=[],seenOrdinals=new Uint8Array(pairs);
  // GitHub recommends at most 3,000 entries per directory. Keep each
  // detail directory below 512 files for the largest orders.
  const detailDirectoryWidth=Math.ceil(records/(2*CHUNK_PAIRS))>3000?512:0;
  const detailPath=j=>'details/'+(detailDirectoryWidth?pad(Math.floor(j/detailDirectoryWidth),3)+'/':'')+pad(j,6)+'.pairs.jsonl.gz';
  let batch=[],batchRecords=0,id=0;
  async function flush(){
    if(!batch.length)return;
    const raw=asBytes(batch.join('')),spec=await emit(out,detailPath(chunks.length),raw,{rows:batchRecords});
    chunks.push(spec);batch=[];batchRecords=0;
  }
  for(const p of (await fs.readdir(spool)).sort()){
    // Read each disk bucket as a stream, including very large degree strata.
    const stream=(await import('node:fs')).createReadStream(path.join(spool,p),{encoding:'utf8'});
    const rl=(await import('node:readline')).createInterface({input:stream,crlfDelay:Infinity});
    for await(const line of rl){
      const [ordinal,q,entries,hashes]=JSON.parse(line);
      assert(Number.isSafeInteger(ordinal)&&ordinal>=0&&ordinal<pairs&&!seenOrdinals[ordinal],'Invalid source ordinal');
      seenOrdinals[ordinal]=1;
      const length=groupSize(q);assert.equal(entries.length,length);assert.equal(hashes.length,length);
      assert(batchRecords+length<=2*CHUNK_PAIRS,'Group crosses chunk boundary');
      for(let i=0;i<length;i++){
        indexData.set(entries[i],5*id);
        lookup[hashes[i]%bucketCount].push([hashes[i],id]);id++;
      }
      batch.push(JSON.stringify([ordinal,q])+'\n');batchRecords+=length;
      if(batchRecords===2*CHUNK_PAIRS)await flush();
    }
  }
  await flush();assert.equal(id,records);assert(seenOrdinals.every(x=>x===1));
  await fs.rm(spool,{recursive:true});
  const indexSpec=await emit(out,'search.bin.gz',indexData),lookupSpecs=[];
  for(const [j,g] of lookup.entries()){
    g.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const b=Buffer.alloc(8*g.length);
    g.forEach(([h,i],k)=>{b.writeUInt32LE(h,8*k);b.writeUInt32LE(i,8*k+4);});
    for(const [h,i] of g)assert(lookupIds(b,h).includes(i));
    lookupSpecs.push(await emit(out,'lookup/'+pad(j,3)+'.bin.gz',b,{rows:g.length}));
  }
  const manifest={schema:mixed?'eppa-compact-groups-v3':'eppa-compact-pairs-v2',scope:sample?'ordinary-eppa-sample':'ordinary-eppa-complete',
    order:n,records,chunkSize:2*CHUNK_PAIRS,...(mixed?{singletons,pairRecords:records-singletons}:{}),source_sha256,source_commit:commit,source_summary_sha256:sha(meta['summary.json']),
    index:indexSpec,chunks,lookup:{buckets:bucketCount,files:lookupSpecs},...(detailDirectoryWidth?{detailDirectoryWidth}: {})};
  const archive={schema:mixed?'eppa-group-archive-v3':'eppa-pair-archive-v2',source_commit:commit,source_sha256,sample,source_meta:meta,source_shards:sourceShards};
  const manifestRaw=asBytes(JSON.stringify(manifest)+'\n');
  await fs.writeFile(path.join(out,'manifest.json'),manifestRaw);
  // Keep the readable archive manifest for offline reconstruction, but
  // use an authenticated gzip representation for large browser downloads.
  const packedManifest=detailDirectoryWidth?await emit(out,'manifest.json.gz',manifestRaw):null;
  await fs.writeFile(path.join(out,'archive.json'),JSON.stringify(archive)+'\n');
  // Independent pass over emitted compressed files, checking every original
  // pair's byte digest, ordinal, and index properties after sorting.
  seenOrdinals.fill(0);id=0;
  for(const spec of chunks){
    const raw=await readSpec(out,spec);
    for(const line of raw.toString('utf8').trimEnd().split('\n')){
      const [ordinal,q]=JSON.parse(line);
      assert(Number.isSafeInteger(ordinal)&&ordinal>=0&&ordinal<pairs&&!seenOrdinals[ordinal]);seenOrdinals[ordinal]=1;
      const rows=unpackGroup(q),digest=createHash('sha256').update(pairText(rows)).digest();
      assert(digest.equals(originalPairHashes.subarray(32*ordinal,32*(ordinal+1))),'Emitted pair digest mismatch');
      const primitive=!!(indexData[id*5+2]&8);
      for(const [j,r] of rows.entries()){
        const entry=filterEntry(r,{connected:r.connected,coconnected:rows[rows.length-1-j].connected,primitive,homogeneous:r.witnesses.some(w=>w.selected_vertices.length===n)},['unknown']);
        assert(Buffer.from(entry).equals(indexData.subarray(5*id,5*(id+1))));
        id++;
      }
    }
  }
  assert.equal(id,records);assert(seenOrdinals.every(x=>x===1));
  const size=xs=>xs.reduce((a,x)=>a+x.packedBytes,0),detailsBytes=size(chunks),lookupBytes=size(lookupSpecs);
  const report={order:n,sample,records,pairs:pairs-singletons,...(mixed?{groups:pairs,singletons}:{}),source_commit:commit,source_sha256,both_connected:both,sourceGraphs:s.source_graphs,
    oldRaw,oldPacked,individualRaw,individualPacked,pairedRaw,sharedPackedOriginalOrder,detailsBytes,indexBytes:indexSpec.packedBytes,lookupBytes,paired,fallback,rawFallback,codecBrotli:sample?codecBrotli:null,...(packedManifest?{packedManifest}: {})};
  await fs.writeFile(path.join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
  console.log('PAIR_ARCHIVE_REPORT',JSON.stringify(report));
}
async function readSpec(root,spec){
  const p=path.join(root,spec.file),packed=await fs.readFile(p);
  assert.equal(packed.length,spec.packedBytes);
  const raw=gunzipSync(packed);
  assert.equal(raw.length,spec.bytes);assert.equal(sha(raw),spec.sha256);
  return raw;
}
async function restore(root,target){
  const m=json(await fs.readFile(path.join(root,'manifest.json'))),a=json(await fs.readFile(path.join(root,'archive.json')));
  const mixed=m.schema==='eppa-compact-groups-v3';
  const labelled=m.orbitalLabels?dictionary(m.order,JSON.parse((await readSpec(root,m.orbitalLabels.dictionary)).toString('utf8'))):null;
  assert.equal(a.schema,mixed?'eppa-group-archive-v3':'eppa-pair-archive-v2');assert.equal(m.source_sha256,a.source_sha256);
  assert.equal(m.source_commit,a.source_commit);
  const groupsIn=s=>mixed?s.groups:s.pairs,recordsIn=s=>mixed?s.records:2*s.pairs;
  assert.equal(m.records,a.source_shards.reduce((s,x)=>s+recordsIn(x),0));
  await fs.mkdir(target,{recursive:true});const spool=path.join(target,'.restore');await fs.mkdir(spool);
  function location(id){let lo=0,hi=a.source_shards.length;while(lo<hi){const k=(lo+hi)>>>1;if(a.source_shards[k].start<=id)lo=k+1;else hi=k;}const j=lo-1,s=a.source_shards[j];assert(s&&id<s.start+groupsIn(s),'Invalid source ordinal');return j;}
  for(const c of m.chunks){
    const raw=await readSpec(root,c),buckets=new Map();
    const lines=raw.toString('utf8').trimEnd().split('\n');assert.equal(lines.reduce((sum,l)=>sum+groupSize(JSON.parse(l)[1]),0),c.rows);
    for(let l of lines){if(labelled)l=JSON.stringify(transformLabelledRow(JSON.parse(l),true,h=>decodeLabelledGraph(h,labelled)));const [id]=JSON.parse(l);assert(Number.isSafeInteger(id)&&id>=0);const j=location(id);if(!buckets.has(j))buckets.set(j,[]);buckets.get(j).push(l+'\n');}
    for(const [j,ls] of buckets)await fs.appendFile(path.join(spool,String(j)),ls.join(''));
  }
  const digest=createHash('sha256');let done=0,restoredRecords=0;
  for(const [j,s] of a.source_shards.entries()){
    const rows=(await fs.readFile(path.join(spool,String(j)),'utf8')).trimEnd().split('\n').map(JSON.parse).sort((x,y)=>x[0]-y[0]);
    assert.equal(rows.length,groupsIn(s));assert.equal(s.start,done);
    assert.equal(rows.reduce((sum,[,p])=>sum+groupSize(p),0),recordsIn(s));
    const raw=asBytes(rows.map(([id,p],i)=>{assert.equal(id,s.start+i);return pairText(unpackGroup(p));}).join(''));
    assert.equal(raw.length,s.bytes);assert.equal(sha(raw),s.sha256);
    digest.update(raw);done+=groupsIn(s);restoredRecords+=recordsIn(s);
    const p=path.join(target,s.path);await fs.mkdir(path.dirname(p),{recursive:true});await fs.writeFile(p,gzipSync(raw,{level:5}));
  }
  assert.equal(restoredRecords,m.records);assert.equal(digest.digest('hex'),a.source_sha256);
  for(const [p,t] of Object.entries(a.source_meta)){const dst=path.join(target,a.sample?'source-reference':'',p);await fs.mkdir(path.dirname(dst),{recursive:true});await fs.writeFile(dst,t);}
  if(a.sample)await fs.writeFile(path.join(target,'sample.json'),JSON.stringify({complete:false,sample:true,records:m.records,source_commit:a.source_commit})+'\n');
  await fs.rm(spool,{recursive:true});
  console.log('PAIR_ARCHIVE_RESTORED',m.order,m.records,a.source_sha256);
}
const [mode,...args]=process.argv.slice(2);
if(mode==='build'){const [source,out,index,commit,scope]=args;assert(['full','sample'].includes(scope));await build(source,out,index,commit,scope==='sample');}
else if(mode==='restore'){const [root,target]=args;await restore(root,target);}
else throw Error('Usage: build SOURCE OUT GRAPH_INDEX COMMIT full|sample; restore ARCHIVE DEST');
