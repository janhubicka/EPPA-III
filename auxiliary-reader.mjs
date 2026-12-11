import {certifyActionCoherence} from './coherence-action-certificate.mjs';
import {loadSharedProfiles} from './shared-profile-reader.mjs';
import {matchInduced} from './auxiliary-query.mjs';
// Versioned, checksummed auxiliary overlay. Ordinary archive IDs are unchanged.
import {readPacked} from './compact-catalogue-reader.mjs';
import {scanIndex,scanIndexRuns,indexAt} from './compact-catalogue.mjs';
import {decode,findInduced,budget,Limit,CLASSIFICATION_GROUPS,classificationGroups} from './core.mjs';
import {actionPatternMap,recipeTypes} from './orbital-reverse.mjs';
const require=(x,msg)=>{if(!x)throw Error(msg);};
const hex=b=>Array.from(b,x=>x.toString(16).padStart(2,'0')).join('');
const digest=async b=>hex(new Uint8Array(await crypto.subtle.digest('SHA-256',b)));
const jsonBytes=b=>JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(b));
const validDigest=x=>typeof x==='string'&&/^[0-9a-f]{64}$/.test(x);
const auxBase=(reg,n)=>new URL('../auxiliary/order'+String(n).padStart(2,'0')+'/',reg.url);

function identity(spec,reader,aux){
  require(aux&&aux.order===spec.order&&aux.records===spec.records&&aux.source_sha256===spec.source_sha256&&aux.format===spec.format&&validDigest(aux.archive_manifest_sha256),'Auxiliary source identity mismatch');
  require(reader.manifest.records===aux.records&&reader.manifest.source_sha256===aux.source_sha256,'Auxiliary record count mismatch');
}
function checkedPayload(p,file){require(p&&p.file===file&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&validDigest(p.sha256),'Invalid auxiliary payload');return p;}
function checkedType(x,k){return x===null||(Number.isInteger(x)&&x>=0&&x<k);}
function loadPatterns(data,reader){
  require(data.schema==='eppa-orbital-reverse-v1'&&Array.isArray(data.actions)&&data.actions.length===reader.actions.length,'Reverse action count mismatch');
  return data.actions.map((a,i)=>{
    const g=reader.actions[i];require(a.id===i&&a.mode===g.mode&&Array.isArray(a.rows),'Reverse action identity mismatch');
    for(const p of a.rows){
      require(typeof p.mask==='string'&&/^[0-9a-f]+$/.test(p.mask)&&Number.isInteger(p.size)&&p.size>0&&p.size<=g.n&&Array.isArray(p.orbitals)&&p.orbitals.length<=2&&p.orbitals.every(o=>Number.isInteger(o)&&o>=0&&o<g.pairs.length)&&Array.isArray(p.types)&&p.types.length===1<<p.orbitals.length&&p.types.every(t=>checkedType(t,data.types.length)),'Invalid reverse selection pattern');
      require(p.orbitals.length===2?p.types[0]===null&&p.types[3]===null&&p.types[1]!==null&&p.types[2]!==null:p.types.every(t=>t!==null),'Invalid reverse colour compatibility');
    }
    return actionPatternMap(a.rows);
  });
}
function classifyByte(annotation){
  return classificationGroups(annotation).reduce((m,k)=>m|(1<<CLASSIFICATION_GROUPS.indexOf(k)),0);
}
async function applyClassification(reader,spec,aux,base,fetcher){
  const p=aux.classification;if(!p)return;
  require(p.complete===true&&p.order===spec.order&&p.records===spec.records&&p.source_sha256===spec.source_sha256&&p.archive_manifest_sha256===aux.archive_manifest_sha256,'Classification provenance mismatch');
  const data=jsonBytes(await readPacked(base,checkedPayload(p,'classification.json.gz'),fetcher));
  require(data.schema==='eppa-sparse-classification-v1'&&data.complete===true&&data.records===p.records&&data.source_sha256===p.source_sha256&&data.archive_manifest_sha256===p.archive_manifest_sha256&&data.order===p.order,'Classification payload identity mismatch');
  const entries=Object.entries(data.annotations);
  require(entries.length===p.classified_hosts,'Sparse classification coverage mismatch');
  // Preserve the original immutable browse bytes used by detail decoding.
  const overlay=reader.index.slice();reader.index=overlay;
  reader.search=q=>scanIndex(overlay,q);reader.searchRuns=q=>scanIndexRuns(overlay,q);
  for(let i=3;i<overlay.length;i+=5)overlay[i]=64;
  for(const [key,a] of entries){
    const id=Number(key);
    require(Number.isSafeInteger(id)&&String(id)===key&&id>=0&&id<spec.records&&a.status==='complete'&&a.outer_cases.length>0&&Object.values(a.pairs).every(x=>Array.isArray(x.cases)&&x.cases.length),'Invalid classification entry');
    require(reader.index[id*5]*2>=spec.order,'Classification half-size mismatch');
    const cm=classifyByte(a);require(cm>0&&!(cm&192),'Unexpected classification flag');reader.index[id*5+3]=cm;
  }
  const original=reader.detailWithFacts;
  reader.detailWithFacts=async id=>{
    const item=await original(id),a=data.annotations[String(id)];
    if(a){
      require(a.host_graph6===item.record.host_graph6,'Classification labels differ from archive');
      const selected=new Set(item.record.witnesses.filter(w=>2*w.selected_vertices.length>=spec.order).map(w=>w.selected_vertices.join(',')));
      require(selected.size===Object.keys(a.pairs).length&&Object.keys(a.pairs).every(k=>selected.has(k)),'Classification selection mismatch');
    }
    return {...item,annotation:a??{status:'complete',outer_cases:[],pairs:{}}};
  };
}

// 1: exact positive, 0: exact negative, 2: a bounded test was unresolved.
export function queryStatuses(types,Q){
  return Uint8Array.from(types,code=>{
    const A=decode(code);
    if(Q.length>A.length)return 0;
    try{return matchInduced(Q,A,budget(1000,2000000))?1:0;}
    catch(e){if(e instanceof Limit)return 2;throw e;}
  });
}
function typeSetStatus(types,status){let unknown=false;for(const t of types){const x=status[t];if(x===1)return 1;if(x===2)unknown=true;}return unknown?2:0;}
function regularStatus(patterns,status){
  let p0=0n,p1=0n,u0=0n,u1=0n,constant=0;
  for(const p of patterns.values()){
    if(!p.orbitals.length){const x=status[p.types[0]];if(x===1)constant=1;else if(x===2&&constant!==1)constant=2;continue;}
    require(p.orbitals.length===1,'Regular action has a non-pair maximal selection');
    const b=1n<<BigInt(p.orbitals[0]);
    if(status[p.types[0]]===1)p0|=b;if(status[p.types[1]]===1)p1|=b;
    if(status[p.types[0]]===2)u0|=b;if(status[p.types[1]]===2)u1|=b;
  }
  return (m,c)=>{
    if(c)m=~m;
    if(constant===1||(p0&~m)!==0n||(p1&m)!==0n)return 1;
    if(constant===2||(u0&~m)!==0n||(u1&m)!==0n)return 2;
    return 0;
  };
}
function outputRuns(){let total=0;const runs=[];return {add(start,length=1){if(!length)return;
  if(runs.length&&runs[runs.length-3]+runs[runs.length-2]===start)runs[runs.length-2]+=length;
  else runs.push(start,length,total);total+=length;},finish:()=>({runs:Uint32Array.from(runs),total})};}

export async function reverseSearchRuns(reader,q,Q,signal){
  require(reader.reverse,'Reverse index unavailable');
  const old=reader.searchRuns(q),counts={...old.counts},out=outputRuns(),candidate=old.runs;
  const status=queryStatuses(reader.reverse.data.types,Q);
  let examined=0;
  function classify(id,x){
    examined++;counts.candidate--;
    if(x===1){counts.match++;out.add(id);}
    else if(x===2)counts.unknown++;
    else{require(x===0,'Invalid reverse result');counts.negative++;}
  }
  const check=()=>{if(signal?.aborted)throw Error('Search cancelled');};
  if(reader.reverse.signatures){
    const sets=reader.reverse.sets.map(s=>typeSetStatus(s,status)),ids=reader.reverse.signatures;
    for(let j=0;j<candidate.length;j+=3){
      check();for(let id=candidate[j],end=id+candidate[j+1];id<end;id++)classify(id,sets[ids.getUint32(4*id,true)]);
    }
  }else{
    const tables=reader.reverse.patterns,compiled=reader.actions.map((a,i)=>a.mode===0?regularStatus(tables[i],status):null);
    let j=0;
    const overlaps=(lo,hi)=>{
      while(j<candidate.length&&candidate[j]+candidate[j+1]<=lo)j+=3;
      return j<candidate.length&&candidate[j]<hi;
    };
    for await(const block of reader.recipeBlocks(overlaps)){
      check();
      const a=reader.actions[block.action],p=tables[block.action],regular=compiled[block.action],lo=2*block.first,hi=lo+2*block.rows.length;
      for(let k=j;k<candidate.length&&candidate[k]<hi;k+=3){
        const start=Math.max(lo,candidate[k]),end=Math.min(hi,candidate[k]+candidate[k+1]);
        for(let id=start;id<end;id++){
          const r=block.rows[Math.floor((id-lo)/2)],c=!!(id%2);
          classify(id,regular?regular(r.m,c):typeSetStatus(recipeTypes(a,r.m,r.wsId,p,c),status));
        }
      }
    }
  }
  require(examined===old.total&&counts.candidate===0,'Incomplete reverse coverage');
  const result=out.finish();require(result.total===counts.match,'Reverse count mismatch');
  return {...result,counts};
}

export async function attachAuxiliary(reader,reg,n,fetcher=fetch){
  const spec=reg.orders[n],aux=spec.auxiliary;if(!aux)return reader;
  identity(spec,reader,aux);
  const response=await fetcher(new URL(spec.file,reg.url));require(response.ok,'Cannot verify reverse archive identity');
  const bytes=new Uint8Array(await response.arrayBuffer());
  require(await digest(bytes)===aux.archive_manifest_sha256,'Archive changed since auxiliary index build');
  const base=auxBase(reg,n);
  await applyClassification(reader,spec,aux,base,fetcher);
  if(aux.coherence_certificate){
    const c=aux.coherence_certificate;
    require(reader.orbital&&c.schema==='eppa-universal-coherence-v1'&&c.order===n&&c.records===aux.records&&c.source_sha256===aux.source_sha256&&c.archive_manifest_sha256===aux.archive_manifest_sha256&&c.coherenceComplete===true&&c.allPositiveCoherent===true&&c.coherenceHosts===aux.records&&c.maximalYes===aux.maximal_orbits&&c.maximalNo===0&&c.maximalUnknown===0,'Universal coherence provenance mismatch');
    const hosts=reader.actions.map(()=>0);
    for(const b of reader.manifest.chunks)hosts[b.action]+=2*b.groups;
    require(c.actions.length===reader.actions.length,'Universal coherence action count mismatch');
    for(const [i,a] of reader.actions.entries()){
      const v=certifyActionCoherence(a),saved=c.actions[i];
      require(v&&saved.id===i&&saved.hosts===hosts[i]&&Object.entries(v).every(([k,x])=>saved[k]===x),'Invalid universal coherence action certificate');
    }
    reader.allSelectionsCoherent=true;
    reader.enableSharedCoherence=async()=>{
      const original=reader.detailWithFacts;
      reader.detailWithFacts=async id=>{
        const item=await original(id);
        return {...item,maximalCoherence:item.record.witnesses.map(()=>'yes')};
      };
    };
  }

  // Enable on demand for coherent/noncoherent searches. Do not load the
  // shared profile payload during ordinary reverse search or browsing.
  let sharedTask;
  if(aux.shared_profiles)reader.enableSharedCoherence=()=>sharedTask??=(async()=>{
    const shared=await loadSharedProfiles(reader,aux,base,fetcher),original=reader.detailWithFacts;
    reader.detailWithFacts=async id=>{
      const item=await original(id);
      return {...item,maximalCoherence:shared.statuses(id,item.record)};
    };
    return shared;
  })().catch(e=>{sharedTask=null;throw e;});

  // Load the reverse payload lazily, only when an induced-graph query uses it.
  let task;
  reader.ensureReverse=()=>task??=(async()=>{
    const data=jsonBytes(await readPacked(base,checkedPayload(aux.payload,'reverse.json.gz'),fetcher));
    require(data.order===n&&Array.isArray(data.types)&&data.types.length===aux.types&&new Set(data.types).size===data.types.length,'Invalid reverse type dictionary');
    if(reader.orbital)reader.reverse={data,patterns:loadPatterns(data,reader)};
    else{require(data.schema==='eppa-labelled-reverse-v1','Invalid labelled reverse index');reader.reverse={data};}
    if(aux.signatures){
      let sets=data.sets;
      if(reader.orbital){
        const table=jsonBytes(await readPacked(base,checkedPayload(aux.typeSets,'type-sets.json.gz'),fetcher));
        require(table.schema==='eppa-reverse-type-sets-v1'&&table.order===n,'Invalid semantic type sets');
        sets=table.sets;
        require(sets?.length===aux.signatureSets,'Semantic signature dictionary mismatch');
      }
      require(Array.isArray(sets)&&sets.length&&sets.every(s=>Array.isArray(s)&&s.length&&s.every(t=>Number.isInteger(t)&&t>=0&&t<data.types.length)),'Invalid reverse signatures');
      const b=await readPacked(base,checkedPayload(aux.signatures,'signatures.bin.gz'),fetcher);
      require(b.length===4*spec.records,'Reverse signature coverage mismatch');
      const view=new DataView(b.buffer,b.byteOffset,b.byteLength);
      for(let i=0;i<spec.records;i++)require(view.getUint32(4*i,true)<sets.length,'Invalid signature ID');
      Object.assign(reader.reverse,{sets,signatures:view});
    }else require(reader.orbital,'Missing labelled reverse signatures');
    return reader.reverse;
  })().catch(e=>{task=null;throw e;});
  return reader;
}
