#!/usr/bin/env node
// Research pilot, never changes an authoritative archive.
// Exact path keeps all original labels, generators, maps and record bytes.
// Semantic paths preserve graphs, full actions and all maximal orbit lists
// up to checked relabelling; original-label provenance is a separate stream.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {gzipSync,gunzipSync,brotliCompressSync,constants} from 'node:zlib';
import {unpackGroup,relabel} from '../webapp/compact-pairs.mjs';
import {decodeSelection,graphOrder,encodeSelection,filterEntry} from '../webapp/compact-catalogue.mjs';
import {primitiveAction} from '../webapp/compact-primitive.mjs';
const [sample,out]=process.argv.slice(2);
const gz=b=>gzipSync(b,{level:9}).length;
const br=b=>brotliCompressSync(b,{params:{[constants.BROTLI_PARAM_QUALITY]:6}}).length;
const buf=x=>Buffer.from(JSON.stringify(x));
const size=b=>({raw:b.length,gzip:gz(b),brotli:br(b)});
const key=p=>String.fromCharCode(...p.map(v=>v+63));
const perm=s=>Array.from(s,c=>c.charCodeAt(0)-63);
const ident=n=>Array.from({length:n},(_,i)=>i);
const inv=p=>{const a=[];p.forEach((v,i)=>a[v]=i);return a;};
const comp=(a,b)=>b.map(v=>a[v]);
const lex=(a,b)=>a<b?-1:a>b?1:0;
const sortedUnique=a=>[...new Set(a)].sort(lex);
const bit=(x,i)=>(x>>BigInt(i))&1n;
const mask=S=>S.reduce((m,v)=>m|(1n<<BigInt(v)),0n);
const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>bit(m,i));
const image=(m,p)=>mask(bits(m,p.length).map(v=>p[v]));
const canonicalMask=(m,all)=>all.reduce((a,p)=>{const b=image(m,p);return b<a?b:a;},m);
const pairPos=(i,j)=>{if(i>j)[i,j]=[j,i];return j*(j-1)/2+i;};
function edge(h,i,j){
  if(i===j)return 0;
  const k=pairPos(i,j);return ((h.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6))&1;
}
function encode(n,adj){
  let h=String.fromCharCode(n+63),x=0,k=0;
  for(let j=1;j<n;j++)for(let i=0;i<j;i++){x=2*x+Number(adj(i,j));if(++k===6){h+=String.fromCharCode(63+x);x=k=0;}}
  if(k)h+=String.fromCharCode(63+(x<<(6-k)));return h;
}
function splitGens(s,n){assert.equal(s.length%n,0);return Array.from({length:s.length/n},(_,i)=>perm(s.slice(i*n,(i+1)*n)));}
function transversals(n,gs){
  // p[v] sends 0 to v. BFS closure of the vertex orbit, not all of P.
  const p=Array(n).fill(null),todo=[0];p[0]=ident(n);
  for(const u of todo)for(const g of gs){const v=g[u];if(p[v]===null){p[v]=comp(g,p[u]);todo.push(v);}}
  assert.equal(todo.length,n,'nontransitive action');return {p,order:todo};
}
function rowCodec(h,gs){
  const n=graphOrder(h),row=mask(ident(n).filter(v=>edge(h,0,v)));
  const {p}=transversals(n,gs),back=p.map(inv);
  assert.equal(encode(n,(i,j)=>bit(row,back[i][j])),h,'first-row reconstruction failed');
  return row.toString(16);
}
function decodeRow(n,hex,gs){
  const {p}=transversals(n,gs),back=p.map(inv),row=BigInt('0x'+hex);
  return encode(n,(i,j)=>bit(row,back[i][j]));
}
function dict(){
  const items=[],index=new Map();
  return {items,get(x){const k=JSON.stringify(x);if(!index.has(k)){index.set(k,items.length);items.push(x);}return index.get(k);}};
}
function close(n,gs,cap=384){
  const I=ident(n),all=[I],seen=new Set([key(I)]);
  for(const p of all)for(const g of gs){const q=comp(g,p),k=key(q);if(!seen.has(k)){seen.add(k);all.push(q);if(all.length>cap)return null;}}
  return all;
}
function orbitals(n,gs){
  const ids=new Int16Array(n*(n-1)/2).fill(-1),pairs=[];
  for(let j=1;j<n;j++)for(let i=0;i<j;i++){
    const u=pairPos(i,j);if(ids[u]>=0)continue;
    const id=pairs.length,queue=[[i,j]];ids[u]=id;
    for(const [a,b] of queue)for(const g of gs){
      const x=g[a],y=g[b],z=pairPos(x,y);
      if(ids[z]<0){ids[z]=id;queue.push([Math.min(x,y),Math.max(x,y)]);}
    }
    pairs.push(queue);
  }
  assert(pairs.length<=n-1);return {ids,pairs};
}
function orbitalMask(h,action){
  let m=0n;
  for(const [i,P] of action.pairs.entries()){
    const b=edge(h,...P[0]);assert(P.every(p=>edge(h,...p)===b),'nonconstant orbital');
    if(b)m|=1n<<BigInt(i);
  }
  assert.equal(encode(action.n,(u,v)=>bit(m,action.ids[pairPos(u,v)])),h,'orbital mask reconstruction failed');
  return m;
}
function usedOrbitals(S,action){
  const o=new Set();for(let j=1;j<S.length;j++)for(let i=0;i<j;i++)o.add(action.ids[pairPos(S[i],S[j])]);
  assert(o.size<=2,'EPPA selection uses more than two pair orbitals');return [...o].sort((a,b)=>a-b);
}
function eligible(o,m){return o.length<2||bit(m,o[0])!==bit(m,o[1]);}
function writer(){
  const a=[];return {var(x){assert(Number.isSafeInteger(x)&&x>=0);while(x>=128){a.push((x%128)|128);x=Math.floor(x/128);}a.push(x);},
    byte(x){assert(Number.isInteger(x)&&x>=0&&x<256);a.push(x);},
    mask(x,k){for(let i=0;i<k;i++){a.push(Number(x&255n));x>>=8n;}assert.equal(x,0n);},
    bytes(x){for(const v of x)a.push(v);},finish(){return Buffer.from(a);}};
}
function normalize(n,gs,actions,cache){
  const raw=gs.map(key).join('');
  if(cache.has(raw))return cache.get(raw);
  // Cheap exact action normalization: root a BFS at 0, relabel by the
  // traversal, sort normalized generators. For small groups the dictionary
  // key is the full closed action, so different generator lists can merge.
  // This is not a canonicalizer for conjugacy of arbitrary actions.
  const order=transversals(n,gs).order,back=inv(order);
  const normalized=gs.map(g=>order.map(v=>back[g[v]])).sort((a,b)=>lex(key(a),key(b)));
  const all=close(n,normalized),k=(all?'F':'G')+(all?all:normalized).map(key).sort(lex).join('');
  let action=actions.get(k);
  if(!action){
    action={n,gs:normalized,all,...orbitals(n,normalized),records:[],templates:new Map(),regular:!!all&&all.length===n};
    actions.set(k,action);
  }
  const r={order,back,action};cache.set(raw,r);return r;
}
function regularMaxima(action){
  const a=action.all,n=action.n;
  const pairs=a.filter(p=>p[0]!==0&&p.every((v,i)=>p[v]===i)).map(p=>canonicalMask(mask([0,p[0]]),a));
  return sortedUnique(pairs.length?pairs:[1n]);
}
function templatesFor(a){
  const t=[...a.templates.values()].sort((x,y)=>lex(x.mask,y.mask));
  // A candidate with two orbitals is maximal in every compatible
  // colouring in which it was observed. Only monochromatic/singleton
  // templates may need suppression by larger compatible candidates.
  const containment=t.map((x,i)=>t.flatMap((y,j)=>{
    if(i===j||x.s.length>=y.s.length||x.o.length===2)return [];
    return a.all.some(p=>(image(y.mask,p)&x.mask)===x.mask)?[j]:[];
  }));
  return {t,containment};
}
function reconstruct(a,r,T){
  if(a.regular)return regularMaxima(a);
  if(!a.all)return r.ws;
  const ok=T.t.map(x=>eligible(x.o,r.m));
  return T.t.filter((x,i)=>ok[i]&&!T.containment[i].some(j=>ok[j])).map(x=>x.mask).sort(lex);
}
function semanticStreams(actions){
  const recipes=writer(),ids=writer(),browse=writer(),listBaseline=writer();
  let regularRecords=0,smallRecords=0,largeRecords=0,templates=0,actionsWithSharing=0,checks=0;
  const blocks=[...actions.values()].sort((a,b)=>b.records.length-a.records.length);
  recipes.var(blocks.length);listBaseline.var(blocks.length);
  for(const a of blocks){
    const T=a.all?templatesFor(a):null,wsDict=dict();
    const rec=a.records.sort((a,b)=>lex(a.m,b.m)||a.ordinal-b.ordinal);
    if(rec.length>1)actionsWithSharing++;
    if(a.regular)regularRecords+=2*rec.length;
    else if(a.all)smallRecords+=2*rec.length;
    else largeRecords+=2*rec.length;
    recipes.byte(a.n);recipes.byte(a.regular?0:a.all?1:2);
    recipes.var(a.gs.length);for(const g of a.gs)recipes.bytes(g);
    recipes.var(rec.length);
    // Shared semantic witness table. Its orbitals and containment relation
    // are derived from the action + masks, not stored per graph.
    if(a.regular)recipes.var(0);
    else if(a.all){
      recipes.var(T.t.length);templates+=T.t.length;
      for(const x of T.t)recipes.mask(x.mask,Math.ceil(a.n/8));
    }else{
      for(const r of rec)r.wsId=wsDict.get(r.ws.map(x=>x.toString(16)));
      recipes.var(wsDict.items.length);
      for(const ws of wsDict.items){recipes.var(ws.length);for(const h of ws)recipes.mask(BigInt('0x'+h),Math.ceil(a.n/8));}
    }
    // A conservative separate baseline stores a list per graph,
    // even for regular actions (but uses the same normalized labels).
    listBaseline.var(rec.length);
    for(const r of rec){
      recipes.mask(r.m,Math.ceil(a.pairs.length/8));
      if(!a.all&&wsDict.items.length>1)recipes.var(r.wsId);
      ids.var(r.ordinal);
      browse.bytes(r.entryA);browse.bytes(r.entryB);
      listBaseline.var(r.ws.length);for(const x of r.ws)listBaseline.mask(x,Math.ceil(a.n/8));
      assert.deepEqual(reconstruct(a,r,T),r.ws,'shared orbital table changes a maximal orbit list');
      checks++;
    }
  }
  return {bytes:recipes.finish(),ordinals:ids.finish(),browse:browse.finish(),perGraphWitnessLists:listBaseline.finish(),
    metrics:{actions:blocks.length,actionsWithSharing,regularRecords,smallRecords,largeRecords,templates,checkedGroups:checks}};
}
async function runOrder(n,folder){
  const manifest=JSON.parse(await fs.readFile(path.join(folder,'manifest.json'),'utf8'));
  const chunks=(await fs.readdir(path.join(folder,'sample'))).sort();
  const D=[dict(),dict(),dict(),dict(),dict(),dict()],exact=[],sourceOnly=writer(),actions=new Map(),normalizations=new Map();
  let original=0,groups=0,records=0,exactChecks=0,regular=0,mu2=0,muHist={},allMaxima=0;
  let sourceLabels=0,maxMasks=0;
  const seen=new Set(),pairIds=new Set();
  for(const p of chunks){
    const packed=await fs.readFile(path.join(folder,'sample',p));original+=packed.length;
    const lines=gunzipSync(packed).toString('utf8').trimEnd().split('\n').map(JSON.parse);
    for(const [ordinal,q] of lines){
      assert(!pairIds.has(ordinal));pairIds.add(ordinal);
      const rows=unpackGroup(q);assert.equal(rows.length,2);
      const a=rows.find(r=>r.host_graph6===r.computed_from),b=rows.find(r=>r!==a);
      assert(a&&b&&a.order===n&&b.order===n&&a.status==='complete'&&b.status==='complete');
      for(const r of rows){assert(!seen.has(r.host_graph6));seen.add(r.host_graph6);}
      groups++;records+=2;
      if(q[0]===1){
        const sp=q[2],z=q.slice(),r=sp.slice(),gs=splitGens(sp[5],n);
        r[1]=rowCodec(sp[1],gs);r[5]=D[0].get(sp[5]);r[13]=D[1].get(sp[13]);
        z[2]=r;z[3]=D[2].get(q[3]);z[4]=D[3].get(q[4]);z[5]=D[4].get(q[5]);z[6]=D[5].get(q[6]);
        exact.push([ordinal,z]);
        const u=z.slice(),v=r.slice();
        v[5]=D[0].items[r[5]];v[1]=decodeRow(n,r[1],splitGens(v[5],n));v[13]=D[1].items[r[13]];
        u[2]=v;for(let i=3;i<=6;i++)u[i]=D[i-1].items[z[i]];
        assert.deepEqual(u,q,'exact dictionary reconstruction changed pair');
        assert.equal(JSON.stringify(unpackGroup(u)),JSON.stringify(rows));exactChecks++;
      }else exact.push([ordinal,q]);
      const {action,order,back}=normalize(n,a.generators,actions,normalizations);
      const h=relabel(a.host_graph6,order),m=orbitalMask(h,action);
      const raw=a.witnesses.map(w=>mask(w.selected_vertices.map(v=>back[v])));
      const ws=(action.all?raw.map(v=>canonicalMask(v,action.all)):raw).sort(lex);
      assert.equal(new Set(ws).size,ws.length,'duplicate selection orbit');
      if(action.regular){assert.deepEqual(ws,regularMaxima(action));regular+=2;}
      const mu=Math.max(...a.witnesses.map(w=>w.selected_vertices.length));muHist[mu]=(muHist[mu]||0)+2;allMaxima+=ws.length;
      if(mu<=2)mu2+=2;
      // Model-free alternative: with the immutable source and a native
      // full-group computation, mu<=2 implies all maxima are reconstructible
      // solely from swappable unordered-pair orbitals. Encode a tag only.
      if(mu<=2)sourceOnly.var(0);
      else{sourceOnly.var(a.witnesses.length);for(const w of a.witnesses)sourceOnly.mask(mask(w.selected_vertices),Math.ceil(n/8));}
      const facts={connected:a.connected,coconnected:b.connected,primitive:primitiveAction(n,a.generators),homogeneous:mu===n};
      const entryA=filterEntry(a,facts,['unknown']),entryB=filterEntry(b,{...facts,connected:b.connected,coconnected:a.connected},['unknown']);
      action.records.push({m,ws,ordinal,entryA,entryB});
      if(action.all)for(const v of ws){
        const S=bits(v,n),o=usedOrbitals(S,action);
        assert(eligible(o,m),'incompatible orbital colouring');
        action.templates.set(v.toString(),{mask:v,s:S,o});
      }
    }
  }
  const exactBytes=buf({dicts:D.map(x=>x.items),rows:exact});
  const sem=semanticStreams(actions),withOrdinals=Buffer.concat([sem.bytes,sem.ordinals]),withBrowse=Buffer.concat([withOrdinals,sem.browse]);
  const result={order:n,sampleGroups:groups,sampleGraphs:records,totalSourceGraphs:manifest.records,originalPackedBytes:original,
    exactDictionary:size(exactBytes),exactChecks,semanticRecipes:size(sem.bytes),semanticWithSourceOrdinals:size(withOrdinals),
    semanticWithSourceOrdinalsAndBrowse:size(withBrowse),sourceOrdinalStream:size(sem.ordinals),browseIndex:size(sem.browse),
    perGraphWitnessLists:size(sem.perGraphWitnessLists),sourceDependentWitnessOnly:size(sourceOnly.finish()),
    ...sem.metrics,regularRecords:regular,muAtMost2:mu2,maximumHistogram:muHist,maximalOrbits:allMaxima,
    dictionaryItems:D.map(x=>x.items.length),distinctRawActions:normalizations.size,
    notes:['Semantic codec retains graph and full group up to relabelling; old exact graph6 lookup and exact source-label restoration require additional machinery.',
      'Source-dependent stream assumes the source graph and full automorphism computation are available; it is not a self-contained browser archive.',
      'No isomorphism enumeration of the whole graph census or compression claim for uncomputed orders.']};
  console.log('ORBITAL_PILOT',JSON.stringify(result));return result;
}
const results=[];
for(const folder of (await fs.readdir(sample)).sort())if(/^order\d+$/.test(folder))results.push(await runOrder(Number(folder.slice(5)),path.join(sample,folder)));
assert(results.length>0);
await fs.mkdir(out,{recursive:true});
await fs.writeFile(path.join(out,'report.json'),JSON.stringify({schema:'eppa-orbital-compression-pilot-v1',results},null,2)+'\n');
