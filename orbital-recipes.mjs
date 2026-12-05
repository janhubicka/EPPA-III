// Experimental semantic archive. Everything is in common action coordinates.
// A graph and its complement share the full action and maximal EPPA orbits.
// Original labelled source records are NOT overwritten by this format.
import {decode,encode,imageMask,fromMask,mask,count,validGenerator} from './core.mjs';
import {primitiveAction} from './compact-primitive.mjs';
export const require=(ok,msg)=>{if(!ok)throw Error(msg);};
export const lex=(a,b)=>a<b?-1:a>b?1:0;
export const identity=n=>Array.from({length:n},(_,i)=>i);
export const inverse=p=>{const a=[];p.forEach((v,i)=>a[v]=i);return a;};
export const compose=(a,b)=>b.map(v=>a[v]);
export const permutationKey=p=>String.fromCharCode(...p.map(v=>v+63));
export const pairPos=(i,j)=>{if(i>j)[i,j]=[j,i];return j*(j-1)/2+i;};
export const bit=(m,i)=>Boolean((m>>BigInt(i))&1n);
export const sortedUnique=a=>[...new Set(a)].sort(lex);
export const permutation=(p,n)=>Array.isArray(p)&&p.length===n&&new Set(p).size===n&&p.every(v=>Number.isInteger(v)&&v>=0&&v<n);
export function transversals(n,gs){
  const p=Array(n).fill(null),todo=[0];p[0]=identity(n);
  for(const u of todo)for(const g of gs){
    const v=g[u];if(p[v]===null){p[v]=compose(g,p[u]);todo.push(v);}
  }
  require(todo.length===n,'Nontransitive action');return {p,order:todo};
}
export function closeAction(n,gs,cap=384){
  const I=identity(n),all=[I],seen=new Set([permutationKey(I)]);
  for(const p of all)for(const g of gs){
    const q=compose(g,p),k=permutationKey(q);
    if(!seen.has(k)){seen.add(k);all.push(q);if(all.length>cap)return null;}
  }
  return all;
}
export function orbitals(n,gs){
  require(Number.isInteger(n)&&n>=2&&n<=62&&gs.length>0&&gs.every(g=>permutation(g,n)),'Invalid action');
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
  require(pairs.length<=n-1&&pairs.every(P=>(2*P.length)%n===0),'Invalid orbital partition');
  return {ids,pairs,key:permutationKey([...ids])};
}
export function transportPartition(ids,order){
  const n=order.length,out=[],names=new Map();
  for(let j=1;j<n;j++)for(let i=0;i<j;i++){
    const c=ids[pairPos(order[i],order[j])];
    if(!names.has(c))names.set(c,names.size);out.push(names.get(c));
  }
  return permutationKey(out);
}
function graphEdge(h,i,j){
  if(i===j)return 0;
  const k=pairPos(i,j);
  return ((h.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6))&1;
}
// This is the fast inner loop of the encoder. No BigInt shift per pair:
// prepare a bit mask for the selected orbitals once, then build each graph6 byte.
export function graphFromMask(a,m,complement=false){
  require(m>=0n&&m<(1n<<BigInt(a.pairs.length)),'Invalid orbital mask');
  const on=Array.from({length:a.pairs.length},(_,i)=>Number(bit(m,i)!==complement));
  let out=String.fromCharCode(a.n+63),x=0,k=0;
  for(const i of a.ids){x=x*2+on[i];if(++k===6){out+=String.fromCharCode(63+x);x=k=0;}}
  if(k)out+=String.fromCharCode(63+(x<<(6-k)));return out;
}
export function graphMask(a,h,order){
  require(h.charCodeAt(0)-63===a.n&&h.length===1+Math.ceil(a.ids.length/6),'Invalid original graph6');
  // order maps new coordinates to original coordinates. Check ALL edges,
  // not just one representative per orbital.
  const on=a.pairs.map(P=>graphEdge(h,order[P[0][0]],order[P[0][1]]));
  let k=0;
  for(let j=1;j<a.n;j++)for(let i=0;i<j;i++,k++){
    require(graphEdge(h,order[i],order[j])===on[a.ids[k]],'Graph is not constant on action orbitals');
  }
  return on.reduce((m,b,i)=>b?m|(1n<<BigInt(i)):m,0n);
}
export function usedOrbitals(S,a){
  const v=fromMask(S,a.n),o=new Set();
  for(let j=1;j<v.length;j++)for(let i=0;i<j;i++)o.add(a.ids[pairPos(v[i],v[j])]);
  require(o.size<=2,'EPPA selection uses more than two orbitals');return [...o].sort((a,b)=>a-b);
}
export function eligible(o,m){return o.length<2||bit(m,o[0])!==bit(m,o[1]);}
export function createAction(n,gs,mode=null){
  transversals(n,gs);
  const a={n,gs,...orbitals(n,gs)};
  a.all=closeAction(n,gs);a.mode=mode??(a.all?.length===n?0:a.all?1:2);
  require([0,1,2].includes(a.mode)&&(!a.mode?a.all?.length===n:a.mode===1?!!a.all:true),'Invalid action mode');
  if(a.mode===2)a.all=null;
  a.cache=new Map();a.primitive=primitiveAction(n,gs);
  return a;
}
export function canonicalSelection(a,S){
  if(!a.all)return S;
  const old=a.cache.get(S);if(old!==undefined)return old;
  const images=a.all.map(g=>imageMask(S,g)),min=images.reduce((x,y)=>x<y?x:y,S);
  // Bound memory for exceptional actions; the cached entries are purely an
  // optimization, never part of correctness.
  if(a.cache.size>100000)a.cache.clear();
  for(const x of images)a.cache.set(x,min);
  return min;
}
export function regularMaxima(a){
  require(a.mode===0&&a.all.length===a.n,'Not a regular full action');
  const pairs=a.all.filter(g=>g[0]!==0&&g.every((v,i)=>g[v]===i)).map(g=>canonicalSelection(a,mask([0,g[0]])));
  return sortedUnique(pairs.length?pairs:[1n]);
}
export function prepareTemplates(a,masks){
  require(a.mode===1,'Not a template action');
  const t=masks.map(S=>({S,o:usedOrbitals(S,a),k:count(S)}));
  // A two-orbital template maximal in any separating colouring cannot
  // become a proper subset of a larger successful selection in another.
  // Single-orbital templates need only consider supersets that use their
  // orbital (and singleton templates need only know any larger exists).
  const blockers=t.map((x,i)=>{
    if(x.o.length===2)return [];
    return t.flatMap((y,j)=>{
      if(x.k>=y.k||x.o.some(o=>!y.o.includes(o)))return [];
      return a.all.some(g=>(imageMask(y.S,g)&x.S)===x.S)?[j]:[];
    });
  });
  return {t,blockers};
}
export function witnesses(a,m,wsId=0){
  if(a.mode===0)return a.regular??(a.regular=regularMaxima(a));
  if(a.mode===2){require(a.lists?.[wsId],'Bad exact-list index');return a.lists[wsId];}
  const T=a.prepared??(a.prepared=prepareTemplates(a,a.templates));
  const ok=T.t.map(x=>eligible(x.o,m));
  return T.t.filter((_,i)=>ok[i]&&!T.blockers[i].some(j=>ok[j])).map(x=>x.S).sort(lex);
}
export function factsFor(a,m,ws){
  // Connectivity is determined by the union of selected orbitals. Use a
  // small DSU, not a decoded adjacency matrix. Complement has its own test.
  const connected=c=>{
    const p=identity(a.n);let components=a.n;
    const root=x=>{while(p[x]!==x){p[x]=p[p[x]];x=p[x];}return x;};
    for(let i=0;i<a.pairs.length;i++)if(bit(m,i)!==c)for(const [u,v] of a.pairs[i]){
      const x=root(u),y=root(v);if(x!==y){p[x]=y;if(--components===1)return true;}
    }
    return components===1;
  };
  const max=ws.reduce((k,S)=>Math.max(k,count(S)),0);
  require(max>=1&&max<=a.n,'No maximal witness');
  const deg=a.pairs.reduce((d,P,i)=>d+(bit(m,i)?2*P.length/a.n:0),0);
  require(Number.isInteger(deg)&&deg>=0&&deg<a.n,'Invalid valency');
  const co=connected(true),cn=connected(false),flags=1|(a.primitive?8:0)|(max===a.n?16:0);
  return Uint8Array.of(max,1,flags|(cn?2:0)|(co?4:0),128,deg,max,1,flags|(co?2:0)|(cn?4:0),128,a.n-1-deg);
}
export function record(a,m,ws,complement=false){
  const host=graphFromMask(a,m,complement),A=decode(host),f=factsFor(a,m,ws),off=complement?5:0;
  return {host_graph6:host,order:a.n,edges:f[off+4]*a.n/2,generators:a.gs,connected:!!(f[off+2]&2),
    complement_graph6:graphFromMask(a,m,!complement),minimum_vertices:1,status:'complete',
    witnesses:ws.map(S=>{const v=fromMask(S,a.n);return {selected_vertices:v,subgraph_graph6:encode(v.map(i=>v.map(j=>A[i][j])))};})};
}
// Versioned binary encoding. The reader needs no native libraries for
// graph or maximal-witness reconstruction. All integer fields are bounded.
export class Writer{
  constructor(){this.a=[];}
  byte(x){require(Number.isInteger(x)&&x>=0&&x<256,'Invalid byte');this.a.push(x);}
  var(x){require(Number.isSafeInteger(x)&&x>=0,'Invalid integer');while(x>=128){this.byte(x%128+128);x=Math.floor(x/128);}this.byte(x);}
  mask(m,k){require(m>=0n,'Negative mask');for(let i=0;i<k;i++){this.byte(Number(m&255n));m>>=8n;}require(!m,'Mask overflow');}
  bytes(a){for(const x of a)this.byte(x);}
  finish(){return Uint8Array.from(this.a);}
}
export class Reader{
  constructor(a){this.a=a;this.i=0;}
  byte(){require(this.i<this.a.length,'Truncated recipe');return this.a[this.i++];}
  var(){let x=0,b=1;for(let i=0;i<8;i++){const c=this.byte();x+=(c&127)*b;require(Number.isSafeInteger(x),'Integer overflow');if(c<128)return x;b*=128;}throw Error('Invalid varint');}
  mask(k){let m=0n;for(let j=0;j<k;j++)m|=BigInt(this.byte())<<BigInt(8*j);return m;}
  end(){require(this.i===this.a.length,'Trailing recipe bytes');}
}
export function encodeActions(actions){
  const w=new Writer();w.bytes([69,80,65,49]);w.var(actions.length);
  for(const a of actions){
    w.byte(a.n);w.byte(a.mode);w.var(a.gs.length);for(const g of a.gs)w.bytes(g);
    const k=Math.ceil(a.n/8);
    if(a.mode===1){w.var(a.templates.length);for(const S of a.templates)w.mask(S,k);}
    else if(a.mode===2){w.var(a.lists.length);for(const ws of a.lists){w.var(ws.length);for(const S of ws)w.mask(S,k);}}
  }
  return w.finish();
}
export function decodeActions(bytes){
  const r=new Reader(bytes);require([69,80,65,49].every(x=>r.byte()===x),'Action dictionary version');
  const nActions=r.var();require(nActions<=1000000,'Action dictionary too large');const out=[];
  for(let i=0;i<nActions;i++){
    const n=r.byte(),mode=r.byte(),ng=r.var();require(n>=2&&n<=62&&ng>=1&&ng<=1000,'Invalid action header');
    const gs=Array.from({length:ng},()=>Array.from({length:n},()=>r.byte()));
    const a=createAction(n,gs,mode),k=Math.ceil(n/8),valid=S=>S>0n&&S<(1n<<BigInt(n));
    const list=()=>{const l=r.var();require(l>0&&l<=1000000,'Invalid witness count');const ws=Array.from({length:l},()=>r.mask(k));require(ws.every(valid)&&new Set(ws).size===ws.length,'Bad witness mask list');return ws;};
    if(mode===1)a.templates=list();
    else if(mode===2){const l=r.var();require(l>0&&l<=1000000,'Invalid list dictionary');a.lists=Array.from({length:l},list);}
    out.push(a);
  }
  r.end();return out;
}
export function encodeBlock(a,records){
  const w=new Writer();w.var(records.length);let prev=0n;const width=Math.ceil(a.pairs.length/8);
  // For this pilot use fixed-width sorted masks. A separate delta stream
  // measures the potential benefit of succinct sorted-set coding.
  for(const r of records){require(r.m>=prev,'Unsorted masks');w.mask(r.m,width);if(a.mode===2&&a.lists.length>1)w.var(r.wsId);prev=r.m;}
  return w.finish();
}
export function decodeBlock(a,bytes){
  const r=new Reader(bytes),n=r.var();require(n>0&&n<=4096,'Invalid recipe block count');
  const out=[],k=Math.ceil(a.pairs.length/8),limit=1n<<BigInt(a.pairs.length);
  for(let i=0;i<n;i++){
    const m=r.mask(k),wsId=a.mode===2&&a.lists.length>1?r.var():0;
    require(m<limit&&(!i||m>out[i-1].m)&&(a.mode!==2||wsId<a.lists.length),'Invalid or duplicate orbital mask');
    out.push({m,wsId});
  }
  r.end();return out;
}
