// Lossless complementary-pair codec shared by the archive and web reader.
// The structural representation is used ONLY when the full original JSON
// (including label order and generators) reconstructs exactly.
import {packRecord,unpackRecord,graphOrder,encodeSelection,decodeSelection} from './compact-catalogue.mjs';
function require(ok,message){if(!ok)throw Error(message);}
const ident=n=>Array.from({length:n},(_,i)=>i);
function validPerm(p,n){return Array.isArray(p)&&p.length===n&&p.every(v=>Number.isInteger(v)&&v>=0&&v<n)&&new Set(p).size===n;}
function permString(p,n){require(validPerm(p,n),'Invalid permutation');return p.every((v,i)=>v===i)?null:String.fromCharCode(...p.map(v=>v+63));}
function readPerm(s,n){const p=s===null?ident(n):Array.from(s,x=>x.charCodeAt(0)-63);require(validPerm(p,n),'Invalid packed permutation');return p;}
function inverse(p){const q=[];p.forEach((v,i)=>q[v]=i);return q;}
function relabel(h,p,comp=false){
  const n=graphOrder(h);require(validPerm(p,n),'Invalid graph relabelling');
  let out=h[0],bits=0,v=0;
  for(let j=1;j<n;j++)for(let i=0;i<j;i++){
    const a=Math.min(p[i],p[j]),b=Math.max(p[i],p[j]),k=b*(b-1)/2+a;
    const e=(h.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1;
    v=2*v+(e^Number(comp));
    if(++bits===6){out+=String.fromCharCode(63+v);bits=v=0;}
  }
  if(bits)out+=String.fromCharCode(63+(v<<(6-bits)));
  return out;
}
function checkPair(rows){
  require(Array.isArray(rows)&&rows.length===2,'Expected a complementary pair');
  const [a,b]=rows,n=a.order;
  require(a.order===b.order&&a.host_graph6!==b.host_graph6&&
    a.complement_graph6===b.host_graph6&&b.complement_graph6===a.host_graph6&&
    a.computed_from===b.computed_from&&rows.some(r=>r.host_graph6===a.computed_from)&&
    a.edges+b.edges===n*(n-1)/2,'Invalid complementary pair');
  return n;
}
function selectionOrder(a,b){if(a.length!==b.length)return b.length-a.length;for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
function transportedMasks(ws,P,n){
  return ws.map(s=>decodeSelection(s,n).map(v=>P[v]).sort((a,b)=>a-b)).sort(selectionOrder).map(S=>encodeSelection(S,n));
}
function unpackPair(p){
  require(Array.isArray(p),'Invalid pair payload');
  if(p[0]===0){require(p.length===3,'Invalid compact fallback');return [unpackRecord(p[1]),unpackRecord(p[2])];}
  if(p[0]===2){require(p.length===2,'Invalid raw fallback');return p[1];}
  require(p[0]===1&&p.length===8,'Unknown pair format');
  const [,reversed,sparse,pa,pmap,pb,denseGens,denseConnected]=p;
  require(typeof reversed==='boolean'&&Array.isArray(sparse)&&sparse[0]===1&&sparse.length===14,'Bad sparse record');
  const h=sparse[1],n=graphOrder(h),P=readPerm(pmap,n),d=relabel(h,inverse(P),true);
  const a=sparse.slice();a[2]=relabel(h,readPerm(pa,n));a[7]=d;
  const b=[1,d,relabel(d,readPerm(pb,n)),n,n*(n-1)/2-a[4],denseGens,denseConnected,h,a[8],1,true,a[11],a[12],transportedMasks(a[13],P,n)];
  const rows=[unpackRecord(a),unpackRecord(b)];checkPair(rows);
  return reversed?rows.reverse():rows;
}
function packPair(rows,indexed=null){
  const n=checkPair(rows),original=JSON.stringify(rows),rev=rows[0].host_graph6!==rows[0].computed_from;
  const [a,b]=rev?[rows[1],rows[0]]:rows;
  const packed=rows.map(packRecord);
  if(indexed){
    const aa=indexed.find(x=>x.graph6===a.host_graph6),bb=indexed.find(x=>x.graph6===b.host_graph6);
    const sa=packRecord(a),sb=packRecord(b);
    if(aa&&bb&&sa[0]===1&&sb[0]===1&&sa[13].every(x=>typeof x==='string')&&
      a.status==='complete'&&b.status==='complete'&&aa.canonical===bb.complement_canonical&&
      aa.complement_canonical===bb.canonical&&validPerm(aa.lab,n)&&validPerm(bb.lab,n)&&validPerm(bb.complement_lab,n)){
      const P=Array(n);aa.lab.forEach((v,i)=>P[v]=bb.complement_lab[i]);
      // Remove the stored canonical and complementary graph6 strings.
      // Both are reconstructed from checked permutations.
      const sparse=sa.slice();sparse[2]=0;sparse[7]=null;
      const candidate=[1,rev,sparse,permString(aa.lab,n),permString(P,n),permString(bb.lab,n),sb[5],b.connected];
      if(JSON.stringify(unpackPair(candidate))===original)return candidate;
    }
  }
  const fallback=[0,...packed];
  if(JSON.stringify(unpackPair(fallback))===original)return fallback;
  return [2,rows]; // preserve field order and uncommon record shapes verbatim
}
export {checkPair,packPair,unpackPair,relabel};
