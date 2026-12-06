// Complete primitive-host exclusion for FJY?? through order 223.
// node scripts/seven-primitive-to223.mjs gps1.g gps2.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const r1=fs.readFileSync(process.argv[2]),r2=fs.readFileSync(process.argv[3]);
assert.equal(crypto.createHash('sha256').update(r1).digest('hex'),'4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
assert.equal(crypto.createHash('sha1').update('blob '+r2.length+'\0').update(r2).digest('hex'),"7468801737e5c9af753df10342160d11adcc733b");
const source=r1.toString()+'\n'+r2.toString();
const rows=n=>source.match(new RegExp("PRIMGRP\\["+n+"\\]:=\\[([\\s\\S]*?)\\n\\];"))[1].trim().split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/,$/,""));
const V=[0,1,2,3,4,5,6];
const id=n=>Array.from({length:n},(_,i)=>i);
function comb(a,k){if(!k)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(z=>[x,...z]))}
function tuples(a,k){if(!k)return [[]];return a.flatMap((x,i)=>tuples(a.filter((_,j)=>j!==i),k-1).map(z=>[x,...z]))}
function decode(code){
 let n=code.charCodeAt(0)-63,A=id(n).map(()=>id(n).map(()=>0)),k=0;
 for(let j=1;j<n;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 return A;
}
function target(code){
 let A=decode(code);
 // The isolated vertex is number 6.  Its complementary orbital
 // neighborhood witnesses the remaining six-vertex graph.
 assert(A[6].every(x=>x===0));
 const [s,c,p,b]=code==='F~a??'?['E}o?',1,[5,2,3,4,0,1],40]:['EJY?',0,[0,1,2,3,4,5],56];
 const D=decode(s);
 for(let i=0;i<6;i++)for(let j=0;j<i;j++)assert.equal(A[i][j],D[p[i]][p[j]]^c);
 let order=V.slice().sort((a,b)=>A[b].reduce((x,y)=>x+y)-A[a].reduce((x,y)=>x+y)),T=order.map(i=>order.map(j=>A[i][j]));
 let ids=new Map(),types=[];
 for(let m=1;m<128;m++){
  let U=V.filter(i=>m>>i&1),best=Infinity;
  for(let p of tuples(U,U.length)){
   let z=0,k=0;for(let j=1;j<p.length;j++)for(let i=0;i<j;i++,k++)z|=T[p[i]][p[j]]<<k;
   best=Math.min(best,z);
  }
  let key=U.length+":"+best;if(!ids.has(key))ids.set(key,ids.size);types[m]=ids.get(key);
 }
 const deg=Math.max(...A.map(a=>a.reduce((x,y)=>x+y))),ndeg=b;
 return {code,order,T,types,nt:ids.size,deg,ndeg};
}
const ts=['FJY??'].map(target);
assert.deepEqual(ts.map(t=>[t.deg,t.ndeg]),[[3,56]]);
function split(s){
 let out=[],at=0,d=0,q=false;
 for(let i=0;i<s.length;i++){
  let c=s[i];if(c==='"')q=!q;if(q)continue;
  if(c==='['||c==='(')d++;else if(c===']'||c===')')d--;
  else if(c===','&&!d){out.push(s.slice(at,i).trim());at=i+1}
 }
 assert(!d&&!q);return out.concat(s.slice(at).trim());
}
function perm(s,n){
 let p=id(n);
 for(let c of s.matchAll(/\(([^()]*)\)/g)){
  if(!c[1])continue;
  let a=c[1].split(",").map(x=>+x-1);a.forEach((v,i)=>p[v]=a[(i+1)%a.length]);
 }
 assert(new Set(p).size===n&&p.every(x=>x>=0&&x<n));return p;
}
function gens(n,line){
 let f=split(line.slice(1,-1)),g=f[8];
 if(f[0]==='"sets"'){
  let [,args,k]=JSON.parse(line),m,ps;
  if(args[0]==='Alt'||args[0]==='Sym'){
   m=args[1];ps=id(m-2).map(i=>perm('(1,2,'+(i+3)+')',m));
   if(args[0]==='Sym')ps.push(perm('(1,2)',m));
  }else{
   let q=args[2];assert(args[1]===2&&[11,13,16,17,19].includes(q));m=q+1;
   if(q===16){
    function mul(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&16)a^=19}return c}
    let inverse=a=>id(16).find(b=>mul(a,b)===1);
    ps=[1,2,4,8].map(a=>id(m).map(x=>x===q?q:x^a));
    ps.push(id(m).map(x=>x===0?q:x===q?0:inverse(x)));
    if(args[0]==='PGammaL')ps.push(id(m).map(x=>x===q?q:mul(x,x)));else assert.equal(args[0],'PSL');
   }else{
   let inv=a=>id(q).find(b=>a*b%q===1);
   ps=[id(m).map(x=>x===q?q:(x+1)%q),id(m).map(x=>x===0?q:x===q?0:(q-inv(x))%q)];
   if(args[0]==='PGL'){
    let a=id(q).find(x=>x&&new Set(id(q-1).map(j=>{let y=1;while(j--)y=y*x%q;return y})).size===q-1);
    assert(a);ps.push(id(m).map(x=>x===q?q:a*x%q));
   }else assert.equal(args[0],'PSL');
   }
  }
  let X=comb(id(m),k),ix=new Map(X.map((p,i)=>[p.join(","),i]));assert.equal(X.length,n);
  return ps.map(g=>X.map(x=>ix.get(x.map(i=>g[i]).sort((a,b)=>a-b).join(","))));
 }
 if(f[0]==='"subspaces"'){
  let [,args,k]=JSON.parse(line),[name,d,q]=args;assert(k===2&&[2,3].includes(q));
  const mod=x=>(x%q+q)%q,vec=id(q**d).map(x=>id(d).map(i=>Math.floor(x/q**i)%q)),norm=v=>{let a=v.find(Boolean);assert(a);let inv=id(q).find(b=>mod(a*b)===1);return v.map(x=>mod(inv*x))};
  let X=[...new Map(vec.slice(1).map(v=>{let u=norm(v);return [u.join(','),u]})).values()],ix=new Map(X.map((v,i)=>[v.join(','),i]));
  let lines=new Map();
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
    let L=[j,...id(q).map(a=>ix.get(norm(X[i].map((x,k)=>mod(x+a*X[j][k]))).join(',')))].sort((a,b)=>a-b);
    assert.equal(new Set(L).size,q+1);lines.set(L.join(','),L);
  }
  let Y=[...lines.values()],iy=new Map(Y.map((v,i)=>[v.join(','),i]));assert.equal(Y.length,n);
  let G=[];
  function append(fun){let p=X.map(v=>ix.get(norm(fun(v.slice())).join(',')));G.push(Y.map(L=>iy.get(L.map(i=>p[i]).sort((a,b)=>a-b).join(','))))}
  for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(i!==j)append(v=>{v[i]=mod(v[i]+v[j]);return v});
  if(name==='PGL'&&q===3)append(v=>{v[0]=mod(2*v[0]);return v});else assert.equal(name,'PSL');
  return G;
 }
 if(g.startsWith('Z(2)^0*')){
  assert([64,128].includes(n));
  let M=JSON.parse(g.split('*')[1]),d=Math.log2(n);
  assert(M.every(B=>B.length===d&&B.every(r=>r.length===d)));
  let G=id(d).map(i=>id(n).map(x=>x^(1<<i)));
  // GAP convention: row vectors multiply the matrices on the right.
  for(let B of M)G.push(id(n).map(x=>id(d).reduce((v,j)=>v|(id(d).reduce((a,i)=>a^((x>>i&1)*B[i][j]),0)<<j),0)));
  return G;
 }
 if(g.startsWith('["4c"')){
  let [_,els]=split(g.slice(1,-1)),d=split(split(els.slice(1,-1))[0].slice(1,-1)).length-1,m=Math.round(n**(1/d));
  assert.equal(m**d,n);
  return split(els.slice(1,-1)).map(el=>{
   let f=split(el.slice(1,-1));assert.equal(f.length,d+1);
   let ps=f.slice(0,d).map(s=>perm(s,m)),sigma=perm(f[d],d);
   return id(n).map(x=>{let y=0;for(let i=0;i<d;i++)y+=ps[i][Math.floor(x/m**i)%m]*m**sigma[i];return y});
  });
 }
 assert(g.startsWith('[('),g);
 return split(g.slice(1,-1)).map(s=>perm(s,n));
}
function pop(x){
 let c=0;
 while(x){
  let a=Number(x&0xffffffffn)>>>0;a=a-((a>>>1)&0x55555555);a=(a&0x33333333)+((a>>>2)&0x33333333);
  c+=(((a+(a>>>4))&0x0f0f0f0f)*0x01010101)>>>24;x>>=32n;
 }
 return c;
}
function orbs(n,G){
 assert(G.every(g=>g.length===n&&new Set(g).size===n&&g.every(x=>Number.isInteger(x)&&x>=0&&x<n)));
 let a=new Int16Array(n*n).fill(-1),o=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  let v=i*n+j;if(a[v]>=0)continue;
  let q=[v],k=o.length;a[v]=k;
  for(let v of q){let x=Math.floor(v/n),y=v%n;for(let g of G){let w=g[x]*n+g[y];if(a[w]<0){a[w]=k;q.push(w)}}}
  let A=Array(n).fill(0n);for(let v of q)A[Math.floor(v/n)]|=1n<<BigInt(v%n);
  o.push({A,d:q.length/n,pair:a[j*n+i]===k,diag:i===j});
 }
 assert(o.every(x=>Number.isInteger(x.d)&&x.A.every(a=>pop(a)===x.d)));
 assert.equal(o.filter(o=>o.diag).length,1);
 for(let o1 of o.filter(o=>o.pair))
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)assert.equal(o1.A[i]>>BigInt(j)&1n,o1.A[j]>>BigInt(i)&1n);
 return o;
}
function screen(A,B,t){
 let n=A.length,full=(1n<<BigInt(n))-1n,chosen=[],counts=new Int16Array(t.nt*2).fill(-1),
     inter=[Array(128).fill(0n),Array(128).fill(0n)];
 inter[0][0]=inter[1][0]=full;
 let nodes=0,hit=null,capped=false;
 function dfs(d,used){
  nodes++;assert(d<7,JSON.stringify({code:t.code,chosen}));
  let cand=full^used;for(let i=0;i<d;i++)cand&=t.T[i][d]?A[chosen[i]]:B[chosen[i]];
  // Fix one representative ordered pair by orbital transitivity.
  if(d===0)cand&=1n;if(d===1)cand&=cand&-cand;
  while(cand){
   let bit=cand&-cand;cand^=bit;let v=bit.toString(2).length-1,changed=[],ok=true,a=1<<d;
   for(let q=0;q<2&&ok;q++)for(let m=a;m<2*a;m++){
    inter[q][m]=inter[q][m^a]&(q?B[v]:A[v]);
    let c=pop(inter[q][m]),i=t.types[m]+q*t.nt;
    if(counts[i]<0){counts[i]=c;changed.push(i)}else if(counts[i]!==c){ok=false;break}
   }
   if(ok){chosen.push(v);if(dfs(d+1,used|bit))return true;chosen.pop()}
   for(let i of changed)counts[i]=-1;
  }
 }
 dfs(0,0n);return {nodes,hit,capped};
}

let checked=0,skip={},tests=0,nodes=0,seen=new Set(),total=0,byTarget={},hits=[],caps=[],fails=[];
for(let n=60;n<=223;n++)for(let [i,line] of rows(n).entries()){
 total++;let type=line.startsWith('["')?JSON.parse(line)[0]:line.match(/^\[\d+,\d+,\d+,"([^"]+)"/)?.[1];
 if(['Alt','Sym','Prime','PSL','PGL','PSigmaL','PGammaL'].includes(type)||(type==='1'&&n!==128&&n!==64)){
  if(type==='1')assert(n%2===1&&line.includes('^0*'));skip[type]=(skip[type]||0)+1;continue;
 }
 try{
 let G=gens(n,line),O=orbs(n,G);checked++;
 if(!line.startsWith('["')){
  let exp=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
  assert.deepEqual(O.filter(o=>!o.diag).map(o=>o.d).sort((a,b)=>a-b),exp);
 }
 let sym=O.filter(o=>o.pair&&!o.diag);
 for(let [e,A] of sym.entries())for(let [f,B] of sym.entries())if(e!==f)for(let t of ts){
  if(A.d<t.deg||B.d<t.ndeg)continue;
  const key=t.code+':'+A.A.join(',')+':'+B.A.join(',');if(seen.has(key))continue;seen.add(key);
  let r=screen(A.A,B.A,t);tests++;nodes+=r.nodes;
  if(!byTarget[t.code])byTarget[t.code]=[0,0];byTarget[t.code][0]++;byTarget[t.code][1]+=r.nodes;
  if(r.hit)hits.push({n,entry:i+1,e,f,ed:A.d,fd:B.d,code:t.code,hit:r.hit});
  if(r.capped)caps.push({n,entry:i+1,e,f,ed:A.d,fd:B.d,code:t.code});
 }
 }catch(e){fails.push([n,i+1,type,String(e)])}
}
assert.deepEqual({total,checked,skip,tests,nodes,byTarget,hits,caps,fails},{"total":1370,"checked":353,"skip":{"1":294,"PSL":55,"PGL":36,"Alt":164,"Sym":164,"Prime":290,"PGammaL":9,"PSigmaL":5},"tests":129,"nodes":230689,"byTarget":{"FJY??":[129,230689]},"hits":[],"caps":[],"fails":[]});
console.log({total,checked,skip,tests,nodes,byTarget,hits,caps,fails});
console.log('Complete primitive exclusion for FJY??, no capped search.');
