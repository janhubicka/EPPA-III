// Exact primitive-host exclusion below 128 for the two hard targets.
// node scripts/seven-primitive-below128.mjs /path/to/gps1.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
 '4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
const source=raw.toString();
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
const ts=['F~a??','FJY??'].map(target);
assert.deepEqual(ts.map(t=>[t.deg,t.ndeg]),[[5,40],[3,56]]);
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
   let q=args[2];assert(args[1]===2&&[11,13].includes(q));m=q+1;
   let inv=a=>id(q).find(b=>a*b%q===1);
   ps=[id(m).map(x=>x===q?q:(x+1)%q),id(m).map(x=>x===0?q:x===q?0:(q-inv(x))%q)];
   if(args[0]==='PGL'){
    let a=id(q).find(x=>x&&new Set(id(q-1).map(j=>{let y=1;while(j--)y=y*x%q;return y})).size===q-1);
    assert(a);ps.push(id(m).map(x=>x===q?q:a*x%q));
   }else assert.equal(args[0],'PSL');
  }
  let X=comb(id(m),k),ix=new Map(X.map((p,i)=>[p.join(","),i]));assert.equal(X.length,n);
  return ps.map(g=>X.map(x=>ix.get(x.map(i=>g[i]).sort((a,b)=>a-b).join(","))));
 }
 if(g.startsWith('Z(2)^0*')){
  assert.equal(n,64);
  let M=JSON.parse(g.split('*')[1]),d=6;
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
 let nodes=0;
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
   if(ok){chosen.push(v);dfs(d+1,used|bit);chosen.pop()}
   for(let i of changed)counts[i]=-1;
  }
 }
 dfs(0,0n);return nodes;
}
let checked=0,skip={},tests=0,nodes=0,seen=new Set(),total=0,byTarget={};
for(let n=46;n<=127;n++)for(let [i,line] of rows(n).entries()){
 total++;
 let type=line.startsWith('["')?JSON.parse(line)[0]:line.match(/^\[\d+,\d+,\d+,"([^"]+)"/)?.[1];
 // Natural and projective point actions are doubly transitive.
 // Prime-affine groups cannot realize a twin swap fixing five points.
 // The affine dimension obstruction excludes all odd-characteristic
 // spaces in this range; binary degree 64 is tested explicitly.
 if(['Alt','Sym','Prime','PSL','PGL','PSigmaL','PGammaL'].includes(type)||(type==='1'&&n!==64)){
  if(type==='1')assert(n!==64&&n%2===1&&line.includes('^0*'));
  skip[type]=(skip[type]||0)+1;continue;
 }
 assert(['1','2','3a','3b','4c','sets'].includes(type),type);
 let G=gens(n,line),O=orbs(n,G);checked++;
 if(!line.startsWith('["')){
  let exp=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
  assert.deepEqual(O.filter(o=>!o.diag).map(o=>o.d).sort((a,b)=>a-b),exp);
 }
 let sym=O.filter(o=>o.pair&&!o.diag);
 for(let [e,A] of sym.entries())for(let [f,B] of sym.entries())if(e!==f)for(let t of ts){
  if(A.d<t.deg||B.d<t.ndeg)continue;
  const key=t.code+':'+A.A.join(',')+':'+B.A.join(',');if(seen.has(key))continue;seen.add(key);
  let v=screen(A.A,B.A,t);tests++;nodes+=v;
  if(!byTarget[t.code])byTarget[t.code]=[0,0];
  byTarget[t.code][0]++;byTarget[t.code][1]+=v;
 }
}
assert.deepEqual({total,checked,skip,tests,nodes,byTarget},{"total":885,"checked":252,"skip":{"1":259,"Alt":82,"Sym":82,"Prime":141,"PSL":36,"PGL":21,"PSigmaL":5,"PGammaL":7},"tests":122,"nodes":247349,"byTarget":{"F~a??":[83,135286],"FJY??":[39,112063]}});
console.log({total,checked,skip,tests,nodes,byTarget});
console.log('No surviving placement; no search cap.');
