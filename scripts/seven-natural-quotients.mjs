// Exact checks for natural quotient refinements and small block actions.
// Usage: node scripts/seven-natural-quotients.mjs /path/to/gps1.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
 '4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
const source=raw.toString();
const rows=n=>source.match(new RegExp("PRIMGRP\\["+n+"\\]:=\\[([\\s\\S]*?)\\n\\];"))[1].trim().split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/,$/,""));
const sig=s=>s.startsWith('["')?s:s.match(/^\[\d+,\d+,\d+,"[^"]+",\[\[.*?\]\],\d+,"[^"]+"/)?.[0]??s.slice(0,100);
const signatures={"7":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",6]","[5,168,1,\"2\",[[6,1]],2,\"L(3, 2)\"","[\"Alt\"]","[\"Sym\"]"],"8":["[1,56,2,\"1\",[[7,1]],2,\"AGL(1, 8)\"","[2,168,2,\"1\",[[7,1]],2,\"AGammaL(1, 8)\"","[3,1344,0,\"1\",[[7,1]],3,\"ASL(3, 2)\"","[\"PSL\",2,7]","[\"PGL\",2,7]","[\"Alt\"]","[\"Sym\"]"],"9":["[1,36,2,\"1\",[[4,2]],1,\"3^2:4\"","[2,72,2,\"1\",[[4,2]],1,\"3^2:D(2*4)\"","[3,72,2,\"1\",[[8,1]],2,\"3^2:Q(8)=M(9)\"","[4,72,2,\"1\",[[8,1]],2,\"3^2:8=AGL(1,9)\"","[5,144,2,\"1\",[[8,1]],2,\"AGammaL(1, 9)\"","[6,216,2,\"1\",[[8,1]],2,\"3^2:(2'A(4))\"","[7,432,2,\"1\",[[8,1]],2,\"AGL(2, 3)\"","[\"PSL\",2,8]","[\"PGammaL\",2,8]","[\"Alt\"]","[\"Sym\"]"],"10":["[\"sets\",[\"Alt\",5],2]","[\"sets\",[\"Sym\",5],2]","[3,360,1,\"2\",[[9,1]],2,\"PSL(2, 9)\"","[4,720,0,\"2\",[[9,1]],3,\"PGL(2, 9)\"","[5,720,0,\"2\",[[9,1]],2,\"PSigmaL(2, 9)\"","[6,720,0,\"2\",[[9,1]],3,\"M(10)\"","[7,1440,0,\"2\",[[9,1]],3,\"PGammaL(2, 9)\"","[\"Alt\"]","[\"Sym\"]"],"11":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",5]","[\"Prime\",10]","[5,660,1,\"2\",[[10,1]],2,\"L(2, 11)\"","[6,7920,1,\"2\",[[10,1]],4,\"M(11)\"","[\"Alt\"]","[\"Sym\"]"],"12":["[1,7920,1,\"2\",[[11,1]],3,\"M(11)\"","[2,95040,1,\"2\",[[11,1]],5,\"M(12)\"","[\"PSL\",2,11]","[\"PGL\",2,11]","[\"Alt\"]","[\"Sym\"]"],"13":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",4]","[\"Prime\",6]","[\"Prime\",12]","[\"PSL\",3,3]","[\"Alt\"]","[\"Sym\"]"],"14":["[\"PSL\",2,13]","[\"PGL\",2,13]","[\"Alt\"]","[\"Sym\"]"],"15":["[1,2520,1,\"2\",[[14,1]],2,\"A(7)\"","[\"sets\",[\"Alt\",6],2]","[\"sets\",[\"Sym\",6],2]","[4,20160,1,\"2\",[[14,1]],2,\"PSL(4, 2)\"","[\"Alt\"]","[\"Sym\"]"]};
for(let n=7;n<=15;n++)assert.deepEqual(rows(n).map(sig),signatures[n]);

const fact=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
let candidates=[];
for(let d=7;d<=14;d++){
 let rmax=Math.floor(223/(d+1));
 for(let s=2;s<d;s++)if(d%s===0){
  let index=fact(d)/(fact(s)**BigInt(d/s)*fact(d/s));
  assert(index>BigInt(rmax));
 }
 for(let [i,line] of rows(d).entries()){
  let a=line.match(/^\[(\d+),(\d+),/);
  if(!a)continue;
  // d=7: the alternating block quotient A8 is already impossible.
  if(BigInt(a[2])*BigInt(rmax)>=fact(d)/(d===7?1n:2n))candidates.push([d,i+1,Number(a[2])]);
 }
}
assert.deepEqual(candidates,[[8,3,1344]]);
console.log('Primitive subgroup order candidates',candidates);

function gens(n,line){
 return line.slice(line.lastIndexOf(",[")+2,-2).split(/(?<=\)),(?=\()/).map(x=>{
  let p=Array.from({length:n},(_,i)=>i);
  for(let c of x.matchAll(/\(([^()]*)\)/g)){
   let a=c[1].split(",").map(x=>+x-1);a.forEach((v,i)=>p[v]=a[(i+1)%a.length]);
  }
  assert.equal(new Set(p).size,n);assert(p.every(v=>v>=0&&v<n));return p;
 });
}
let fixed=[];
for(let n of [10,11,12])for(let [i,line] of rows(n).entries())if(line.includes(',"2",')){
 let gs=gens(n,line),id=Array.from({length:n},(_,i)=>i),key=p=>String.fromCharCode(...p),q=[id],seen=new Set([key(id)]),max=0;
 for(let k=0;k<q.length;k++){
  let x=q[k];if(k)max=Math.max(max,x.filter((v,j)=>v===j).length);
  for(let g of gs){let y=x.map(i=>g[i]),z=key(y);if(!seen.has(z)){seen.add(z);q.push(y)}}
 }
 assert.equal(q.length,+line.split(",")[1]);assert(max<5);
 fixed.push([n,i+1,q.length,max]);
}
assert.deepEqual(fixed,[[10,3,360,2],[10,4,720,2],[10,5,720,4],[10,6,720,2],[10,7,1440,4],[11,5,660,3],[11,6,7920,3],[12,1,7920,4],[12,2,95040,4]]);
console.log('Fixed point bounds',fixed);

const codes=['F~a??','FJY??','F~z_?','F~r??'];
const V=Array.from({length:7},(_,i)=>i);
function combos(a,k){if(k===0)return [[]];return a.flatMap((x,i)=>combos(a.slice(i+1),k-1).map(z=>[x,...z]))}
function graph(s){
 let A=V.map(()=>V.map(()=>0)),k=0;
 for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((s.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 return A;
}
for(let s of codes){
 let A=graph(s),type=t=>combos(t,2).reduce((a,[i,j])=>a+A[i][j],0),tr=combos(V,3),good=[];
 for(let mask=0;mask<16;mask++){
  let lines=tr.filter(t=>mask>>type(t)&1).map(t=>new Set(t)),changed=true;
  while(changed){changed=false;for(let i=0;i<lines.length&&!changed;i++)for(let j=i+1;j<lines.length;j++)
   if([...lines[i]].filter(x=>lines[j].has(x)).length>=2){lines[i]=new Set([...lines[i],...lines[j]]);lines.splice(j,1);changed=true;break}}
  if(lines.every(L=>L.size<=4&&combos([...L],3).every(t=>mask>>type(t)&1)))good.push(mask);
 }
 assert.deepEqual(good,{'F~a??':[0,8],'FJY??':[0,12],'F~z_?':[0,1],'F~r??':[0]}[s]);
 let twins=combos(V,2).filter(([i,j])=>V.every(k=>k===i||k===j||A[i][k]===A[j][k]));
 for(let mask of good)assert(twins.some(([i,j])=>!combos(V.filter(k=>k!==i&&k!==j),4).some(U=>combos(U,3).every(t=>mask>>type(t)&1))));
 console.log(s,'collinearity masks',good,'all excluded by twin swaps');
}

// A9 acting on a point and one of the two parity classes of affine
// geometries on the remaining eight points. The other class is
// conjugate by an odd permutation of the nine symbols.
const n=9, base={i:0,planes:[]};
for(let a=1;a<8;a++)for(let c=0;c<2;c++){
 let m=0;
 for(let x=0;x<8;x++){let q=x&a,p=0;while(q){p^=1;q&=q-1}if(p===c)m|=1<<(x+1)}
 base.planes.push(m)
}
base.planes.sort((a,b)=>a-b);
const key=x=>x.i+":"+x.planes.join(",");
const gs=Array.from({length:7},(_,k)=>{let p=Array.from({length:n},(_,i)=>i);p[0]=1;p[1]=k+2;p[k+2]=0;return p});
function move(x,p){return {i:p[x.i],planes:x.planes.map(m=>p.reduce((r,j,i)=>r|((m>>i&1)<<j),0)).sort((a,b)=>a-b)}}
let X=[base],ids=new Map([[key(base),0]]);
for(let x of X)for(let p of gs){let y=move(x,p),k=key(y);if(!ids.has(k)){ids.set(k,X.length);X.push(y)}}
let N=X.length,G=gs.map(p=>X.map(x=>ids.get(key(move(x,p)))));
assert.equal(N,135);for(let i=0;i<9;i++)assert.equal(X.filter(x=>x.i===i).length,15);
let seen=new Int16Array(N*N).fill(-1),orb=[];
for(let i=0;i<N*N;i++){
 if(seen[i]>=0)continue;
 let q=[i],id=orb.length;seen[i]=id;
 for(let k=0;k<q.length;k++){let a=Math.floor(q[k]/N),b=q[k]%N;for(let g of G){let v=g[a]*N+g[b];if(seen[v]<0){seen[v]=id;q.push(v)}}}
 let A=Array(N).fill(0n);for(let v of q)A[Math.floor(v/N)]|=1n<<BigInt(v%N);
 orb.push({A,cross:X[Math.floor(i/N)].i!==X[i%N].i,paired:seen[(i%N)*N+Math.floor(i/N)]===id,d:q.length/N})
}
assert.deepEqual(orb.map(({cross,paired,d})=>[cross,paired,d]),[[false,true,1],[true,true,56],[false,true,14],[true,true,64]]);
const pop=x=>{let c=0;while(x){x&=x-1n;c++}return c};
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
let outputs=[];
for(let code of codes){
 let A=graph(code);
 let order=V.slice().sort((a,b)=>A[b].reduce((x,y)=>x+y)-A[a].reduce((x,y)=>x+y)),T=order.map(i=>order.map(j=>A[i][j]));
 let ids2=new Map(),types=Array(128);
 for(let m=1;m<128;m++){
  let U=V.filter(i=>m>>i&1),best=Infinity;
  for(let p of perms(U)){let z=0,k=0;for(let j=1;j<p.length;j++)for(let i=0;i<j;i++,k++)z|=T[p[i]][p[j]]<<k;best=Math.min(best,z)}
  let key=U.length+":"+best;if(!ids2.has(key))ids2.set(key,ids2.size);types[m]=ids2.get(key);
 }
 const full=(1n<<BigInt(N))-1n,bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)),sym=orb.filter(o=>o.cross&&o.paired);
 for(let [i,{A:E}] of sym.entries())for(let [j,{A:F}] of sym.entries())if(i!==j){
  let counts=new Int16Array(ids2.size*2).fill(-1),inter=[Array(128).fill(0n),Array(128).fill(0n)];
  inter[0][0]=inter[1][0]=full;let chosen=[],nodes=Array(8).fill(0);
  function dfs(d,used){
   nodes[d]++;assert(d<7,'Full placement survives');
   let cand=full^used;
   for(let h=0;h<d;h++)cand&=T[h][d]?E[chosen[h]]:F[chosen[h]];
   if(d===0)cand&=1n;if(d===1)cand&=cand&-cand;
   while(cand){
    let bit=cand&-cand;cand^=bit;let v=bit.toString(2).length-1,changed=[],ok=true,a=1<<d;
    for(let q=0;q<2&&ok;q++)for(let m=a;m<2*a;m++){
     inter[q][m]=inter[q][m^a]&(q?F[v]:E[v]);
     let c=pop(inter[q][m]),h=types[m]+q*ids2.size;
     if(counts[h]<0){counts[h]=c;changed.push(h)}else if(counts[h]!==c){ok=false;break}
    }
    if(ok){chosen.push(v);dfs(d+1,used|bit);chosen.pop()}
    for(let h of changed)counts[h]=-1;
   }
  }
  dfs(0,0n);outputs.push([code,i,j,nodes]);
 }
}
assert.deepEqual(outputs,[
 ['F~a??',0,1,[1,1,1,25,66,0,0,0]],['F~a??',1,0,[1,1,1,28,336,84,0,0]],
 ['FJY??',0,1,[1,1,1,25,144,192,0,0]],['FJY??',1,0,[1,1,1,28,168,252,0,0]],
 ['F~z_?',0,1,[1,1,1,25,66,0,0,0]],['F~z_?',1,0,[1,1,1,28,336,336,0,0]],
 ['F~r??',0,1,[1,1,1,25,66,144,0,0]],['F~r??',1,0,[1,1,1,28,336,168,0,0]]
]);
console.log('135-point action checks',outputs);

// Additional small primitive quotients through degree 20.
const AS=['["Alt"]','["Sym"]'];
const proj=q=>['["PSL",2,'+q+']','["PGL",2,'+q+']',...AS];
assert.equal(rows(16).length,22);
assert(rows(16).slice(0,20).every(s=>s.includes('Z(2)^0*')));
assert.deepEqual(rows(16).slice(-2),AS);
assert.deepEqual(rows(17).slice(0,5),[1,2,4,8,16].map(x=>'["Prime",'+x+']'));
assert.deepEqual(rows(17).slice(5),['["PSL",2,16]','["PSL",2,16,[[0,2]],"L(2, 2^4):2"]','["PGammaL",2,16]',...AS]);
assert.deepEqual(rows(18),proj(17));
assert.deepEqual(rows(19),[1,2,3,6,9,18].map(x=>'["Prime",'+x+']').concat(AS));
assert.deepEqual(rows(20),proj(19));
for(let code of codes){
 let A=graph(code),twins=combos(V,2).filter(([i,j])=>V.every(k=>k===i||k===j||A[i][k]===A[j][k]));
 assert(twins.some(x=>twins.some(y=>x.every(i=>!y.includes(i)))));
}
console.log('Additional small quotient catalogue and twin conditions checked.');
