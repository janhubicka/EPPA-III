// Quotient exclusions in degrees 21--35.
// Usage: node scripts/seven-medium-quotients.mjs /path/to/gps1.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
 '4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
const source=raw.toString();
const rows=n=>source.match(new RegExp("PRIMGRP\\["+n+"\\]:=\\[([\\s\\S]*?)\\n\\];"))[1].trim().split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/,$/,""));
const sig=s=>s.startsWith('["')?s:s.match(/^\[\d+,\d+,\d+,"[^"]+",\[\[.*?\]\],\d+,"[^"]+"/)?.[0]??s.slice(0,100);
const signatures={"21":["[1,336,0,\"2\",[[4,1],[8,2]],1,\"PGL(2, 7)\"","[\"sets\",[\"Alt\",7],2]","[\"sets\",[\"Sym\",7],2]","[\"PSL\",3,4]","[\"PSigmaL\",3,4]","[\"PGL\",3,4]","[\"PGammaL\",3,4]","[\"Alt\"]","[\"Sym\"]"],"22":["[1,443520,1,\"2\",[[21,1]],3,\"M(22)\"","[2,887040,0,\"2\",[[21,1]],3,\"M(22):2\"","[\"Alt\"]","[\"Sym\"]"],"23":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",11]","[\"Prime\",22]","[5,10200960,1,\"2\",[[22,1]],4,\"M(23)\"","[\"Alt\"]","[\"Sym\"]"],"24":["[1,244823040,1,\"2\",[[23,1]],5,\"M(24)\"","[\"PSL\",2,23]","[\"PGL\",2,23]","[\"Alt\"]","[\"Sym\"]"],"25":["[1,75,2,\"1\",[[3,8]],1,\"5^2:3\"","[2,150,2,\"1\",[[3,4],[6,2]],1,\"5^2:S(3)\"","[3,150,2,\"1\",[[6,4]],1,\"5^2:6\"","[4,200,2,\"1\",[[8,3]],1,\"5^2:Q(8)\"","[5,200,2,\"1\",[[4,4],[8,1]],1,\"5^2:D(2*4)\"","[6,200,2,\"1\",[[8,3]],1,\"5^2:8\"","[7,300,2,\"1\",[[6,4]],1,\"5^2:D(2*6)\"","[8,300,2,\"1\",[[12,2]],1,\"5^2:Q(12)\"","[9,300,2,\"1\",[[12,2]],1,\"5^2:12\"","[10,400,2,\"1\",[[16,1],[8,1]],1,\"5^2:8:2\"","[11,400,2,\"1\",[[8,3]],1,\"5^2:D(2*4):2\"","[12,600,2,\"1\",[[24,1]],2,\"5^2:3:8\"","[13,600,2,\"1\",[[12,2]],1,\"5^2:4 x D(2*3)\"","[14,600,2,\"1\",[[24,1]],2,\"AGL(1, 25)\"","[15,600,2,\"1\",[[24,1]],2,\"5^2:(Q(8):3)\"","[16,800,2,\"1\",[[16,1],[8,1]],1,\"5^2:O+(2, 5)\"","[17,1200,2,\"1\",[[24,1]],2,\"AGammaL(1, 25)\"","[18,1200,2,\"1\",[[24,1]],2,\"5^2:((Q(8):3)'2)\"","[19,2400,2,\"1\",[[24,1]],2,\"5^2:((Q(8):3)'4)\"","[20,3000,0,\"1\",[[24,1]],2,\"ASL(2, 5)\"","[21,6000,0,\"1\",[[24,1]],2,\"ASL(2, 5):2\"","[22,12000,0,\"1\",[[24,1]],2,\"AGL(2, 5)\"","[23,7200,0,\"4c\",[[16,1],[8,1]],1,\"(A(5) x A(5)):2\"","[24,14400,0,\"4c\",[[16,1],[8,1]],1,\"(A(5) x A(5)):2^2\"","[25,14400,0,\"4c\",[[16,1],[8,1]],1,\"(A(5) x A(5)):4\"","[26,28800,0,\"4c\",[[16,1],[8,1]],1,\"(S(5) x S(5)):2\"","[\"Alt\"]","[\"Sym\"]"],"26":["[\"PSL\",2,25]","[\"PGL\",2,25]","[\"PSigmaL\",2,25]","[\"PSL\",2,25,[[1,1]],\"PSL(2, 25).2_3\"]","[\"PGammaL\",2,25]","[\"Alt\"]","[\"Sym\"]"],"27":["[1,324,2,\"1\",[[12,1],[4,2],[6,1]],1,\"3^3.A(4)\"","[2,351,2,\"1\",[[13,2]],1,\"3^3:13\"","[3,648,2,\"1\",[[12,1],[6,1],[8,1]],1,\"3^3(A(4) x 2)\"","[4,648,2,\"1\",[[12,1],[6,1],[8,1]],1,\"3^3.2.A(4)\"","[5,648,2,\"1\",[[12,1],[4,2],[6,1]],1,\"3^3.S(4)\"","[6,702,2,\"1\",[[26,1]],2,\"AGL(1, 27)\"","[7,1053,2,\"1\",[[13,2]],1,\"3^3.13.3\"","[8,1296,2,\"1\",[[12,1],[6,1],[8,1]],1,\"3^3(S(4) x 2)\"","[9,2106,2,\"1\",[[26,1]],2,\"AGammaL(1, 27)\"","[10,151632,0,\"1\",[[26,1]],2,\"ASL(3, 3)\"","[11,303264,0,\"1\",[[26,1]],2,\"AGL(3, 3)\"","[12,25920,1,\"2\",[[16,1],[10,1]],1,\"PSp(4, 3)\"","[13,51840,0,\"2\",[[16,1],[10,1]],1,\"PSp(4, 3):2\"","[\"Alt\"]","[\"Sym\"]"],"28":["[\"sets\",[\"PGL\",2,7],2]","[2,504,1,\"2\",[[9,3]],1,\"PSL(2, 8)\"","[3,1512,0,\"2\",[[27,1]],2,\"PGammaL(2, 8)\"","[4,6048,1,\"2\",[[27,1]],2,\"PSU(3, 3)\"","[5,12096,0,\"2\",[[27,1]],2,\"PGammaU(3, 3)\"","[6,1451520,1,\"2\",[[27,1]],2,\"PSp(6, 2)\"","[\"sets\",[\"Alt\",8],2]","[\"sets\",[\"Sym\",8],2]","[\"PSL\",2,27]","[\"PGL\",2,27]","[\"PSigmaL\",2,27]","[\"PGammaL\",2,27]","[\"Alt\"]","[\"Sym\"]"],"29":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",4]","[\"Prime\",7]","[\"Prime\",14]","[\"Prime\",28]","[\"Alt\"]","[\"Sym\"]"],"30":["[\"PSL\",2,29]","[\"PGL\",2,29]","[\"Alt\"]","[\"Sym\"]"],"31":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",5]","[\"Prime\",6]","[\"Prime\",10]","[\"Prime\",15]","[\"Prime\",30]","[\"PSL\",3,5]","[\"PSL\",5,2]","[\"Alt\"]","[\"Sym\"]"],"32":["[1,992,2,\"1\",[[31,1]],2,\"AGL(1, 32)\"","[2,4960,2,\"1\",[[31,1]],2,\"AGammaL(1, 32)\"","[3,319979520,0,\"1\",[[31,1]],3,\"ASL(5, 2)\"","[\"PSL\",2,31]","[\"PGL\",2,31]","[\"Alt\"]","[\"Sym\"]"],"33":["[\"PSL\",2,32]","[\"PGammaL\",2,32]","[\"Alt\"]","[\"Sym\"]"],"34":["[\"Alt\"]","[\"Sym\"]"],"35":["[1,20160,1,\"2\",[[16,1],[18,1]],1,\"A(8)\"","[2,40320,0,\"2\",[[16,1],[18,1]],1,\"S(8)\"","[\"sets\",[\"Alt\",7],3]","[\"sets\",[\"Sym\",7],3]","[\"Alt\"]","[\"Sym\"]"]};
for(let n=21;n<=35;n++)assert.deepEqual(rows(n).map(sig),signatures[n]);

const V=[0,1,2,3,4,5,6],codes=['F~a??','FJY??','F~z_?','F~r??'];
function comb(a,k){if(!k)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(z=>[x,...z]))}
function tuples(a,k){if(!k)return [[]];return a.flatMap((x,i)=>tuples(a.filter((_,j)=>j!==i),k-1).map(z=>[x,...z]))}
function graph(code){
 let A=V.map(()=>V.map(()=>0)),k=0;
 for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 return A;
}
function twins(A){return comb(V,2).filter(([a,b])=>V.every(i=>i===a||i===b||A[a][i]===A[b][i]))}
function typ(A,U){
 let best=Infinity;
 for(let p of tuples(U,U.length)){
  let z=0,k=0;for(let j=1;j<p.length;j++)for(let i=0;i<j;i++,k++)z|=A[p[i]][p[j]]<<k;
  best=Math.min(best,z);
 }
 return U.length+":"+best;
}
// Nonzero relation supports (affine OR linear) must be admissible.
for(let code of codes){
 let A=graph(code),groups=new Map(),vs=m=>V.filter(i=>m>>i&1);
 for(let m=1;m<128;m++){
  let t=typ(A,vs(m));if(!groups.has(t))groups.set(t,[]);groups.get(t).push(m);
 }
 let S=[...groups.values()].filter(ms=>!ms.some(m=>vs(m).some(i=>vs(127^m).some(j=>vs(m^(1<<i)).every(k=>A[i][k]===A[j][k]))))).flat().sort((a,b)=>a-b);
 assert.deepEqual(S,{'F~a??':[15,63,79,126,127],'FJY??':[30,63,121,127],'F~z_?':[63,120,127],'F~r??':[15,63,79,124,127]}[code]);
 assert(S.reduce((a,b)=>a&b,127)!==0);
 let tw=twins(A);assert(tw.some(x=>tw.some(y=>x.every(i=>!y.includes(i)))));
 console.log(code,'admissible supports',S);
}
// Full projective-plane supergroups.  The stabiliser of two specified
// points is enumerated by the matrix columns (e1, a e2, (c,d,b)),
// with a,b nonzero, and the two field automorphisms when q=4.
function plane(q){
 const add=(a,b)=>q===4?a^b:(a+b)%q;
 const mul=(a,b)=>{if(q!==4)return a*b%q;let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7}return c};
 const inv=a=>{for(let b=1;b<q;b++)if(mul(a,b)===1)return b;throw Error("inverse")};
 const norm=v=>{let a=v.find(Boolean);assert(a);return v.map(x=>mul(x,inv(a)))};
 for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
  assert.equal(mul(mul(a,b),c),mul(a,mul(b,c)));
  assert.equal(mul(a,add(b,c)),add(mul(a,b),mul(a,c)));
 }
 const all=Array.from({length:q**3},(_,x)=>[x%q,Math.floor(x/q)%q,Math.floor(x/(q*q))]);
 const pts=[...new Map(all.slice(1).map(v=>{let u=norm(v);return [u.join(","),u]})).values()];
 const lookup=new Map(pts.map((v,i)=>[v.join(","),i])),n=pts.length;
 assert.equal(n,q*q+q+1);
 function map(cols,f=0){
  let g=pts.map(v=>lookup.get(norm(Array.from({length:3},(_,i)=>v.reduce((z,x,j)=>add(z,mul(cols[j][i],f?mul(x,x):x)),0))).join(",")));
  assert.equal(new Set(g).size,n);return g;
 }
 const x=lookup.get("1,0,0"),y=lookup.get("0,1,0"),H=[];
 for(let a=1;a<q;a++)for(let b=1;b<q;b++)for(let c=0;c<q;c++)for(let d=0;d<q;d++)for(let f=0;f<(q===4?2:1);f++)H.push(map([[1,0,0],[0,a,0],[c,d,b]],f));
 assert.equal(H.length,q===4?288:400);
 assert.equal(new Set(H.map(g=>g.join(","))).size,H.length);
 assert(H.every(g=>g[x]===x&&g[y]===y));
 const tr=Array.from({length:n},()=>Array(n));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
  let u=pts[i],v=pts[j],span=new Set();
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)span.add(u.map((z,k)=>add(mul(a,z),mul(b,v[k]))).join(","));
  let w=all.find(w=>!span.has(w.join(","))),g=map([u,v,w]),gi=Array(n);
  assert(g[x]===i&&g[y]===j);g.forEach((v,k)=>gi[v]=k);tr[i][j]={g,gi};
 }
 for(let code of codes){
  let A=graph(code),tw=twins(A),order=V.filter(i=>!tw[0].includes(i)).concat(tw[0]),maps=[];
  for(let k=7;k>=3;k--){
   let js=tuples(V,k);
   for(let I of comb(V,k))for(let J of js)
    if(I.every((u,i)=>I.slice(0,i).every((v,j)=>A[u][v]===A[J[i]][J[j]]))&&I.some((u,i)=>u!==J[i]))maps.push([I,J]);
  }
  let cnt=Array(8).fill(0),survivors=0;
  function can(sel,I,J){
   let a=tr[sel[I[0]]][sel[I[1]]].gi,b=tr[sel[J[0]]][sel[J[1]]].gi;
   let u=I.slice(2).map(i=>a[sel[i]]),v=J.slice(2).map(i=>b[sel[i]]);
   return H.some(h=>u.every((x,k)=>h[x]===v[k]));
  }
  function dfs(chosen,stab,H5=[]){
   let d=chosen.length;cnt[d]++;
   if(d===7){
    let sel=Array(7);order.forEach((i,k)=>sel[i]=chosen[k]);
    for(let [a,b] of tw)if(!can(sel,V,V.map(i=>i===a?b:i===b?a:i)))return;
    survivors++;
    assert(!maps.every(([I,J])=>can(sel,I,J)),JSON.stringify({code,sel}));
    return;
   }
   let rem=new Set(Array.from({length:n},(_,i)=>i).filter(i=>!chosen.includes(i)));
   while(rem.size){
    let z=rem.values().next().value,orb=new Set(stab.map(g=>g[z]));
    for(let v of orb)rem.delete(v);
    if(d===5&&orb.size<2)continue;
    if(d===6&&!H5.some(g=>g[chosen[5]]===z&&g[z]===chosen[5]))continue;
    dfs(chosen.concat(z),stab.filter(g=>g[z]===z),d===5?stab:H5);
   }
  }
  dfs([x,y],H);
  assert.deepEqual(cnt,q===4?[0,0,1,2,6,32,131,110]:[0,0,1,2,8,72,96,126]);
  assert.equal(survivors,q===4?{'F~a??':2,'FJY??':4,'F~z_?':0,'F~r??':4}[code]:0);
  console.log('Plane',q,code,'nodes',cnt,'all twin swaps',survivors,'full hits 0');
 }
}
plane(4);plane(5);

function gens(n,line){
 return line.slice(line.lastIndexOf(",[")+2,-2).split(/(?<=\)),(?=\()/).map(x=>{
  let p=Array.from({length:n},(_,i)=>i);
  for(let c of x.matchAll(/\(([^()]*)\)/g)){
   let a=c[1].split(",").map(x=>+x-1);a.forEach((v,i)=>p[v]=a[(i+1)%a.length]);
  }
  assert.equal(new Set(p).size,n);assert(p.every(v=>v>=0&&v<n));return p;
 });
}
function orbitals(n,G){
 let a=Array.from({length:n},()=>new Int16Array(n).fill(-1)),o=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(a[i][j]<0){
  let q=[[i,j]],k=o.length;a[i][j]=k;
  for(let [x,y] of q)for(let g of G)if(a[g[x]][g[y]]<0){a[g[x]][g[y]]=k;q.push([g[x],g[y]])}
  o.push({d:q.length/n,pair:a[j][i]===k});
 }
 return {a,o};
}
function group(n,G){
 let id=Array.from({length:n},(_,i)=>i),key=p=>String.fromCharCode(...p),q=[id],seen=new Set([key(id)]),max=0;
 for(let k=0;k<q.length;k++){
  let x=q[k];if(k)max=Math.max(max,x.filter((v,j)=>v===j).length);
  for(let g of G){let y=x.map(i=>g[i]),z=key(y);if(!seen.has(z)){seen.add(z);q.push(y)}}
 }
 return {q,max};
}
function cliques(n,G,Q=null){
 let {a,o}=orbitals(n,G),out=[];
 for(let i=0;i<o.length;i++)if(o[i].pair&&a[0][0]!==i){
  let count=0,swaps=0,stabs={};
  function dfs(C,R){
   if(C.length===7){
    count++;
    if(Q){
     let S=new Set(C),stab=Q.filter(g=>C.every(x=>S.has(g[x])));
     stabs[stab.length]=(stabs[stab.length]||0)+1;
     if(stab.some(g=>C.filter(x=>g[x]!==x).length===2))swaps++;
    }
    return;
   }
   if(C.length+R.length<7)return;
   for(let j=0;j<R.length;j++)dfs([...C,R[j]],R.slice(j+1).filter(x=>a[R[j]][x]===i));
  }
  dfs([0],Array.from({length:n-1},(_,i)=>i+1).filter(x=>a[0][x]===i));
  out.push(Q?[o[i].d,count,swaps,stabs]:[o[i].d,count]);
 }
 return out;
}
for(let [n,i,expect] of [[21,1,[[8,0],[4,0],[8,0]]],[27,12,[[10,0],[16,0]]],[27,13,[[10,0],[16,0]]]]){
 let line=rows(n)[i-1],G=gens(n,line),{q}=group(n,G);
 assert.equal(q.length,+line.split(",")[1]);assert.deepEqual(cliques(n,G),expect);
 console.log('No seven-clique',n,i,expect);
}
for(let i=2;i<=5;i++){
 let line=rows(28)[i-1],{q,max}=group(28,gens(28,line));
 assert.equal(q.length,+line.split(",")[1]);assert.equal(max,4);
 console.log('Degree 28',i,'order',q.length,'maximum fixed points',max);
}
const pts=Array.from({length:128},(_,x)=>x).filter(x=>x.toString(2).replaceAll("0","").length===3);
const idx=new Map(pts.map((x,i)=>[x,i]));
const G=Array.from({length:6},(_,i)=>pts.map(x=>idx.get((x&~(3<<i))|(((x>>i&1)<<1|(x>>(i+1)&1))<<i))));
let Q=group(35,G).q;assert.equal(Q.length,5040);
assert.deepEqual(cliques(35,G,Q),[[12,0,0,{}],[18,6,0,{"168":6}],[4,0,0,{}]]);
const G8=gens(35,rows(35)[1]);Q=group(35,G8).q;assert.equal(Q.length,40320);
assert.deepEqual(cliques(35,G8,Q),[[16,0,0,{}],[18,6,0,{"1344":6}]]);
console.log('Degree 35: no transposition on a seven-clique in either action');

// Small simple quotient check for PSL(3,4).
let sym=[];
for(let n=2;n<=10;n++)for(let [i,line] of rows(n).entries()){
 let a=line.match(/^\[(\d+),(\d+),/);
 if(a)assert.notEqual(Number(a[2])%20160,0);
 else sym.push([n,i+1,line]);
}
assert.deepEqual(sym,[[5,1,"[\"Prime\",1]"],[5,2,"[\"Prime\",2]"],[5,3,"[\"Prime\",4]"],[5,4,"[\"Alt\"]"],[5,5,"[\"Sym\"]"],[6,1,"[\"PSL\",2,5]"],[6,2,"[\"PGL\",2,5]"],[6,3,"[\"Alt\"]"],[6,4,"[\"Sym\"]"],[7,1,"[\"Prime\",1]"],[7,2,"[\"Prime\",2]"],[7,3,"[\"Prime\",3]"],[7,4,"[\"Prime\",6]"],[7,6,"[\"Alt\"]"],[7,7,"[\"Sym\"]"],[8,4,"[\"PSL\",2,7]"],[8,5,"[\"PGL\",2,7]"],[8,6,"[\"Alt\"]"],[8,7,"[\"Sym\"]"],[9,8,"[\"PSL\",2,8]"],[9,9,"[\"PGammaL\",2,8]"],[9,10,"[\"Alt\"]"],[9,11,"[\"Sym\"]"],[10,1,"[\"sets\",[\"Alt\",5],2]"],[10,2,"[\"sets\",[\"Sym\",5],2]"],[10,8,"[\"Alt\"]"],[10,9,"[\"Sym\"]"]]);
console.log('Small explicit primitive orders and symbolic families checked.');


// Degree 36 and the following three degrees.
const sig36to39={"36":["[\"sets\",[\"PSL\",2,8],2]","[\"sets\",[\"PGammaL\",2,8],2]","[3,720,0,\"2\",[[5,1],[20,1],[10,1]],1,\"M(10)\"","[4,720,0,\"2\",[[5,1],[10,3]],1,\"PGL(2, 9)\"","[5,1440,0,\"2\",[[5,1],[20,1],[10,1]],1,\"PGammaL(2, 9)\"","[6,6048,1,\"2\",[[7,2],[21,1]],1,\"PSU(3, 3)\"","[7,12096,0,\"2\",[[14,1],[21,1]],1,\"PGammaU(3, 3)\"","[8,25920,1,\"2\",[[15,1],[20,1]],1,\"PSp(4, 3)\"","[9,51840,0,\"2\",[[15,1],[20,1]],1,\"PSp(4, 3):2\"","[10,1451520,1,\"2\",[[35,1]],2,\"PSp(6, 2)\"","[\"sets\",[\"Alt\",9],2]","[\"sets\",[\"Sym\",9],2]","[13,259200,0,\"4c\",[[25,1],[10,1]],1,\"(A(6) x A(6)):2\"","[14,518400,0,\"4c\",[[25,1],[10,1]],1,\"(A(6) x A(6)):2^2\"","[15,518400,0,\"4c\",[[25,1],[10,1]],1,\"(A(6) x A(6)):4\"","[16,1036800,0,\"4c\",[[25,1],[10,1]],1,\"(S(6) x S(6)):2\"","[17,7200,0,\"4c\",[[25,1],[10,1]],1,\"(A(5) x A(5)):2\"","[18,14400,0,\"4c\",[[25,1],[10,1]],1,\"(A(5) x A(5)).4\"","[19,14400,0,\"4c\",[[25,1],[10,1]],1,\"((A(5) x A(5)):2)2\"","[20,28800,0,\"4c\",[[25,1],[10,1]],1,\"(S(5) x S(5)):2\"","[\"Alt\"]","[\"Sym\"]"],"37":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",4]","[\"Prime\",6]","[\"Prime\",9]","[\"Prime\",12]","[\"Prime\",18]","[\"Prime\",36]","[\"Alt\"]","[\"Sym\"]"],"38":["[\"PSL\",2,37]","[\"PGL\",2,37]","[\"Alt\"]","[\"Sym\"]"],"39":["[\"Alt\"]","[\"Sym\"]"]};
for(let n=36;n<=39;n++)assert.deepEqual(rows(n).map(sig),sig36to39[n]);
assert(rows(28)[5].includes('"PSp(6, 2)"')&&Number(rows(28)[5].split(",")[1])===1451520);
assert(rows(36)[9].includes('"PSp(6, 2)"')&&Number(rows(36)[9].split(",")[1])===1451520);
const checks36=[
 [3,[[10,0,0,{}],[20,0,0,{}],[5,0,0,{}]]],
 [4,[[10,0,0,{}],[10,0,0,{}],[10,0,0,{}],[5,0,0,{}]]],
 [5,[[10,0,0,{}],[20,0,0,{}],[5,0,0,{}]]],
 [6,[[21,14,0,{"168":14}]]],
 [7,[[14,0,0,{}],[21,14,0,{"168":14}]]],
 [8,[[20,0,0,{}],[15,0,0,{}]]],
 [9,[[20,0,0,{}],[15,0,0,{}]]]
];
for(let [i,expected] of checks36){
 let line=rows(36)[i-1],G=gens(36,line),{q}=group(36,G);
 assert.equal(q.length,+line.split(",")[1]);assert.deepEqual(cliques(36,G,q),expected);
 console.log('Degree 36 entry',i,'no twin swap on a seven-clique',expected);
}
console.log('Catalogue through degree 39 checked.');
