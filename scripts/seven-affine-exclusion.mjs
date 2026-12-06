// Exact affine exclusions for three difficult seven-vertex graphs.
// Usage: node scripts/seven-affine-exclusion.mjs /path/to/gps1.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
 '4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
const source=raw.toString();
const rows=n=>source.match(new RegExp("PRIMGRP\\["+n+"\\]:=\\[([\\s\\S]*?)\\n\\];"))[1].trim().split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/,$/,""));
function pop(x){let c=0;while(x){x&=x-1n;c++}return c}
function parse(line,d){let M=JSON.parse(line.split("Z(2)^0*")[1].slice(0,-1));return M.map(B=>Array.from({length:1<<d},(_,x)=>B.reduce((z,r,i)=>z|(r.reduce((a,b,j)=>a^(b*((x>>j)&1)),0)<<i),0)))}
function orbs(n,gs){let seen=new Set(),orb=[];for(let i=0;i<n;i++){if(seen.has(i))continue;let q=[i];seen.add(i);for(let k=0;k<q.length;k++)for(let g of gs){let v=g[q[k]];if(!seen.has(v)){seen.add(v);q.push(v)}}orb.push(q)}return orb}
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
function typ(A,U){let best=Infinity;for(let p of perms(U)){let z=0,k=0;for(let j=1;j<p.length;j++)for(let i=0;i<j;i++,k++)z|=A[p[i]][p[j]]<<k;best=Math.min(best,z)}return U.length+":"+best}
function support(A){
 const V=Array.from({length:7},(_,i)=>i),vs=m=>V.filter(i=>m>>i&1);
 const groups=new Map();
 for(let m=1;m<128;m++){let t=typ(A,vs(m));if(!groups.has(t))groups.set(t,[]);groups.get(t).push(m)}
 function replaceable(m){
  for(let i of vs(m))for(let j of vs(127^m))
   if(vs(m^(1<<i)).every(k=>A[i][k]===A[j][k]))return true;
  return false;
 }
 return [...groups.values()].filter(S=>!S.some(replaceable)).flat().sort((a,b)=>a-b);
}
function target(code){
 let A=Array.from({length:7},()=>Array(7).fill(0));let k=0;
 for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 let S=support(A);
 let expected={'F~a??':[15,63,79,126,127],'FJY??':[30,63,121,127],'F~z_?':[63,120,127]}[code];
 assert.deepEqual(S,expected);
 assert.notEqual(S.reduce((a,b)=>a&b,127),0);
 console.log(code,'possible nonzero relation supports',S);
 let order=Array.from({length:7},(_,i)=>i).sort((a,b)=>A[b].reduce((x,y)=>x+y)-A[a].reduce((x,y)=>x+y));
 let T=order.map(i=>order.map(j=>A[i][j]));let ids=new Map(),types=Array(128);
 for(let m=1;m<128;m++){let U=Array.from({length:7},(_,i)=>i).filter(i=>m>>i&1),key=typ(T,U);if(!ids.has(key))ids.set(key,ids.size);types[m]=ids.get(key)}
 return {T,types,nt:ids.size,order,code,deg:Math.max(...A.map(a=>a.reduce((x,y)=>x+y))),ndeg:Math.max(...A.map(a=>6-a.reduce((x,y)=>x+y)))};
}
const ts=["F~a??","FJY??","F~z_?"].map(target);
function screen(A,B,t){
 let n=A.length,bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(n))-1n,chosen=[],counts=new Int16Array(t.nt*2).fill(-1),inter=[Array(128).fill(0n),Array(128).fill(0n)];
 inter[0][0]=inter[1][0]=full;let nodes=0;
 function dfs(d,used){
  nodes++;
  if(d===7)throw Error('Surviving placement: '+JSON.stringify({code:t.code,chosen}));
  let cand=full^used;for(let i=0;i<d;i++)cand&=t.T[i][d]?A[chosen[i]]:B[chosen[i]];
  // Translation and transitivity of the linear stabiliser on either
  // chosen orbital justify fixing the first point and first difference.
  if(d===0)cand&=1n;if(d===1)cand&=cand&-cand;
  for(let v=0;v<n;v++){
   if(!(cand&bits[v]))continue;
   let changed=[],ok=true;let a=1<<d;
   for(let q=0;q<2&&ok;q++)for(let m=a;m<2*a;m++){
    inter[q][m]=inter[q][m^a]&(q?B[v]:A[v]);
    let c=pop(inter[q][m]),i=t.types[m]+q*t.nt;
    if(counts[i]===-1){counts[i]=c;changed.push(i)}else if(counts[i]!==c){ok=false;break}
   }
   if(ok){chosen.push(v);dfs(d+1,used|bits[v]);chosen.pop()}
   for(let i of changed)counts[i]=-1;
  }
 }
 dfs(0,0n);
 return nodes;
}
let tests=0,nodes=0,counts={};
for(let n of [32,64,128]){
 let d=Math.log2(n),rs=rows(n);counts[n]={total:rs.length,affine:0,non2:0};
 for(let line of rs){
  if(!line.includes("Z(2)^0*"))continue;
  counts[n].affine++;
  let gs=parse(line,d);
  for(let g of gs)assert.equal(new Set(g).size,n);
  let O=orbs(n,gs);
  let expected=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
  let o=O.filter(a=>a[0]!==0);
  assert.deepEqual(o.map(a=>a.length).sort((a,b)=>a-b),expected);
  if(o.length<2)continue;
  counts[n].non2++;
  let sym=o.map(S=>Array.from({length:n},(_,i)=>S.reduce((a,j)=>a|(1n<<BigInt(i^j)),0n)));
  for(let [i,A] of sym.entries())for(let [h,B] of sym.entries())if(i!==h)for(let t of ts){
   if(pop(A[0])>=t.deg&&pop(B[0])>=t.ndeg){nodes+=screen(A,B,t);tests++}
  }
 }
}
assert.deepEqual(counts,{32:{total:7,affine:3,non2:0},64:{total:74,affine:64,non2:47},128:{total:7,affine:3,non2:0}});
assert.equal(tests,1110);
assert.equal(nodes,223630);
console.log({counts,tests,nodes});
