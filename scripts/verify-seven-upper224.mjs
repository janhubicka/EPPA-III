// Explicit parity witness for FJY?? on 224 vertices.
import assert from 'node:assert/strict';
const code='FJY??',V=[0,1,2,3,4,5,6];
function comb(a,k){if(!k)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(z=>[x,...z]))}
function tuples(a,k){if(!k)return [[]];return a.flatMap((x,i)=>tuples(a.filter((_,j)=>j!==i),k-1).map(z=>[x,...z]))}
let A=V.map(()=>V.map(()=>0)),edges=0,k=0;for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++){A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;edges+=A[i][j]}
let p=edges%2,parity=v=>v.reduce((a,b)=>a^b,0),f=V.map(i=>V.map(j=>i<j?A[i][j]:0));
let bad=V.filter(i=>parity(f[i])!==p);assert.equal(bad.length%2,0);
while(bad.length){let i=bad.pop(),j=bad.pop();f[i][j]^=1;f[j][i]^=1}
assert(f.every((v,i)=>!v[i]&&parity(v)===p));
for(let i of V)for(let j of V)assert.equal(f[i][j]^f[j][i],A[i][j]);
const masks=f.map(r=>r.reduce((a,b,i)=>a|(b<<i),0));
const shell=V.map(i=>Array.from({length:128},(_,x)=>x).filter(x=>!(x>>i&1)&&parity(V.map(j=>x>>j&1))===p));
assert(shell.every(S=>S.length===32));
let count=0,bySize=[];
for(let k=0;k<=7;k++){
 let n=0;
 for(let I of comb(V,k))for(let J of tuples(V,k)){
  if(!I.every((u,i)=>I.slice(0,i).every((v,j)=>A[u][v]===A[J[i]][J[j]])))continue;
  const pi=[];I.forEach((v,i)=>pi[v]=J[i]);let rest=V.filter(v=>!I.includes(v)),unused=V.filter(v=>!J.includes(v));rest.forEach((v,i)=>pi[v]=unused[i]);
  let d=V.map(()=>V.map(()=>0)),fixed=new Set();
  for(let i of I)for(let j of V)if(i!==j){let value=f[i][j]^f[pi[i]][pi[j]],key=Math.min(i,j)*7+Math.max(i,j);if(fixed.has(key))assert.equal(d[i][j],value);fixed.add(key);d[i][j]=d[j][i]=value;}
  let defects=rest.filter(i=>parity(d[i])!==0);assert.equal(defects.length%2,0);
  while(defects.length){let i=defects.pop(),j=defects.pop();d[i][j]^=1;d[j][i]^=1}
  assert(d.every((r,i)=>!r[i]&&parity(r)===0&&V.every(j=>r[j]===d[j][i])));
  for(let i of I)for(let j of V)if(i!==j)assert.equal(f[i][j]^d[i][j],f[pi[i]][pi[j]]);
  // The shifts are symmetric and row-even, so the permutation
  // of the fibres is an automorphism of the parity graph.
  n++;
 }
 bySize.push(n);count+=n;
}
console.log({code,edges,parity:p,masks,hostOrder:shell.reduce((a,b)=>a+b.length,0),count,bySize});
