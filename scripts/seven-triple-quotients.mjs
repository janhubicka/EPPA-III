// Exact remaining three-element block-quotient checks.
// node scripts/seven-triple-quotients.mjs /path/to/gps1.g
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const raw=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
 '4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d');
const source=raw.toString();
const rows=n=>source.match(new RegExp("PRIMGRP\\["+n+"\\]:=\\[([\\s\\S]*?)\\n\\];"))[1].trim().split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/,$/,""));
function gens(n,line){
 return line.slice(line.lastIndexOf(",[")+2,-2).split(/(?<=\)),(?=\()/).map(x=>{
  let p=Array.from({length:n},(_,i)=>i);
  for(let c of x.matchAll(/\(([^()]*)\)/g)){
   let a=c[1].split(",").map(x=>+x-1);a.forEach((v,i)=>p[v]=a[(i+1)%a.length]);
  }
  assert.equal(new Set(p).size,n);assert(p.every(v=>v>=0&&v<n));return p;
 });
}
const key=p=>String.fromCharCode(...p),comp=(p,q)=>q.map(x=>p[x]);
const inv=p=>{let r=[];p.forEach((v,i)=>r[v]=i);return r},id=n=>Array.from({length:n},(_,i)=>i);
function orbitals(n,G){
 let a=Array.from({length:n},()=>new Int16Array(n).fill(-1)),o=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(a[i][j]<0){
  let q=[[i,j]],k=o.length;a[i][j]=k;
  for(let [x,y] of q)for(let g of G)if(a[g[x]][g[y]]<0){a[g[x]][g[y]]=k;q.push([g[x],g[y]])}
  assert.equal(q.length%n,0);o.push({d:q.length/n,pair:a[j][i]===k,rep:[i,j]});
 }
 return {a,o};
}
// Schreier stabilizer of the representative ordered pair.
// T contains one transporter to every pair in its orbital.
function pairs(n,G,u,v){
 let T=new Map([[u*n+v,id(n)]]),q=[u*n+v];
 for(let z of q){let i=Math.floor(z/n),j=z%n;for(let g of G){
  let w=g[i]*n+g[j];if(!T.has(w)){T.set(w,comp(g,T.get(z)));q.push(w)}
 }}
 let invs=new Map([...T].map(([z,p])=>[z,inv(p)])),S=new Map();
 for(let z of q){let i=Math.floor(z/n),j=z%n;for(let g of G){
  let w=g[i]*n+g[j],h=comp(invs.get(w),comp(g,T.get(z)));
  assert(h[u]===u&&h[v]===v);
  if(h.some((x,i)=>x!==i))S.set(key(h),h)
 }}
 let H=[id(n)],seen=new Set([key(H[0])]);
 for(let h of H)for(let g of S.values()){let t=comp(g,h),k=key(t);if(!seen.has(k)){seen.add(k);H.push(t)}}
 return {T,invs,H};
}
const V=[0,1,2,3,4,5,6];
function comb(a,k){if(!k)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(z=>[x,...z]))}
function tuples(a,k){if(!k)return [[]];return a.flatMap((x,i)=>tuples(a.filter((_,j)=>j!==i),k-1).map(z=>[x,...z]))}
const targets=['F~a??','FJY??','F~z_?','F~r??'].map(code=>{
 let A=V.map(()=>V.map(()=>0)),k=0;
 for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 let twins=comb(V,2).filter(([a,b])=>V.every(i=>i===a||i===b||A[a][i]===A[b][i]));
 let maps=[];
 for(let [a,b] of twins)maps.push([V,V.map(i=>i===a?b:i===b?a:i)]);
 for(let k=7;k>=3;k--){let js=tuples(V,k);for(let I of comb(V,k))for(let J of js)
  if(I.some((x,i)=>x!==J[i])&&I.every((x,i)=>I.slice(0,i).every((y,j)=>A[x][y]===A[J[i]][J[j]])))maps.push([I,J]);
 }
 return {code,twins,maps};
});
function screen(n,G,order){
 let {a,o}=orbitals(n,G),out=[];
 for(let [i,r] of o.entries())if(r.pair&&r.d>=6&&r.rep[0]!==r.rep[1]){
  let [u,v]=r.rep;let {T,invs,H}=pairs(n,G,u,v);
  assert.equal(T.size*H.length,order);
  let t=T.get(v*n+u),sets=new Map(),fixedMax=0;
  let R=id(n).filter(z=>z!==u&&z!==v&&a[u][z]===i&&a[v][z]===i);
  function dfs(C,R){
   if(C.length===5){sets.set(C.join(","),C);return}
   if(C.length+R.length<5)return;
   for(let j=0;j<R.length;j++)dfs([...C,R[j]],R.slice(j+1).filter(x=>a[R[j]][x]===i))
  }
  for(let h of H){let g=comp(t,h);let F=R.filter(x=>g[x]===x);fixedMax=Math.max(fixedMax,F.length);if(F.length>=5)dfs([],F)}
  // Any realization of a specified twin transposition has the remaining
  // five points among these fixed cliques. Reduce by pair stabilizer.
  let reps=[];for(let [k,S] of sets){reps.push(S);for(let h of H)sets.delete(S.map(x=>h[x]).sort((a,b)=>a-b).join(","))}
  let counts=[];
  for(let {code,twins,maps} of targets){
   let [u0,v0]=twins[0],rest=V.filter(x=>x!==u0&&x!==v0),tried=0,passed=0,hit=null;
   function can(sel,I,J){
    let A=invs.get(sel[I[0]]*n+sel[I[1]]),B=invs.get(sel[J[0]]*n+sel[J[1]]);
    let U=I.slice(2).map(i=>A[sel[i]]),W=J.slice(2).map(i=>B[sel[i]]);
    return H.some(h=>U.every((x,k)=>h[x]===W[k]));
   }
   for(let S of reps)for(let p of tuples(S,5)){
    let sel=[];sel[u0]=u;sel[v0]=v;rest.forEach((x,i)=>sel[x]=p[i]);tried++;
    if(maps.slice(0,twins.length).every(([I,J])=>can(sel,I,J))){
     passed++;
     if(maps.slice(twins.length).every(([I,J])=>can(sel,I,J))){hit=sel;break}
    }
   }
   counts.push({code,tried,passed,hit});
  }
  out.push({d:r.d,stab:H.length,fixedMax,reps:reps.length,counts});
 }
 return out;
}

let checked=[];
for(let n of [65,66,68])for(let [i,line] of rows(n).entries())if(line.includes(',"2",')){
 let G=gens(n,line),r=screen(n,G,+line.split(",")[1]);
 let exp=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
 assert.deepEqual(orbitals(n,G).o.filter(o=>o.rep[0]!==o.rep[1]).map(o=>o.d).sort((a,b)=>a-b),exp);
 assert(r.every(x=>x.counts.every(c=>!c.hit)));
 checked.push([n,i+1,r.map(x=>[x.d,x.reps,x.counts.map(c=>c.passed)])]);
}
assert.equal(checked.length,12);
console.log('Explicit quotient checks',checked);
const AS=['["Alt"]','["Sym"]'];
const primes=n=>Array.from({length:n-1},(_,i)=>i+1).filter(d=>(n-1)%d===0).map(d=>'["Prime",'+d+']');
const proj=q=>['["PSL",2,'+q+']','["PGL",2,'+q+']',...AS];
assert.equal(rows(64).length,74);
assert(rows(64).slice(0,64).every(s=>s.includes(',"1",')&&s.includes('Z(2)^0*')));
assert(rows(64).slice(64,72).every(s=>s.includes(',"4c",[[14,1],[49,1]]')));
assert(rows(64).slice(64,68).every(s=>/Alt\(8\)|Sym\(8\)/.test(s)));
assert(rows(64).slice(68,72).every(s=>/PSL\(2, 7\)|PGL\(2, 7\)/.test(s)));
assert.deepEqual(rows(64).slice(-2),AS);
assert.deepEqual(rows(65).slice(7),['["PSL",2,64]','["PSL",2,64,[[0,3]],"PSL(2, 2^6).2"]','["PSL",2,64,[[0,2]],"PSL(2, 2^6).3"]','["PGammaL",2,64]',...AS]);
assert.equal(rows(65).slice(0,7).filter(s=>s.includes(',"2",')).length,7);
assert.equal(rows(66).length,7);
assert.deepEqual([rows(66)[0],...rows(66).slice(3)],['["sets",["PGL",2,11],2]','["sets",["Alt",12],2]','["sets",["Sym",12],2]',...AS]);
assert(rows(66).slice(1,3).every(s=>s.includes(',"2",')));
assert.deepEqual(rows(67),[...primes(67),...AS]);
assert.deepEqual(rows(68).slice(3),proj(67));assert(rows(68).slice(0,3).every(s=>s.includes(',"2",')));
assert.deepEqual(rows(69),AS);assert.deepEqual(rows(70),AS);
assert.deepEqual(rows(71),[...primes(71),...AS]);assert.deepEqual(rows(72),proj(71));
assert.deepEqual(rows(73),[...primes(73),'["PSL",3,8]','["PGammaL",3,8]',...AS]);
assert.deepEqual(rows(74),proj(73));
// Collinearity checks in the plane over F8. Any semilinear twin
// swap can be cubed to give a projective linear map with the same
// transposition on the seven selected points.
function decode(code){
 let A=V.map(()=>V.map(()=>0)),k=0;
 for(let j=1;j<7;j++)for(let i=0;i<j;i++,k++)A[i][j]=A[j][i]=((code.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;
 return A;
}
for(let {code,twins} of targets){
 assert(twins.some(x=>twins.some(y=>x.every(i=>!y.includes(i)))));
 let A=decode(code),tr=comb(V,3),type=t=>comb(t,2).reduce((a,[i,j])=>a+A[i][j],0),good=[],remaining=[];
 for(let mask=0;mask<16;mask++){
  let L=tr.filter(t=>mask>>type(t)&1).map(t=>new Set(t)),change=true;
  while(change){change=false;for(let i=0;i<L.length&&!change;i++)for(let j=i+1;j<L.length;j++)
   if([...L[i]].filter(x=>L[j].has(x)).length>=2){L[i]=new Set([...L[i],...L[j]]);L.splice(j,1);change=true;break}}
  if(!L.every(l=>l.size<=9&&comb([...l],3).every(t=>mask>>type(t)&1)))continue;
  good.push(mask);
  if(twins.every(([i,j])=>comb(V.filter(k=>k!==i&&k!==j),4).some(U=>comb(U,3).every(t=>mask>>type(t)&1))))remaining.push(mask);
 }
 assert.deepEqual(good,{'F~a??':[0,8,15],'FJY??':[0,12,15],'F~z_?':[0,1,15],'F~r??':[0,15]}[code]);
 assert.deepEqual(remaining,[15]);
 console.log('Degree 73',code,'initial masks',good,'only all-collinear remains');
}
// Check forced-six-map loops directly for FJY??; this supplies the
// elementary seven-block refinement exclusion without enumerating
// overgroups of S6.
{
 let A=decode('FJY??'),arrows=V.map(()=>[]),seenComp=new Set(),out=[];
 for(let omitted of V){
  let I=V.filter(x=>x!==omitted);
  for(let J of tuples(V,6)){
   if(!I.every((u,i)=>I.slice(0,i).every((v,j)=>A[u][v]===A[J[i]][J[j]])))continue;
   let p=[];I.forEach((v,i)=>p[v]=J[i]);p[omitted]=V.find(x=>!J.includes(x));
   for(let i of I)arrows[i].push(p);
  }
 }
 for(let i of V)if(!seenComp.has(i)){
  let q=[V],seen=new Set([key(V)]);for(let p of q)for(let g of arrows[p[i]]){
   let r=comp(g,p),s=key(r);if(!seen.has(s)){seen.add(s);q.push(r)}
  }
  let cc=[...new Set(q.map(p=>p[i]))].sort((a,b)=>a-b),h=q.filter(p=>p[i]===i).length;
  cc.forEach(x=>seenComp.add(x));out.push([cc,h]);
 }
 assert.deepEqual(out,[[[0,5,6],48],[[1,2,3,4],36]]);
 console.log('FJY?? seven-block forced-six components',out);
}
console.log('All three-fibre catalogue and finite geometric checks passed.');

