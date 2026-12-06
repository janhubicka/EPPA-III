// Exact quotient tests for explicit primitive entries and PGL(4,3).
// node scripts/seven-large-quotients.mjs /path/to/gps1.g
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
let checked=[],exception=null;
for(let n of [40,45,50,52,55,56,57,63]){
 for(let [i,line] of rows(n).entries())if(line.includes(',"2",')&&(n!==63||i<4)){
  let G=gens(n,line),order=+line.split(",")[1],result=screen(n,G,order);
  let expected=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
  assert.deepEqual(orbitals(n,G).o.filter(o=>o.rep[0]!==o.rep[1]).map(o=>o.d).sort((a,b)=>a-b),expected);
  let hits=result.flatMap(r=>r.counts.filter(c=>c.hit).map(c=>c.code));
  if(n===50&&i===1){
   assert.deepEqual(hits,targets.map(t=>t.code));
   exception=result.find(r=>r.d===42);
   assert.equal(exception.reps,1);
   assert.equal(result.find(r=>r.d===7).reps,0);
  }else assert.equal(hits.length,0);
  checked.push([n,i+1]);console.log('explicit',n,i+1,'summary',result.map(r=>[r.d,r.reps,r.counts.map(c=>c.passed)]));
 }
}
assert.equal(checked.length,26);
assert(exception);

// The degree-50 outer action has one possible selected 7-set up to P.
// All full permutations of it extend; every pointwise stabilizer of six
// of its elements is trivial.  Verify the index-two subgroup in the same
// labels and the two local actions on the seven-neighbor set.
{
 const n=50,G=gens(n,rows(n)[1]),S=gens(n,rows(n)[0]),X=[0,8,43,44,45,46,47];
 const {a,o}=orbitals(n,G),k=a[X[0]][X[1]],r=o[k],{T,H,invs}=pairs(n,G,...r.rep);
 assert.deepEqual(o.map(o=>o.d),[1,7,42]);assert.equal(r.d,42);
 assert.equal(T.size*H.length,252000);
 assert(X.every((x,i)=>X.slice(i+1).every(y=>a[x][y]===k)));
 const hkeys=new Set(H.map(key));
 for(let s of S){let z=s[r.rep[0]]*n+s[r.rep[1]];assert(hkeys.has(key(comp(invs.get(z),s))))}
 const so=orbitals(n,S);
 assert.deepEqual(so.o.map(o=>o.d),[1,7,42]);
 const st=pairs(n,S,...r.rep);assert.equal(st.T.size*st.H.length,126000);
 let all=[];
 for(let x of X)for(let y of X)if(x!==y)for(let h of H){
  let g=comp(T.get(x*n+y),h);if(X.every(v=>X.includes(g[v])))all.push(g)
 }
 assert.equal(all.length,5040);
 assert.equal(new Set(all.map(g=>X.map(x=>X.indexOf(g[x])).join(","))).size,5040);
 for(let a of X){
  const anchors=X.filter(x=>x!==a),{H:h}=pairs(n,G,anchors[0],anchors[1]);
  assert.equal(h.filter(g=>anchors.every(x=>g[x]===x)).length,1)
 }
 // Tie the displayed frame to the unique twin-swap configuration.
 const hit=exception.counts[0].hit;
 assert.deepEqual(hit.slice().sort((a,b)=>a-b),X.slice().sort((a,b)=>a-b));
 const neighbors=id(n).filter(j=>a[0][j]===a[0][1]);
 assert.equal(neighbors.length,7);
 function pointAction(gens,expected){
  const {T,H}=pairs(n,gens,0,1);let perms=[];
  for(let v of neighbors)for(let h of H){
   let g=comp(T.get(v),h);perms.push(neighbors.map(x=>neighbors.indexOf(g[x])));
  }
  assert.equal(perms.length,expected);
  assert(perms.every(p=>new Set(p).size===7&&p.every(x=>x>=0)));
  assert.equal(new Set(perms.map(key)).size,expected);
  if(expected===2520)assert(perms.every(p=>p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>y<x).length,0)%2===0));
 }
 pointAction(G,5040);pointAction(S,2520);
 console.log('Degree 50: unique frame, S7 setwise action, trivial six-point stabilizers, local S7/A7.');
}

// The full projective group on PG(3,3) is a supergroup of the two
// symbolic degree-40 projective entries. Enumerate its ordered-pair
// stabilizer directly by normalized matrices, not its 12 million elements.
{
 const n=40,d=4,mod=x=>((x%3)+3)%3;
 const all=Array.from({length:81},(_,x)=>Array.from({length:d},(_,i)=>Math.floor(x/3**i)%3));
 const norm=v=>{let a=v.find(Boolean);assert(a);return v.map(x=>mod(a*x))};
 const pts=[...new Map(all.slice(1).map(v=>{let u=norm(v);return[u.join(","),u]})).values()],lookup=new Map(pts.map((v,i)=>[v.join(","),i]));
 assert.equal(pts.length,n);
 const map=cols=>pts.map(v=>lookup.get(norm(Array.from({length:d},(_,i)=>mod(v.reduce((z,x,j)=>z+cols[j][i]*x,0)))).join(",")));
 const x=lookup.get("1,0,0,0"),y=lookup.get("0,1,0,0"),H=[];
 for(let a=1;a<3;a++)for(let b=0;b<81;b++)for(let c=0;c<81;c++){
  const u=all[b],v=all[c];if(!mod(u[2]*v[3]-u[3]*v[2]))continue;
  H.push(map([[1,0,0,0],[0,a,0,0],u,v]));
 }
 assert.equal(H.length,7776);assert.equal(new Set(H.map(key)).size,7776);
 assert(H.every(g=>new Set(g).size===n&&g[x]===x&&g[y]===y));
 function spanExtend(span,u){return new Set([...span].flatMap(s=>{let v=s.split(",").map(Number);return [0,1,2].map(a=>v.map((x,i)=>mod(x+a*u[i])).join(","))}))}
 function extend(base){let span=new Set([all[0].join(",")]);for(let u of base)span=spanExtend(span,u);
  while(base.length<4){let u=all.find(w=>!span.has(w.join(",")));base.push(u);span=spanExtend(span,u)}
  return base;
 }
 const tr=Array.from({length:n},()=>Array(n));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
  let g=map(extend([pts[i],pts[j]]));assert(new Set(g).size===n&&g[x]===i&&g[y]===j);tr[i][j]=inv(g)
 }
 for(let {code,twins,maps} of targets){
  let order=V.filter(i=>!twins[0].includes(i)).concat(twins[0]),cnt=Array(8).fill(0),survivors=0;
  function can(sel,I,J){
   let a=tr[sel[I[0]]][sel[I[1]]],b=tr[sel[J[0]]][sel[J[1]]];
   let u=I.slice(2).map(i=>a[sel[i]]),v=J.slice(2).map(i=>b[sel[i]]);
   return H.some(h=>u.every((x,k)=>h[x]===v[k]));
  }
  function dfs(chosen,stab,H5=[]){
   let d=chosen.length;cnt[d]++;
   if(d===7){
    let sel=Array(7);order.forEach((i,k)=>sel[i]=chosen[k]);
    if(!maps.slice(0,twins.length).every(([I,J])=>can(sel,I,J)))return;
    survivors++;assert(!maps.slice(twins.length).every(([I,J])=>can(sel,I,J)),JSON.stringify({code,sel}));return;
   }
   let rem=new Set(id(n).filter(i=>!chosen.includes(i)));
   while(rem.size){
    let z=rem.values().next().value,orb=new Set(stab.map(g=>g[z]));for(let v of orb)rem.delete(v);
    if(d===5&&orb.size<2)continue;
    if(d===6&&!H5.some(g=>g[chosen[5]]===z&&g[z]===chosen[5]))continue;
    dfs(chosen.concat(z),stab.filter(g=>g[z]===z),d===5?stab:H5);
   }
  }
  dfs([x,y],H);
  assert.deepEqual(cnt,[0,0,1,2,7,46,245,665]);
  assert.equal(survivors,{'F~a??':20,'FJY??':19,'F~z_?':7,'F~r??':19}[code]);
  console.log('PG(3,3)',code,cnt,'survives twins',survivors,'full hits 0');
 }
}
console.log('All explicit and geometric checks completed.');
