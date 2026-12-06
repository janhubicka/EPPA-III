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


// Catalogue coverage through 63. Some families (49,60,63) are
// intentionally left open in the accompanying note.
const sigs={"40":["[1,25920,1,\"2\",[[12,1],[27,1]],1,\"PSp(4, 3)\"","[2,51840,0,\"2\",[[12,1],[27,1]],1,\"PSp(4, 3):2\"","[3,25920,1,\"2\",[[12,1],[27,1]],1,\"PSp(4, 3)\"","[4,51840,0,\"2\",[[12,1],[27,1]],1,\"PSp(4, 3):2\"","[\"PSL\",4,3]","[\"PGL\",4,3]","[\"Alt\"]","[\"Sym\"]"],"41":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",4]","[\"Prime\",5]","[\"Prime\",8]","[\"Prime\",10]","[\"Prime\",20]","[\"Prime\",40]","[\"Alt\"]","[\"Sym\"]"],"42":["[\"PSL\",2,41]","[\"PGL\",2,41]","[\"Alt\"]","[\"Sym\"]"],"43":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",6]","[\"Prime\",7]","[\"Prime\",14]","[\"Prime\",21]","[\"Prime\",42]","[\"Alt\"]","[\"Sym\"]"],"44":["[\"PSL\",2,43]","[\"PGL\",2,43]","[\"Alt\"]","[\"Sym\"]"],"45":["[1,720,0,\"2\",[[4,1],[16,1],[8,3]],1,\"PGL(2, 9)\"","[2,720,0,\"2\",[[4,1],[16,2],[8,1]],1,\"M(10)\"","[3,1440,0,\"2\",[[4,1],[16,2],[8,1]],1,\"PGammaL(2, 9)\"","[4,25920,1,\"2\",[[12,1],[32,1]],1,\"PSp(4, 3)\"","[5,51840,0,\"2\",[[12,1],[32,1]],1,\"PSp(4, 3):2\"","[\"sets\",[\"Alt\",10],2]","[\"sets\",[\"Sym\",10],2]","[\"Alt\"]","[\"Sym\"]"],"46":["[\"Alt\"]","[\"Sym\"]"],"47":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",23]","[\"Prime\",46]","[\"Alt\"]","[\"Sym\"]"],"48":["[\"PSL\",2,47]","[\"PGL\",2,47]","[\"Alt\"]","[\"Sym\"]"],"49":["[1,196,2,\"1\",[[4,12]],1,\"7^2:4\"","[2,294,2,\"1\",[[3,6],[6,5]],1,\"7^2:S(3)\"","[3,392,2,\"1\",[[4,6],[8,3]],1,\"7^2:D(2*4)\"","[4,392,2,\"1\",[[8,6]],1,\"7^2:Q(8)\"","[5,392,2,\"1\",[[8,6]],1,\"7^2:8\"","[6,588,2,\"1\",[[12,4]],1,\"7^2:Q(12)\"","[7,588,2,\"1\",[[12,1],[6,6]],1,\"7^2:D(2*6)\"","[8,588,2,\"1\",[[12,4]],1,\"7^2:12\"","[9,784,2,\"1\",[[8,6]],1,\"7^2:D(2*8)\"","[10,784,2,\"1\",[[16,3]],1,\"7^2:16\"","[11,784,2,\"1\",[[16,3]],1,\"7^2:Q(16)\"","[12,882,2,\"1\",[[6,2],[18,1],[9,2]],1,\"7^2:3 x D(2*3)\"","[13,1176,2,\"1\",[[12,4]],1,\"7^2:3:D(2*4)\"","[14,1176,2,\"1\",[[12,2],[24,1]],1,\"7^2:3 x D(2*4)\"","[15,1176,2,\"1\",[[24,2]],1,\"7^2:24\"","[16,1176,2,\"1\",[[24,2]],1,\"7^2:3 x Q(8)\"","[17,1176,2,\"1\",[[24,1],[8,3]],1,\"7^2:Q(8):3\"","[18,1176,2,\"1\",[[24,2]],1,\"7^2:Q(8):3\"","[19,1568,2,\"1\",[[16,3]],1,\"7^2:Q(16):2\"","[20,1764,2,\"1\",[[12,1],[36,1]],1,\"7^2:3 x Q(12)\"","[21,1764,2,\"1\",[[12,1],[18,2]],1,\"7^2:3 x D(2*6)\"","[22,2352,2,\"1\",[[48,1]],2,\"7^2:(3 x Q(16))\"","[23,2352,2,\"1\",[[48,1]],2,\"AGL(1, 49)=7^2:48\"","[24,2352,2,\"1\",[[24,2]],1,\"7^2:3 x D(2*8)\"","[25,2352,2,\"1\",[[48,1]],2,\"7^2:(Q(8)'D(2*3))\"","[26,3528,2,\"1\",[[12,1],[36,1]],1,\"(AGL(1, 7) x AGL(1, 7)):2\"","[27,3528,2,\"1\",[[24,2]],1,\"7^2:3 x (Q(8):3)\"","[28,4704,2,\"1\",[[48,1]],2,\"AGammaL(1, 49)\"","[29,7056,2,\"1\",[[48,1]],2,\"7^2:((Q(8)'D(2*3)) x 3)\"","[30,16464,0,\"1\",[[48,1]],2,\"ASL(2, 7)\"","[31,32928,0,\"1\",[[48,1]],2,\"ASL(2, 7):2\"","[32,49392,0,\"1\",[[48,1]],2,\"ASL(2, 7):3\"","[33,98784,0,\"1\",[[48,1]],2,\"AGL(2, 7)\"","[34,56448,0,\"4c\",[[12,1],[36,1]],1,\"(PSL(3, 2) x PSL(3, 2)):2\"","[35,12700800,0,\"4c\",[[12,1],[36,1]],1,\"(A(7) x A(7)):2\"","[36,25401600,0,\"4c\",[[12,1],[36,1]],1,\"(A(7) x A(7)):2^2\"","[37,25401600,0,\"4c\",[[12,1],[36,1]],1,\"(A(7) x A(7)):4\"","[38,50803200,0,\"4c\",[[12,1],[36,1]],1,\"(S(7) x S(7)):2\"","[\"Alt\"]","[\"Sym\"]"],"50":["[1,126000,1,\"2\",[[7,1],[42,1]],1,\"PSU(3, 5)\"","[2,252000,0,\"2\",[[7,1],[42,1]],1,\"PSU(3, 5):2\"","[\"PSL\",2,49]","[\"PGL\",2,49]","[\"PSigmaL\",2,49]","[\"PSL\",2,49,[[1,1]],\"PSL(2, 49).2_3\"]","[\"PGammaL\",2,49]","[\"Alt\"]","[\"Sym\"]"],"51":["[\"Alt\"]","[\"Sym\"]"],"52":["[1,11232,0,\"2\",[[27,1],[6,1],[18,1]],1,\"PSL(3, 3).2\"","[\"Alt\"]","[\"Sym\"]"],"53":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",4]","[\"Prime\",13]","[\"Prime\",26]","[\"Prime\",52]","[\"Alt\"]","[\"Sym\"]"],"54":["[\"PSL\",2,53]","[\"PGL\",2,53]","[\"Alt\"]","[\"Sym\"]"],"55":["[1,660,1,\"2\",[[12,2],[3,2],[6,4]],1,\"PSL(2, 11)\"","[2,1320,0,\"2\",[[12,4],[6,1]],1,\"PGL(2, 11)\"","[3,1320,0,\"2\",[[12,1],[24,1],[4,1],[6,1],[8,1]],1,\"PGL(2, 11)\"","[4,7920,1,\"2\",[[36,1],[18,1]],1,\"M(11)\"","[\"sets\",[\"Alt\",11],2]","[\"sets\",[\"Sym\",11],2]","[\"Alt\"]","[\"Sym\"]"],"56":["[1,20160,1,\"2\",[[45,1],[10,1]],1,\"PSL(3, 4)\"","[2,40320,0,\"2\",[[45,1],[10,1]],1,\"PSL(3, 4).2_3\"","[3,40320,0,\"2\",[[45,1],[10,1]],1,\"PSL(3, 4).2_1\"","[4,40320,0,\"2\",[[45,1],[10,1]],1,\"PSL(3, 4).2_2\"","[5,80640,0,\"2\",[[45,1],[10,1]],1,\"PSL(3, 4).2^2\"","[\"sets\",[\"Alt\",8],3]","[\"sets\",[\"Sym\",8],3]","[\"Alt\"]","[\"Sym\"]"],"57":["[1,3420,1,\"2\",[[6,1],[30,1],[20,1]],1,\"PSL(2, 19)\"","[\"PSL\",3,7]","[\"PGL\",3,7]","[\"Alt\"]","[\"Sym\"]"],"58":["[\"Alt\"]","[\"Sym\"]"],"59":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",29]","[\"Prime\",58]","[\"Alt\"]","[\"Sym\"]"],"60":["[1,3600,0,\"3a\",[[12,2],[15,1],[20,1]],1,\"Alt(5)^2\"","[2,7200,0,\"3a\",[[24,1],[15,1],[20,1]],1,\"Alt(5)^2.2\"","[3,7200,0,\"3b\",[[24,1],[15,1],[20,1]],1,\"Alt(5) wreath Sym(2)\"","[4,7200,0,\"3b\",[[12,2],[15,1],[20,1]],1,\"Alt(5) wreath Sym(2)\"","[5,14400,0,\"3b\",[[24,1],[15,1],[20,1]],1,\"Alt(5)^2.2^2\"","[\"PSL\",2,59]","[\"PGL\",2,59]","[\"Alt\"]","[\"Sym\"]"],"61":["[\"Prime\",1]","[\"Prime\",2]","[\"Prime\",3]","[\"Prime\",4]","[\"Prime\",5]","[\"Prime\",6]","[\"Prime\",10]","[\"Prime\",12]","[\"Prime\",15]","[\"Prime\",20]","[\"Prime\",30]","[\"Prime\",60]","[\"Alt\"]","[\"Sym\"]"],"62":["[\"PSL\",2,61]","[\"PGL\",2,61]","[\"Alt\"]","[\"Sym\"]"],"63":["[1,6048,1,\"2\",[[24,1],[6,1],[32,1]],1,\"PSU(3, 3)\"","[2,12096,0,\"2\",[[24,1],[6,1],[32,1]],1,\"PSU(3, 3).2\"","[3,6048,1,\"2\",[[24,1],[16,2],[6,1]],1,\"PSU(3, 3)\"","[4,12096,0,\"2\",[[24,1],[6,1],[32,1]],1,\"PSU(3, 3).2\"","[5,1451520,1,\"2\",[[30,1],[32,1]],1,\"PSp(6, 2)\"","[\"PSL\",6,2]","[\"Alt\"]","[\"Sym\"]"]};
const sig=s=>s.startsWith('["')?s:s.match(/^\[\d+,\d+,\d+,"[^"]+",\[\[.*?\]\],\d+,"[^"]+"/)?.[0]??s.slice(0,100);
for(let n=40;n<=63;n++)assert.deepEqual(rows(n).map(sig),sigs[n]);

// Degree 56: the S8 overgroup on triples, containing the two symbolic
// A8 and S8 actions in the catalogue.
{
 let pts=comb(id(8),3).map(u=>u.reduce((a,x)=>a|1<<x,0));
 let ix=new Map(pts.map((u,i)=>[u,i]));
 const G=Array.from({length:7},(_,i)=>pts.map(x=>ix.get((x&~(3<<i))|(((x>>i&1)<<1|(x>>(i+1)&1))<<i))));
 let result=screen(56,G,40320);
 assert(result.every(r=>r.counts.every(c=>!c.hit)));
 console.log('S8 on triples',result.map(r=>[r.d,r.reps,r.counts.map(c=>c.passed)]));
}

// Full projective plane action on 57 points.
{
 const q=7,d=3,n=57,mod=x=>((x%q)+q)%q;
 const inverse=a=>{for(let b=1;b<q;b++)if(mod(a*b)===1)return b;throw Error("inverse")};
 const all=Array.from({length:q**d},(_,x)=>Array.from({length:d},(_,i)=>Math.floor(x/q**i)%q));
 const norm=v=>{let a=v.find(Boolean);assert(a);let b=inverse(a);return v.map(x=>mod(b*x))};
 const pts=[...new Map(all.slice(1).map(v=>{let u=norm(v);return[u.join(","),u]})).values()],lookup=new Map(pts.map((v,i)=>[v.join(","),i]));
 assert.equal(pts.length,n);
 const map=cols=>pts.map(v=>lookup.get(norm(Array.from({length:d},(_,i)=>mod(v.reduce((z,x,j)=>z+cols[j][i]*x,0)))).join(",")));
 const x=lookup.get("1,0,0"),y=lookup.get("0,1,0"),H=[];
 for(let a=1;a<q;a++)for(let b=1;b<q;b++)for(let c=0;c<q;c++)for(let e=0;e<q;e++)
  H.push(map([[1,0,0],[0,a,0],[c,e,b]]));
 assert.equal(H.length,1764);assert.equal(new Set(H.map(key)).size,1764);
 assert(H.every(g=>new Set(g).size===n&&g[x]===x&&g[y]===y));
 const tr=Array.from({length:n},()=>Array(n));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
  let u=pts[i],v=pts[j],span=new Set();
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)span.add(u.map((z,k)=>mod(a*z+b*v[k])).join(","));
  let w=all.find(w=>!span.has(w.join(","))),g=map([u,v,w]);assert(new Set(g).size===n&&g[x]===i&&g[y]===j);tr[i][j]=inv(g)
 }
 for(let {code,twins,maps} of targets){
  let order=V.filter(i=>!twins[0].includes(i)).concat(twins[0]),cnt=Array(8).fill(0),survivors=0,allHits=0,collinearHits=0;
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
    survivors++;
    if(maps.slice(twins.length).every(([I,J])=>can(sel,I,J))){
     allHits++;
     const u=pts[sel[0]],v=pts[sel[1]],span=new Set();
     for(let a=0;a<q;a++)for(let b=0;b<q;b++)span.add(u.map((z,k)=>mod(a*z+b*v[k])).join(","));
     assert(sel.every(i=>span.has(pts[i].join(","))),JSON.stringify({code,sel}));
     collinearHits++;
    }
    return;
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
  console.log('PG(2,7)',code,cnt,'survives twins',survivors,'full hits',allHits,'collinear hits',collinearHits);
 }
}


// The diagonal actions at degree 60 are given by explicit generators.
for(let i=0;i<5;i++){
 let line=rows(60)[i],G=gens(60,line),result=screen(60,G,+line.split(",")[1]);
 let expected=JSON.parse(line.match(/,(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,/)[1]).flatMap(([s,m])=>Array(m).fill(s)).sort((a,b)=>a-b);
 assert.deepEqual(orbitals(60,G).o.filter(o=>o.rep[0]!==o.rep[1]).map(o=>o.d).sort((a,b)=>a-b),expected);
 assert(result.every(x=>x.reps===0));
 console.log('Degree 60 entry',i+1,'no twin-swap seven-clique',result.map(x=>[x.d,x.fixedMax,x.reps]));
}

// The small degree-49 product action, GL(3,2) wreath S2.
// A seven-point clique at distance two uses all seven symbols in each
// coordinate. Normalize the two coordinate labellings independently
// by left cosets of GL(3,2) in S7. On six-point maps the missing
// seventh coordinate is forced, with or without a coordinate swap.
{
 const L=[];
 for(let a=1;a<8;a++)for(let b=1;b<8;b++)if(a!==b)for(let c=1;c<8;c++)if(![a,b,a^b].includes(c))
  L.push(V.map(x=>{x++;return ((x&1?a:0)^(x&2?b:0)^(x&4?c:0))-1}));
 const ls=new Set(L.map(key));assert.equal(ls.size,168);
 let remaining=new Map(tuples(V,7).map(p=>[key(p),p])),reps=[];
 for(let [k,p] of remaining){reps.push(p);for(let g of L)remaining.delete(key(comp(g,p)))}
 assert.equal(reps.length,30);
 for(let {code,maps} of targets){
  const full=new Map();
  for(let [I,J] of maps)if(I.length>=6){
   let p=[];I.forEach((v,i)=>p[v]=J[i]);
   if(I.length===6)p[V.find(v=>!I.includes(v))]=V.find(v=>!J.includes(v));
   assert.equal(new Set(p).size,7);full.set(key(p),p);
  }
  assert.equal(full.size,{'F~a??':35,'FJY??':55,'F~z_?':35,'F~r??':39}[code]);
  let pass=0;
  for(let p of reps)for(let q of reps){
   let ip=inv(p),iq=inv(q);
   if([...full.values()].every(t=>
     (ls.has(key(comp(p,comp(t,ip))))&&ls.has(key(comp(q,comp(t,iq)))))||
     (ls.has(key(comp(q,comp(t,ip))))&&ls.has(key(comp(p,comp(t,iq)))))))pass++;
  }
  assert.equal(pass,0);
  console.log('Degree 49 small product action',code,'forced nonidentity maps',full.size,'coset pairs',900,'hits',pass);
 }
}
