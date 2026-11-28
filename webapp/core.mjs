// Browser graph algorithms, also runnable under Node for regression tests.
// All vertex indices are the original graph6 labels. Orders <=25 fit in a bitmask.
export class Limit extends Error {}
export function budget(ms=3000, max=5000000) {
  const deadline=Date.now()+ms; let count=0;
  return () => { if (++count>max || ((count&255)===0 && Date.now()>deadline)) throw new Limit("computation limit reached"); };
}
export function decode(code) {
  code=code.trim().replace(/^>>graph6<</,"");
  const n=code.charCodeAt(0)-63;
  if (!(n>=1&&n<=25)||code.length!==1+Math.ceil(n*(n-1)/12)||[...code].some(c=>c.charCodeAt(0)<63||c.charCodeAt(0)>126)) throw Error("Invalid graph6 (supported orders 1–25)");
  const bits=n*(n-1)/2;
  if(bits%6 && ((code.charCodeAt(code.length-1)-63)&((1<<(6-bits%6))-1)))throw Error("Nonzero graph6 padding bits");
  const A=Array.from({length:n},()=>Array(n).fill(false)); let k=0;
  for(let j=1;j<n;j++)for(let i=0;i<j;i++,k++) A[i][j]=A[j][i]=!!((code.charCodeAt(1+(k/6|0))-63)&(1<<(5-k%6)));
  return A;
}
export function encode(A) {
  let s=String.fromCharCode(A.length+63),v=0,k=0;
  for(let j=1;j<A.length;j++)for(let i=0;i<j;i++){v=2*v+Number(A[i][j]);if(++k===6){s+=String.fromCharCode(v+63);v=k=0;}}
  if(k)s+=String.fromCharCode((v<<(6-k))+63);return s;
}
export function occupancyMinimum(value,n){
  const s=String(value).trim();
  let a,b;
  if(/^\d{1,18}\/\d{1,18}$/.test(s)){[a,b]=s.split('/').map(BigInt);}
  else if(/^(?:\d{1,18}(?:\.\d{1,18})?|\.\d{1,18})$/.test(s)){
    const [whole,frac='']=s.split('.');
    b=10n**BigInt(frac.length);a=BigInt(whole||'0')*b+BigInt(frac||'0');
  }else throw Error("Enter an occupancy fraction between 0 and 1 (e.g. 1/3).");
  if(b<=0n||a<0n||a>b)throw Error("Occupancy must be between zero and one");
  return Math.max(1,Number((BigInt(n)*a+b-1n)/b));
}
export const vertices=A=>A.map((_,i)=>i);
export const induced=(A,S)=>S.map(i=>S.map(j=>A[i][j]));
export const edgeList=A=>A.flatMap((r,i)=>r.flatMap((v,j)=>v&&j>i?[[i,j]]:[]));
export const complement=A=>A.map((r,i)=>r.map((v,j)=>i!==j&&!v));
export const mask=S=>S.reduce((m,v)=>m|(1<<v),0);
export const fromMask=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));
export const count=m=>{let c=0;while(m){m&=m-1;c++;}return c;};
export const imageMask=(m,p)=>{let b=0;while(m){const v=31-Math.clz32(m&-m);b|=1<<p[v];m&=m-1;}return b;};
export const permKey=p=>String.fromCharCode(...p);
const identity=n=>Array.from({length:n},(_,i)=>i);
const compose=(p,q)=>q.map(i=>p[i]); // p after q
function order(p){const seen=new Set();let result=1;const gcd=(a,b)=>b?gcd(b,a%b):a;for(let i=0;i<p.length;i++){if(seen.has(i))continue;let j=i,k=0;while(!seen.has(j)){seen.add(j);k++;j=p[j];}result=result/gcd(result,k)*k;}return result;}
export function isPermutation(p,n){return Array.isArray(p)&&p.length===n&&p.every(x=>Number.isInteger(x)&&x>=0&&x<n)&&new Set(p).size===n;}
export function validGenerator(A,p){return isPermutation(p,A.length)&&A.every((r,i)=>r.every((v,j)=>v===A[p[i]][p[j]]));}

// Exact induced graph embedding; map query vertex -> vertex in ambient.
// Degree/nondegree bounds and a dynamically chosen most constrained variable.
export function findInduced(Q,A,check=budget()) {
  const n=Q.length,m=A.length;if(n>m)return null;
  const deg=B=>B.map(r=>r.filter(Boolean).length);
  const d=deg(Q),e=deg(A);
  if(d.reduce((x,y)=>x+y,0)>e.reduce((x,y)=>x+y,0))return null;
  const candidates=d.map(x=>vertices(A).filter(j=>e[j]>=x&&m-1-e[j]>=n-1-x));
  if(candidates.some(c=>!c.length))return null;
  const p=Array(n).fill(-1),used=Array(m).fill(false);
  function rec(k){
    check();if(k===n)return p.slice();
    let best=-1,options=null;
    for(let i=0;i<n;i++)if(p[i]<0){
      const opts=candidates[i].filter(j=>!used[j]&&p.every((v,u)=>v<0||Q[i][u]===A[j][v]));
      if(!opts.length)return null;
      if(options===null||opts.length<options.length||(opts.length===options.length&&d[i]>d[best])){best=i;options=opts;}
    }
    for(const j of options){p[best]=j;used[j]=true;const r=rec(k+1);if(r)return r;used[j]=false;p[best]=-1;}
    return null;
  }
  return rec(0);
}

// Orbit of a marked subset, with an optional simultaneously transported query.
export function orbitVariants(witnesses,gens,n,cap=2500,check=budget()) {
  const out=[];let truncated=false;
  for(let cls=0;cls<witnesses.length;cls++){
    const w=witnesses[cls],a=mask(w.selected_vertices),q=w.query_embedding?mask(w.query_embedding):0;
    const states=[{a,q}],seen=new Set([a+":"+q]);
    try{
      for(let i=0;i<states.length;i++){
        check();
        for(const gen of gens){
          check();
          const b=imageMask(states[i].a,gen),r=imageMask(states[i].q,gen),key=b+":"+r;
          if(!seen.has(key)){if(states.length>=cap){truncated=true;continue;}seen.add(key);states.push({a:b,q:r});}
        }
      }
    }catch(e){if(!(e instanceof Limit))throw e;truncated=true;}
    for(const state of states)out.push({vertices:fromMask(state.a,n),query:fromMask(state.q,n),orbit:cls});
    if(out.length>cap*4){truncated=true;break;}
  }
  return {variants:out,truncated};
}

export function checkSelected(record,S,check=budget()){
  if(record.status!=="complete")return {status:"unknown",reason:"Host search is incomplete."};
  const a=mask(S),n=record.order,gens=record.generators;
  try{
    for(const w of record.witnesses){
      if(w.selected_vertices.length<S.length)continue;
      const start=mask(w.selected_vertices),seen=new Set([start]),todo=[start];
      for(let i=0;i<todo.length;i++){
        check();const b=todo[i];if((a&b)===a)return {status:"yes",maximal:w.selected_vertices};
        for(const p of gens){check();const c=imageMask(b,p);if(!seen.has(c)){seen.add(c);todo.push(c);}}
      }
    }
    return S.length>=record.minimum_vertices?{status:"no",reason:"No maximal witness orbit contains the selected set."}:{status:"unknown",reason:"Below the computed threshold."};
  }catch(e){if(e instanceof Limit)return {status:"unknown",reason:e.message};throw e;}
}

// Exact port of eppa_common.h::calculate_score (lower is better).
const orient=(p,q,r)=>{const v=(q.y-p.y)*(r.x-q.x)-(q.x-p.x)*(r.y-q.y);return Math.abs(v)<1e-9?0:v>0?1:2;};
const intersect=(p,q,r,s)=>orient(p,q,r)!==orient(p,q,s)&&orient(r,s,p)!==orient(r,s,q);
function distance(p,a,b){const dx=b.x-a.x,dy=b.y-a.y,l=dx*dx+dy*dy,t=l?Math.max(0,Math.min(1,((p.x-a.x)*dx+(p.y-a.y)*dy)/l)):0;return Math.hypot(p.x-a.x-t*dx,p.y-a.y-t*dy);}
export function score(A,S,P,goodness=[]){
  const E=edgeList(A).filter(([a,b])=>S.includes(a)&&S.includes(b));let intersections=0,close=0,hv=0,dup=false,nonfirst=false;
  const lengths=new Set(),angles=new Set();const same=(a,b)=>Math.abs(a.x-b.x)<1e-6&&Math.abs(a.y-b.y)<1e-6;
  for(const u of S){const others=vertices(A).filter(v=>same(P[u],P[v]));if(others.length>1){dup=true;if(others[0]!==u)nonfirst=true;}}
  for(let i=0;i<E.length;i++){
    const [a,b]=E[i],p=P[a],q=P[b];const dx=p.x-q.x,dy=p.y-q.y;
    if(Math.abs(dx)<1e-6||Math.abs(dy)<1e-6)hv++;
    lengths.add(Math.round(Math.hypot(dx,dy)*1000));
    for(let j=i+1;j<E.length;j++){const [c,d]=E[j];if(a!==c&&a!==d&&b!==c&&b!==d&&intersect(p,q,P[c],P[d]))intersections++;}
    for(const v of vertices(A))if(v!==a&&v!==b&&distance(P[v],p,q)<12)close++;
  }
  for(const u of S){const a=S.filter(v=>A[u][v]).map(v=>Math.atan2(P[v].y-P[u].y,P[v].x-P[u].x)).sort((a,b)=>a-b);if(a.length>1)for(let i=0;i<a.length;i++)angles.add(Math.round(((i+1<a.length?a[i+1]:a[0]+2*Math.PI)-a[i])*1000));}
  let z=100*intersections+lengths.size+angles.size+2*close;if(E.length)z*=1-.1*hv/E.length;
  if(nonfirst)z*=8;else if(dup)z*=4;
  const bottom=Math.max(...S.map(i=>P[i].y));if(E.some(([a,b])=>Math.abs(P[a].y-bottom)<1e-6&&Math.abs(P[b].y-bottom)<1e-6))z/=8;
  for(const u of S)z/=goodness[u]??1;return z;
}

function cluster(A){
  const seen=new Set();let size=null;
  for(const i of vertices(A)){if(seen.has(i))continue;const C=vertices(A).filter(j=>i===j||A[i][j]);if(size!==null&&C.length!==size)return false;size=C.length;
    for(const u of C){if(seen.has(u)||vertices(A).some(v=>u!==v&&A[u][v]!==C.includes(v)))return false;seen.add(u);}
  }return true;
}
export function fullGroup(A,gens,check,cap=80000){
  if(!gens.every(p=>validGenerator(A,p)))throw Error("Invalid host automorphism generators");
  const id=identity(A.length),G=[id],seen=new Set([permKey(id)]);
  for(let i=0;i<G.length;i++)for(const g of gens){check();const h=compose(g,G[i]),k=permKey(h);if(!seen.has(k)){if(G.length>=cap)throw new Limit("automorphism group too large");seen.add(k);G.push(h);}}
  return G;
}

// Decide whether a surjective restriction from K onto its action on D splits.
// A section is a subgroup meeting each restriction coset exactly once.
// Enumerate lifts of generators and reject inconsistent multiplication.
function splits(K,D,n,check){
  const restriction=p=>permKey(D.map(v=>p[v]));
  const id=identity(n),rid=restriction(id),fibres=new Map();
  for(const p of K){check();const k=restriction(p);if(!fibres.has(k))fibres.set(k,[]);fibres.get(k).push(p);}
  if(fibres.size===1||fibres.get(rid).length===1)return {yes:true};
  const local=new Map(D.map((v,i)=>[v,i]));
  const candidates=new Map();
  for(const [k,ps] of fibres){
    check();if(k===rid)continue;
    const q=D.map(v=>local.get(ps[0][v])),o=order(q);
    const lifts=ps.filter(p=>{check();return order(p)===o;});
    if(!lifts.length)return {yes:false,reason:"An automorphism of order "+o+" has no lift of that order.",local_order:o};
    candidates.set(k,lifts);
  }
  const keys=[...candidates.keys()].sort((a,b)=>candidates.get(a).length-candidates.get(b).length);
  function closure(gens){
    const seen=new Map([[rid,id]]),todo=[id];
    for(let i=0;i<todo.length;i++)for(const g of gens){
      check();const h=compose(g,todo[i]),k=restriction(h),old=seen.get(k);
      if(old){if(permKey(old)!==permKey(h))return null;}
      else {seen.set(k,h);todo.push(h);}
    }
    return seen;
  }
  function rec(gens,section){
    check();if(section.size===fibres.size)return true;
    const k=keys.find(k=>!section.has(k));
    for(const lift of candidates.get(k)){
      check();const gs=[...gens,lift],next=closure(gs);
      if(next&&rec(gs,next))return true;
    }
    return false;
  }
  const yes=rec([],new Map([[rid,id]]));
  return yes?{yes:true}:{yes:false,reason:"Exhausted every possible lift assignment; the restriction does not split."};
}

// Exact constructive sections for the two high-symmetry families. Check
// every adjacency, and check the selection itself. No data-method flag
// or unverified isomorphism label is used as a coherence certificate.
export function familyCoherence(A,S){
  const n=A.length;
  if(!S.length||new Set(S).size!==S.length||S.some(v=>!Number.isInteger(v)||v<0||v>=n))return null;
  for(const H of [A,complement(A)]){
    if(n>=6&&n%2===0){
      const side=Array(n).fill(-1),todo=[0];side[0]=0;let ok=true;
      for(let i=0;i<todo.length;i++)for(let v=0;v<n;v++)if(H[todo[i]][v]){
        if(side[v]<0){side[v]=1-side[todo[i]];todo.push(v);}
        else if(side[v]===side[todo[i]])ok=false;
      }
      const L=vertices(H).filter(v=>side[v]===0),R=vertices(H).filter(v=>side[v]===1);
      if(ok&&todo.length===n&&L.length===R.length){
        const P=Array(n).fill(-1),used=new Set();
        for(const u of L){
          const missing=R.filter(v=>!H[u][v]);
          if(missing.length!==1||used.has(missing[0])){ok=false;break;}
          const v=missing[0];P[u]=v;P[v]=u;used.add(v);
        }
        if(ok){
          const marked=new Set(S),paired=S.filter(u=>marked.has(P[u])).length;
          if(!paired||(S.length===2&&paired===2))
            return "Crown family: extend matching-index permutations and the global side swap coherently.";
        }
      }
    }
    if(n>=10&&n%5===0){
      const blocks=new Map(),labels=Array(n);
      for(let u=0;u<n;u++){const key=H[u].map(Number).join('');if(!blocks.has(key))blocks.set(key,[]);blocks.get(key).push(u);}
      const C=[...blocks.values()];
      if(C.length!==5||C.some(c=>c.length!==n/5))continue;
      C.forEach((c,i)=>c.forEach(v=>labels[v]=i));
      const Q=C.map((c,i)=>C.map((d,j)=>i!==j&&H[c[0]][d[0]]));
      if(Q.some(row=>row.filter(Boolean).length!==2))continue;
      if(!H.every((row,u)=>row.every((v,w)=>v===Q[labels[u]][labels[w]])))continue;
      const support=[...new Set(S.map(v=>labels[v]))];
      if(support.length===S.length || support.length===1 ||
          (support.length===2&&Q[support[0]][support[1]]))
        return "Pentagon blow-up: coherent quotient symmetries and independent fiber permutations.";
    }
  }
  return null;
}

// For a *known EPPA embedding*, one representative D per host orbit suffices:
// EPPA gives all transports between isomorphic subsets of S. On each orbit,
// coherent extension choices exist iff the setwise restriction splits.
export function coherent(A,S,gens,knownEPPA,check=budget(8000,8000000),cap=80000,useFamily=true){
  if(!knownEPPA)return {status:"unknown",reason:"Ordinary EPPA has not been certified for this selection."};
  if(!S.length)return {status:"yes",reason:"Empty selection."};
  if(cluster(A)||cluster(complement(A)))return {status:"yes",reason:"Homogeneous equal-clique union or complement: extend block and within-block permutations coherently."};
  if(useFamily){const certificate=familyCoherence(A,S);if(certificate)return {status:"yes",reason:certificate};}
  let tested=0;
  try{
    const G=fullGroup(A,gens,check,cap),SM=mask(S),seen=new Set();
    // Larger subsets first: counterexamples often already occur on S.
    for(let t=SM;t;t=(t-1)&SM){
      check();if(seen.has(t))continue;
      const D=fromMask(t,A.length);if(D.length<2)continue;
      const K=[];
      for(const p of G){check();const u=imageMask(t,p);if((u&SM)===u)seen.add(u);if(u===t)K.push(p);}
      const res=splits(K,D,A.length,check);tested++;
      if(!res.yes)return {status:"no",reason:res.reason,obstruction_vertices:D,tested,group_order:G.length};
    }
    return {status:"yes",reason:"Every induced-subgraph restriction splits.",tested,group_order:G.length};
  }catch(e){if(e instanceof Limit)return {status:"unknown",reason:e.message,tested};throw e;}
}
