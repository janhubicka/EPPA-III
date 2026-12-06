// Exact graph classes on up to six vertices, independent of the host census.
export const MAX_SMALL=6;
export const CLASS_COUNTS=[0,1,2,4,11,34,156];
export function edges(n){const e=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)e.push([i,j]);return e;}
export function classTable(n){
  if(!Number.isInteger(n)||n<1||n>MAX_SMALL)throw Error('Unsupported graph order');
  const es=edges(n),at=new Map(es.map(([a,b],i)=>[a*n+b,i])),swaps=[];
  for(let u=0;u<n-1;u++){
    const p=Array.from({length:n},(_,i)=>i);[p[u],p[u+1]]=[p[u+1],p[u]];
    const dif=new Map();
    for(let i=0;i<es.length;i++){
      const [a,b]=es[i].map(x=>p[x]).sort((a,b)=>a-b),j=at.get(a*n+b);
      if(i<j)dif.set(j-i,(dif.get(j-i)||0)|(1<<i));
    }
    swaps.push([...dif]);
  }
  const canon=new Int32Array(1<<es.length).fill(-1),reps=[];
  for(let i=0;i<canon.length;i++){
    if(canon[i]>=0)continue;
    reps.push(i);canon[i]=i;const todo=[i];
    for(let q=0;q<todo.length;q++)for(const dif of swaps){
      const v=todo[q];let w=v;
      for(const [sh,m] of dif){const a=(v^(v>>>sh))&m;w^=a^(a<<sh);}
      if(canon[w]<0){canon[w]=i;todo.push(w);}
    }
  }
  if(reps.length!==CLASS_COUNTS[n])throw Error('Incorrect unlabeled class count');
  return {n,es,canon,reps};
}
export function graph6For(n,mask){
  let out=String.fromCharCode(n+63),v=0,k=0;
  for(let i=0;i<n*(n-1)/2;i++){v=2*v+((mask>>>i)&1);if(++k===6){out+=String.fromCharCode(v+63);v=k=0;}}
  if(k)out+=String.fromCharCode(63+(v<<(6-k)));return out;
}
export function smallMask(A,vertices){
  let mask=0,k=0;
  for(let j=1;j<vertices.length;j++)for(let i=0;i<j;i++,k++)if(A[vertices[i]][vertices[j]])mask|=1<<k;
  return mask;
}
export function canonicalGraph6(A,table=classTable(A.length)){
  return graph6For(A.length,table.canon[smallMask(A,Array.from({length:A.length},(_,i)=>i))]);
}
// A class of twins has constant adjacency to each other class, and is
// internally complete or empty. Permuting vertices in it is an automorphism.
// Thus enumerating multiplicities is exactly equivalent to enumerating subsets.
export function twinClasses(A){
  const groups=[];
  for(let i=0;i<A.length;i++){
    const g=groups.find(g=>{const j=g[0];return A[i].every((x,k)=>k===i||k===j||x===A[j][k]);});
    if(g)g.push(i);else groups.push([i]);
  }
  return groups;
}
export function visitSubsets(groups,k,visit){
  const remaining=new Int32Array(groups.length+1);
  for(let i=groups.length-1;i>=0;i--)remaining[i]=remaining[i+1]+groups[i].length;
  const v=[];
  function rec(i,left){
    if(left===0)return visit(v);
    if(i===groups.length||remaining[i]<left)return false;
    const g=groups[i],lo=Math.max(0,left-remaining[i+1]),hi=Math.min(left,g.length);
    for(let c=lo;c<=hi;c++){
      for(let j=0;j<c;j++)v.push(g[j]);
      const stop=rec(i+1,left-c);v.length-=c;if(stop)return true;
    }
    return false;
  }
  return rec(0,k);
}
export function coverage(data,n,limit){
  const scan=new Set(data.scannedOrders.map(x=>x.order));
  const published=new Set(data.publishedOrders);
  const gaps=[],notScanned=[];let lower=n;
  for(let h=n;h<=limit;h++){
    if(!published.has(h))gaps.push(h);
    else if(!scan.has(h))notScanned.push(h);
  }
  while(lower<=limit&&scan.has(lower))lower++;
  return {lower,gaps,notScanned,prefix:lower-1};
}
export function statusFor(data,row,limit){
  const c=coverage(data,row.n,limit);
  const w=row.witness&&row.witness.order<=limit?row.witness:null;
  if(w&&w.order<=c.lower&&data.scannedOrders.some(x=>x.order===w.order))
    return {kind:'exact',lower:w.order,upper:w.order,witness:w};
  return {kind:w?'upper':'unresolved',lower:c.lower,upper:w?.order??null,witness:w};
}
export function reportFor(data,n,limit){
  const rows=data.graphs.filter(x=>x.n===n).map(row=>({...row,...statusFor(data,row,limit)}));
  const exact=rows.filter(x=>x.kind==='exact').length,covered=rows.filter(x=>x.witness).length;
  const lower=Math.max(...rows.map(x=>x.lower));
  const upper=covered===rows.length?Math.max(...rows.map(x=>x.upper)):null;
  return {...coverage(data,n,limit),rows,exact,covered,total:rows.length,lower,upper,allExact:exact===rows.length,allCovered:covered===rows.length};
}
export function validateData(d){
  if(d.schema!=='eppa-numbers-v1'||d.maxGraphOrder!==MAX_SMALL||!Array.isArray(d.graphs)||!Array.isArray(d.scannedOrders)||!Array.isArray(d.publishedOrders))throw Error('Unsupported EPPA-number data');
  if(d.publishedOrders.some((n,i)=>!Number.isInteger(n)||n<1||(i&&d.publishedOrders[i-1]>=n)))throw Error('Invalid catalogue order list');
  if(d.scannedOrders.some((r,i)=>!d.publishedOrders.includes(r.order)||!Number.isInteger(r.hosts)||r.hosts<1||(i&&d.scannedOrders[i-1].order>=r.order)))throw Error('Invalid scan certificate');
  for(let n=1;n<=MAX_SMALL;n++){
    const t=classTable(n),expected=new Set(t.reps.map(a=>graph6For(n,a))),rows=d.graphs.filter(x=>x.n===n);
    if(rows.length!==expected.size||rows.some(x=>!expected.delete(x.graph6)))throw Error('Incomplete graph class list');
    for(const r of rows)if(r.witness&&(!d.scannedOrders.some(o=>o.order===r.witness.order)||r.witness.order<n||typeof r.witness.host!=='string'||r.witness.vertices.length!==n))throw Error('Invalid witness certificate');
  }
  return d;
}

// Bounds on the maximum of a finite list of EPPA numbers. An unresolved
// graph can be extremal only if its upper bound has not fallen below the
// largest certified lower bound. Never rank it by an upper bound alone.
export function extremalReport(report){
  const {rows,lower,upper}=report;
  const maximumExact=upper!==null&&lower===upper;
  const proven=maximumExact?rows.filter(r=>r.lower===lower&&r.upper===lower):[];
  const candidates=rows.filter(r=>!proven.includes(r)&&(r.upper===null||r.upper>=lower));
  const largestCertified=rows.reduce((m,r)=>r.kind==='exact'?Math.max(m,r.lower):m,0);
  const certified=rows.filter(r=>r.kind==='exact'&&r.lower===largestCertified);
  return {lower,upper,maximumExact,proven,candidates,largestCertified,certified};
}

 // Display-only complement quotient; the original report and witness labels remain intact.
export function complementRepresentatives(n){
  const t=classTable(n),full=t.canon.length-1,counts=m=>m.toString(2).replace(/0/g,'').length;
  const result=new Map();
  for(const m of t.reps){
    const c=t.canon[m^full],a=counts(m),b=counts(c);
    const representative=a<b?m:b<a?c:Math.min(m,c);
    result.set(graph6For(n,m),graph6For(n,representative));
  }
  return result;
}
export function groupedReport(report,n,grouped){
  if(!grouped)return report;
  const reps=complementRepresentatives(n),byCode=new Map(report.rows.map(r=>[r.graph6,r]));
  for(const r of report.rows){
    const other=byCode.get(reps.get(r.graph6));
    if(!other||other.kind!==r.kind||other.lower!==r.lower||other.upper!==r.upper)throw Error('Complement bounds disagree');
  }
  const rows=report.rows.filter(r=>reps.get(r.graph6)===r.graph6);
  return {...report,rows,total:rows.length,exact:rows.filter(r=>r.kind==='exact').length,covered:rows.filter(r=>r.witness).length};
}
