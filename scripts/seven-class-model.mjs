// Exact graph classes on up to six vertices, independent of the host census.
export const MAX_SMALL=7;
export const CLASS_COUNTS=[0,1,2,4,11,34,156,1044];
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
