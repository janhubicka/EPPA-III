// Exact primitivity test for the certified transitive automorphism generators.
// A transitive group is primitive iff every unordered non-diagonal orbital
// graph is connected: components are invariant blocks, and any block system
// has an orbital with its edges inside blocks. Every orbital meets vertex 0.
export function primitiveAction(n,gens){
  if(!Number.isInteger(n)||n<1||!Array.isArray(gens)||gens.some(g=>!Array.isArray(g)||g.length!==n||g.some(v=>!Number.isInteger(v)||v<0||v>=n)||new Set(g).size!==n))throw Error('Invalid group generators');
  const orbit=[0],vertices=new Uint8Array(n);vertices[0]=1;
  for(let i=0;i<orbit.length;i++)for(const g of gens){const v=g[orbit[i]];if(!vertices[v]){vertices[v]=1;orbit.push(v);}}
  if(orbit.length!==n)throw Error('Nontransitive generators');
  const seen=new Uint8Array(n*n),queue=new Uint16Array(n*n);
  for(let v=1;v<n;v++){
    if(seen[v])continue;
    const parent=Uint8Array.from({length:n},(_,i)=>i);let components=n;
    function root(x){while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;}
    let head=0,tail=1;queue[0]=v;seen[v]=1;
    while(head<tail){
      const k=queue[head++],u=Math.floor(k/n),w=k%n;
      const a=root(u),b=root(w);if(a!==b){parent[a]=b;components--;}
      for(const g of gens){const x=g[u],y=g[w],j=Math.min(x,y)*n+Math.max(x,y);if(!seen[j]){seen[j]=1;queue[tail++]=j;}}
    }
    if(components>1)return false;
  }
  return true;
}
