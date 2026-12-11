// Exact bounded induced-query matcher with a specialized homogeneous-query
// path. Greedy colouring supplies a provable upper bound for clique search.
import {findInduced,budget,count,fromMask} from './core.mjs';
export function matchInduced(Q,A,check=budget()){
  const k=Q.length,n=A.length;
  if(k>n)return null;
  if(k===0)return [];
  if(k===1)return [0];
  const edge=Q[0][1];
  if(!Q.every((r,i)=>r.every((v,j)=>i===j||v===edge)))return findInduced(Q,A,check);
  const adj=A.map((r,i)=>r.reduce((m,v,j)=>i!==j&&v===edge?m|(1n<<BigInt(j)):m,0n));
  const bitIndex=b=>b.toString(2).length-1;
  // Colour the remaining compatibility graph using independent classes.
  // Reverse colour order: a prefix with c colours cannot contain a
  // clique of size > c. Each recursion keeps only common neighbours.
  function colours(P){
    const vertices=[],bounds=[];let left=P,c=0;
    while(left){
      c++;let available=left;
      while(available){
        check();const b=available&-available,v=bitIndex(b);
        vertices.push(v);bounds.push(c);left^=b;
        available&=~(b|adj[v]);
      }
    }
    return {vertices,bounds};
  }
  function rec(P,chosen){
    check();const need=k-chosen.length;
    if(!need)return chosen;
    if(count(P)<need)return null;
    if(need===1)return [...chosen,bitIndex(P&-P)];
    const {vertices,bounds}=colours(P);
    for(let i=vertices.length-1;i>=0;i--){
      check();if(bounds[i]<need)return null;
      const v=vertices[i],b=1n<<BigInt(v);
      const result=rec(P&adj[v],[...chosen,v]);if(result)return result;
      P^=b;
    }
    return null;
  }
  return rec((1n<<BigInt(n))-1n,[]);
}
