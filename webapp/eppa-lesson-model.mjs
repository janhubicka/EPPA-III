// Exact labelled examples; not artist's impressions of the graphs.
import {decode,induced,vertices,validGenerator,edgeList} from './core.mjs';
export const examples={
  cycle:{
    code:'DUW',selection:[0,2,4],domain:[0,2],image:[2,4],
    extension:[2,3,4,0,1],labels:['0','1','2','3','4'],
    outer:[0,2,4,1,3],inner:[],
    prompt:'The two marked edges are isomorphic. Can the rest of B follow along?',
    answer:'Yes. Rotating the pentagon by one step preserves every edge and nonedge and sends 0 to 2 and 2 to 4. The remaining three images are now shown.',
    reveal:'Reveal the full automorphism',hide:'Show only the partial map'
  },
  petersen:{
    code:'IsP@OkWHG',selection:[2,3,5,8],domain:[5,2,8],image:[5,2,3],
    extension:null,labels:['25','34','13','14','15','12','24','35','23','45'],
    outer:[0,1,4,6,2],inner:[3,5,8,7,9],
    prompt:'The triples have exactly the same induced graph. What can the rest of B tell us?',
    answer:'No extension: 45 is a common neighbour of all three domain vertices, but the image triple has no common neighbour. An automorphism of B would preserve this count.',
    reveal:'Look for a common neighbour',hide:'Hide the common-neighbour test'
  }
};
export function commonNeighbours(B,S){return vertices(B).filter(v=>S.every(u=>B[v][u]));}
export function isPartial(B,D,E){
  return D.length===E.length&&new Set(D).size===D.length&&new Set(E).size===E.length&&
    D.every((u,i)=>D.every((v,j)=>B[u][v]===B[E[i]][E[j]]));
}
export function checked(name){
  const e=examples[name],B=decode(e.code),n=B.length,S=e.selection;
  if(e.labels.length!==n||new Set(e.labels).size!==n||new Set([...e.outer,...e.inner]).size!==n||
     [...e.outer,...e.inner].length!==n||!e.domain.every(v=>S.includes(v))||!e.image.every(v=>S.includes(v))||
     !isPartial(B,e.domain,e.image))throw Error('Invalid lesson example');
  const source=commonNeighbours(B,e.domain),target=commonNeighbours(B,e.image);
  if(e.extension!==null){
    if(!validGenerator(B,e.extension)||!e.domain.every((v,i)=>e.extension[v]===e.image[i]))throw Error('Invalid full extension');
  }else if(source.length===target.length){throw Error('Missing obstruction');}
  return {...e,B,A:induced(B,S),source,target};
}
export function coordinates(e){
  const P=[],ring=(seq,r)=>seq.forEach((v,i)=>{
    const t=2*Math.PI*i/seq.length-Math.PI/2;
    P[v]={x:160+r*Math.cos(t),y:135+r*Math.sin(t)};
  });
  ring(e.outer,102);ring(e.inner,47);return P;
}
