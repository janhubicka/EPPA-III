// Exact graph6 lookup in an action-coordinate archive. The backend must
// return generators of the FULL graph automorphism group and a canonical
// orbital-incidence partition (same canonicalizer as the archive builder).
import {decode,encode,validGenerator} from './core.mjs';
import {require,identity,inverse,compose,orbitals,transportPartition,permutation,pairPos,graphMask,bit} from './orbital-recipes.mjs';
import {relabel} from './compact-pairs.mjs';

function moveMask(m,p){let x=0n;for(let i=0;i<p.length;i++)if(bit(m,i))x|=1n<<BigInt(p[i]);return x;}

export async function lookupGraph6(reader,graph6,backend,{cap=100000}={}){
  require(Number.isSafeInteger(cap)&&cap>=1,'Invalid lookup budget');
  const A=decode(graph6),code=encode(A),n=A.length;
  if(n!==reader.manifest.order)return {status:'not-found',reason:'Different order'};
  if(A.some(row=>row.filter(Boolean).length!==A[0].filter(Boolean).length))return {status:'not-found',reason:'Not regular'};
  const gs=await backend.generators(code);
  require(Array.isArray(gs)&&gs.every(g=>validGenerator(A,g)),'Invalid graph automorphism generators');
  const orbit=[0],seenVertices=new Set(orbit);
  for(const u of orbit)for(const g of gs)if(!seenVertices.has(g[u])){seenVertices.add(g[u]);orbit.push(g[u]);}
  if(orbit.length!==n)return {status:'not-found',reason:'Not vertex-transitive'};
  const part=orbitals(n,gs),c=await backend.canonicalize(n,part.pairs.length,part.key);
  require(c&&permutation(c.vertices,n)&&typeof c.key==='string'&&Array.isArray(c.normalizer)&&transportPartition(part.ids,c.vertices)===c.key,'Invalid canonical partition');
  for(const [p,q] of c.normalizer){
    require(permutation(p,n)&&permutation(q,part.pairs.length),'Invalid normalizer permutation');
    for(let j=1;j<n;j++)for(let i=0;i<j;i++)require(c.key.charCodeAt(pairPos(p[i],p[j]))-63===q[c.key.charCodeAt(pairPos(i,j))-63],'Normalizer does not preserve orbital partition');
  }
  const action=reader.actions.findIndex(a=>a.key===c.key);
  if(action<0)return {status:'not-found',reason:'Action absent from archive'};
  const a=reader.actions[action],m=graphMask(a,code,c.vertices),all=(1n<<BigInt(a.pairs.length))-1n;
  // Traverse each induced mask once. A vertex permutation is retained so
  // returned selections can be transported back to the original query.
  for(const complement of [false,true]){
    const id=await reader.recipeId(action,(complement?all^m:m).toString(16),complement);
    if(id!==null){const record=await reader.detail(id);require(relabel(code,c.vertices)===record.host_graph6,'Returned direct graph6 isomorphism failed');return {status:'found',id,archiveToQuery:c.vertices,queryToArchive:inverse(c.vertices),examined:1};}
  }
  const todo=[{m,p:identity(n)}],seen=new Set([m]);
  let truncated=false;
  for(const u of todo)for(const [p,q] of c.normalizer){
    const next=moveMask(u.m,q);if(seen.has(next))continue;
    if(seen.size===cap){truncated=true;continue;}
    seen.add(next);todo.push({m:next,p:compose(p,u.p)});
  }
  // Batch all candidate masks per compressed block. This avoids fetching
  // the same block thousands of times during a large normalizer orbit.
  const candidates=todo.flatMap((u,i)=>[{mask:u.m,tag:2*i},{mask:all^u.m,tag:2*i+1}]);
  const hit=await reader.findRecipeCandidates(action,candidates);
  if(!hit)return truncated?{status:'unresolved',reason:'Normalizer lookup budget exhausted',examined:seen.size}:{status:'not-found',reason:'Graph absent from archive',examined:seen.size};
  const complement=Boolean(hit.tag%2),u=todo[Math.floor(hit.tag/2)],p=inverse(u.p),archiveToQuery=p.map(i=>c.vertices[i]);
  const id=reader.recordId(hit.group,complement);require(id!==null,'Invalid singleton orientation');const record=await reader.detail(id);
  require(relabel(code,archiveToQuery)===record.host_graph6,'Returned graph6 isomorphism failed');
  return {status:'found',id,archiveToQuery,queryToArchive:inverse(archiveToQuery),examined:seen.size};
}

