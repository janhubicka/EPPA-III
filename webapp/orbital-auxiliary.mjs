// Exact orbit-level dualization of maximal selections. Canonical keys need
// only distinguish ambient set orbits; they need not be minimum bit masks.
import {fromMask,count} from './core.mjs';
export class AuxiliaryBudget extends Error{}
const require=(ok,msg)=>{if(!ok)throw Error(msg);};

export function downwardProfile(n,maxima,keyBatch,{maxOrbits=10000,maxQueries=300000,deadlineMs=20000,computeObstacles=true}={}){
  require(maxima.length>0&&maxima.every(S=>typeof S==='bigint'&&S>0n&&S<(1n<<BigInt(n))),'Invalid maximal selections');
  let queried=0;const start=Date.now(),cache=new Map();
  function tick(k){queried+=k;if(queried>maxQueries||Date.now()-start>deadlineMs)throw new AuxiliaryBudget('Profile budget exceeded');}
  function keys(xs){
    tick(xs.length);
    const fresh=[...new Set(xs)].filter(S=>!cache.has(S));
    if(fresh.length){const ks=keyBatch(fresh);require(ks.length===fresh.length,'Wrong canonical orbit response');fresh.forEach((S,i)=>cache.set(S,ks[i]));}
    return xs.map(S=>cache.get(S));
  }
  function levels(){return Array.from({length:n+1},()=>new Map());}
  const positive=levels(),bad=levels(),full=(1n<<BigInt(n))-1n;
  let np=0,nb=0;
  function put(table,S,k,good){
    const level=table[count(S)];
    if(level.has(k))return;
    level.set(k,S);
    if(good)np++;else nb++;
    if(np+nb>maxOrbits)throw new AuxiliaryBudget('Too many subset orbits');
  }
  keys(maxima).forEach((k,i)=>put(positive,maxima[i],k,true));
  // Every positive orbit contains a deletion of a representative of a
  // larger positive orbit unless it is already one of the maximal ones.
  for(let size=n;size>=1;size--){
    const del=[];
    for(const S of positive[size].values())for(let b=S;b;b&=b-1n)del.push(S^(b&-b));
    keys(del).forEach((k,i)=>put(positive,del[i],k,true));
  }
  require(positive[0].size===1,'Missing empty selection');
  if(computeObstacles)for(let size=1;size<=n;size++){
    const candidates=new Map(),ext=[];
    for(const S of positive[size-1].values())for(let b=full^S;b;b&=b-1n)ext.push(S|(b&-b));
    keys(ext).forEach((k,i)=>{if(!positive[size].has(k)&&!candidates.has(k))candidates.set(k,ext[i]);});
    // Every minimal negative orbit has a positive one-vertex deletion.
    // All deletions must be positive. No enumeration of labelled copies.
    // Batch marked canonicalization for large permutation groups.
    const tests=[...candidates];
    for(let offset=0;offset<tests.length;offset+=256){
      const batch=tests.slice(offset,offset+256),del=batch.flatMap(([,S])=>{
        const out=[];for(let b=S;b;b&=b-1n)out.push(S^(b&-b));return out;
      }),dk=keys(del);
      require(dk.length===batch.length*size,'Incorrect deletion batch');
      for(const [i,[k,S]] of batch.entries())if(dk.slice(i*size,(i+1)*size).every(x=>positive[size-1].has(x)))put(bad,S,k,false);
    }
  }
  const ps=positive.flatMap(x=>[...x.values()]),bs=bad.flatMap(x=>[...x.values()]);
  const ids=new Map();for(const [i,S] of ps.entries())ids.set(keys([S])[0],i);
  const deletionParents=ps.map(S=>{const del=[];for(let b=S;b;b&=b-1n)del.push(S^(b&-b));
    const indices=[...new Set(keys(del).map(k=>ids.get(k)))];
    require(indices.every(Number.isInteger),'Positive orbit lacks a deletion parent');return indices;});
  return {positive:ps,obstacles:bs,deletionParents,queried,uniqueQueries:cache.size};
}
