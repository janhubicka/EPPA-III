// Compressed pattern table for both positive and minimal negative selections.
// No graph-dependent type is inferred from a group action alone.
import {fromMask,count} from './core.mjs';
import {pairPos,bit} from './orbital-recipes.mjs';
const require=(ok,msg)=>{if(!ok)throw Error(msg);};
export function selectionPattern(a,S,positive){
  const v=fromMask(S,a.n),orbitals=[...new Set(v.flatMap((x,i)=>v.slice(0,i).map(y=>a.ids[pairPos(x,y)])))].sort((x,y)=>x-y);
  require(v.length&&orbitals.length<=(positive?2:v.length>=5?2:3),'Pair-orbital bound violated');
  const codes=[];
  for(let c=0;c<(1<<orbitals.length);c++){
    if(positive&&orbitals.length===2&&(c===0||c===3)){codes.push(null);continue;}
    let g=String.fromCharCode(63+v.length),b=0,k=0;
    for(let j=1;j<v.length;j++)for(let i=0;i<j;i++){
      const p=orbitals.indexOf(a.ids[pairPos(v[i],v[j])]);require(p>=0,'Missing pair orbital');
      b=2*b+((c>>p)&1);if(++k===6){g+=String.fromCharCode(63+b);b=k=0;}
    }
    if(k)g+=String.fromCharCode(63+(b<<(6-k)));codes.push(g);
  }
  return {mask:S.toString(16),size:v.length,orbitals,codes};
}
export function patternType(p,m){
  let c=0;
  for(const [i,o] of p.orbitals.entries())if(bit(m,o))c|=1<<i;
  const t=p.types[c];require(Number.isInteger(t)&&t>=0,'Invalid actual orbital colouring');return t;
}
// Precompute a strictness predicate. Only positive/negative orbits of
// the same size can interact. Pairs admit an especially cheap bit formula.
export function strictCounter(profile){
  const p=profile.positive,b=profile.obstacles;
  const bySize=new Map();
  for(const x of p){if(!bySize.has(x.size))bySize.set(x.size,[]);bySize.get(x.size).push(x);}
  let always=0,positivePair=0n,negativePair=0n;
  const other=[];
  for(const x of b){
    if(!bySize.has(x.size)){always++;continue;}
    if(x.size===2){require(x.orbitals.length===1,'Bad pair');negativePair|=1n<<BigInt(x.orbitals[0]);}
    else other.push(x);
  }
  if(negativePair)for(const x of bySize.get(2)){require(x.orbitals.length===1,'Bad positive pair');positivePair|=1n<<BigInt(x.orbitals[0]);}
  const usedSizes=new Set(other.map(x=>x.size)),good=p.filter(x=>usedSizes.has(x.size));
  const numPair=b.filter(x=>x.size===2&&bySize.has(2)).length;
  require(count(negativePair)===numPair,'Duplicate negative pair orbital');
  if(positivePair)require(count(positivePair)===bySize.get(2).length,'Duplicate positive pair orbital');
  return m=>{
    let total=always;
    if(negativePair){
      if(!(m&positivePair))total+=count(m&negativePair);
      if(!(~m&positivePair))total+=count(~m&negativePair);
    }
    if(other.length){
      const positive=new Set(good.map(x=>patternType(x,m)));
      for(const x of other)if(!positive.has(patternType(x,m)))total++;
    }
    return total;
  };
}
export function reconstructObstacles(profile,m,types){
  const positive=new Map();
  for(const p of profile.positive){const t=patternType(p,m);if(!positive.has(t))positive.set(t,p.mask);}
  return profile.obstacles.map(p=>{const t=patternType(p,m),good=positive.get(t);
    return {mask:p.mask,canonical_graph6:types[t],strict:good===undefined,...(good!==undefined?{positive_mask:good}:{})};
  });
}
