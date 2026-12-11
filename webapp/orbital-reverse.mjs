// Exact, factorized reverse type dictionary for semantic orbital archives.
import {fromMask,count} from './core.mjs';
import {usedOrbitals,pairPos,bit,regularMaxima,sortedUnique,witnesses} from './orbital-recipes.mjs';
const require=(ok,msg)=>{if(!ok)throw Error(msg);};

export function selectionPatterns(a,S){
  const o=usedOrbitals(S,a),v=fromMask(S,a.n),codes=[];
  require(v.length>0&&o.length<=2,'Invalid positive selection');
  // A positive set with two distinct pair orbitals must separate their
  // colours. One-colour and singleton patterns have no such restriction.
  for(let c=0;c<(1<<o.length);c++){
    if(o.length===2&&(c===0||c===3)){codes.push(null);continue;}
    let g=String.fromCharCode(63+v.length),b=0,k=0;
    for(let j=1;j<v.length;j++)for(let i=0;i<j;i++){
      const pos=o.indexOf(a.ids[pairPos(v[i],v[j])]);
      require(pos>=0,'Missing pair orbital');
      b=2*b+((c>>pos)&1);if(++k===6){g+=String.fromCharCode(63+b);b=k=0;}
    }
    if(k)g+=String.fromCharCode(63+(b<<(6-k)));
    codes.push(g);
  }
  return {mask:S.toString(16),size:v.length,orbitals:o,codes};
}
export function actionMasks(a){
  return a.mode===0?regularMaxima(a):a.mode===1?sortedUnique(a.templates):sortedUnique(a.lists.flat());
}
export function patternType(p,m,complement=false){
  let x=0;
  for(const [i,o] of p.orbitals.entries())if(bit(m,o)!==complement)x|=1<<i;
  const t=p.types[x];require(Number.isInteger(t)&&t>=0,'Positive recipe violates the reverse dictionary');
  return t;
}
export function actionPatternMap(rows){
  const out=new Map(rows.map(p=>[p.mask,p]));
  require(out.size===rows.length,'Duplicate reverse selection mask');return out;
}
export function recipeTypes(a,m,wsId,patterns,complement=false){
  return witnesses(a,m,wsId).map(S=>{
    const p=patterns.get(S.toString(16));require(p,'Missing positive selection recipe');
    return patternType(p,m,complement);
  });
}
// These are types of MAXIMAL selections, not all induced graphs. Heredity
// makes their induced-subgraph closure the exact ordinary reverse relation.
// A caller computes query-type matches with exact induced containment; a
// budget failure must remain unknown. No graph6 hash is an isomorphism test.
export function matchRecipe(a,m,wsId,patterns,matched,complement=false){
  return recipeTypes(a,m,wsId,patterns,complement).some(t=>matched.has(t));
}
