// Exact universal coherence test for an ambient action. If each nonidentity
// group element fixes at most one point, the pointwise stabilizer of every
// subset of size >= 2 is trivial. Thus its setwise restriction is injective,
// hence splits onto its image. Singletons have trivial image. For an EPPA
// selection the restriction criterion then gives coherent EPPA.
// Pair-transitive full graph actions instead force the host to be complete
// or empty, where every partial permutation has a coherent extension.
import {closeAction} from './orbital-recipes.mjs';
export function certifyActionCoherence(a){
  if(a.pairs.length===1)return {method:'homogeneous-pair-orbit',pairOrbitals:1};
  const all=a.all??closeAction(a.n,a.gs,a.n*(a.n-1));
  if(!all)return null;
  let maxFixed=0;
  for(const g of all){
    let f=0;for(let i=0;i<a.n;i++)if(g[i]===i)f++;
    if(f===a.n)continue;
    if(f>1)return null;
    maxFixed=Math.max(maxFixed,f);
  }
  return {method:'trivial-two-point-stabilizers',pairOrbitals:a.pairs.length,groupOrder:all.length,maxNonidentityFixedPoints:maxFixed};
}
