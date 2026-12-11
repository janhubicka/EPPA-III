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

// When every nonidentity element fixes at most two points, the only
// potentially nontrivial restriction kernels are on pairs. Their image is
// either trivial or C2, and a section exists iff an involutive swap exists.
// This covers even dihedral actions as well as Frobenius actions.
export function certifySmallActionCoherence(a){
  if(a.n===1)return {method:'singleton'};
  const usual=certifyActionCoherence(a);if(usual)return usual;
  const G=a.all;if(!G)return null;
  const n=a.n,swap=new Set(),involutionSwap=new Set();
  for(const g of G){
    let fixed=0;for(let i=0;i<n;i++)if(g[i]===i)fixed++;
    if(fixed===n)continue;
    if(fixed>2)return null;
    const involution=g.every((v,i)=>g[v]===i);
    for(let i=0;i<n;i++)if(i<g[i]&&g[g[i]]===i){
      const k=i*n+g[i];swap.add(k);if(involution)involutionSwap.add(k);
    }
  }
  if([...swap].some(k=>!involutionSwap.has(k)))return null;
  return {method:'two-point-kernels-pair-swaps',groupOrder:G.length,pairSwaps:swap.size};
}
