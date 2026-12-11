// Compute coherent EPPA from the ambient set action, not from the graph's
// colouring or its obstacle profile. Each marked maximal orbit is resolved
// once across all profiles using this action, with exact hereditary checks.
import assert from 'node:assert/strict';
import {downwardProfile,AuxiliaryBudget} from '../webapp/orbital-auxiliary.mjs';
import {canonicalSelection} from '../webapp/orbital-recipes.mjs';
import {certifySmallActionCoherence} from '../webapp/coherence-action-certificate.mjs';
import {sharedCoherence} from './shared_coherence.mjs';
import {fromMask,count,familyCoherence} from '../webapp/core.mjs';
function cluster(A,comp=false){
  // O(n^2) verification of equal clique components, independently of G.
  let size=null;const seen=new Set();
  for(let i=0;i<A.length;i++){
    if(seen.has(i))continue;
    const C=[];for(let j=0;j<A.length;j++)if(i===j||A[i][j]!==comp)C.push(j);
    if(size!==null&&size!==C.length)return false;size=C.length;
    const block=new Set(C);
    for(const u of C){
      if(seen.has(u))return false;seen.add(u);
      for(let j=0;j<A.length;j++)if(u!==j&&(A[u][j]!==comp)!==block.has(j))return false;
    }
  }
  return true;
}
export function makeActionCoherence(a,orbitKeys,{gapBudget=180000,gapTimeout=8000,limits={},now=()=>Date.now(),allowExpensive=()=>true}={}){
  const universal=certifySmallActionCoherence(a),results=new Map(),restriction=new Map(),representatives=new Map(),rawKeys=new Map(),marked=new Map();
  let fixedCode=null,gapSpent=0,checks=0,unknownBatches=0,keyBudgetFailed=false;
  const all=(1n<<BigInt(a.n))-1n;
  function keys(xs){
    if(a.all)return xs.map(x=>canonicalSelection(a,x).toString(16));
    const fresh=[...new Set(xs)].filter(x=>!rawKeys.has(x));
    if(fresh.length){
      const ks=orbitKeys(fixedCode,fresh);assert.equal(ks.length,fresh.length);
      for(const [i,S] of fresh.entries()){
        const k=ks[i];rawKeys.set(S,k);if(!representatives.has(k))representatives.set(k,S);
      }
    }
    return xs.map(x=>rawKeys.get(x));
  }
  function lookup(maxima,graph){
    // The ordinary maximal witnesses are exact. Regular full actions have
    // only singletons and involution-swappable pairs as positive selections.
    if(a.mode===0){assert(maxima.every(S=>count(S)<=2));return maxima.map(()=>({status:'yes',complete:true}));}
    if(universal)return maxima.map(()=>({status:'yes',complete:true}));
    // Memoize maximal statuses by actual marked-set orbit. A fixed graph
    // with this exact full action makes native marked canonical keys
    // comparable even when the current host has a different colouring.
    if(keyBudgetFailed||(!a.all&&!allowExpensive()))return maxima.map(S=>results.get(rawKeys.get(S))??{status:'unknown',complete:false});
    if(fixedCode===null&&!a.all)fixedCode=graph().code;
    let ks;try{ks=keys(maxima);}catch(e){if(!(e instanceof AuxiliaryBudget))throw e;keyBudgetFailed=true;return maxima.map(()=>({status:'unknown',complete:false}));}
    const missing=[];
    for(let i=0;i<ks.length;i++)if(!results.has(ks[i]))missing.push([ks[i],maxima[i]]);
    // Split work by maximal orbit so a single difficult large selection or
    // timeout never prevents independent easy selections from being decided.
    if(missing.length){
      const {A}=graph(),homogeneous=cluster(A)||cluster(A,true);
      for(const [k,S] of missing){
        if(results.has(k))continue;
        if(homogeneous||familyCoherence(A,fromMask(S,a.n))){
          results.set(k,{status:'yes',complete:true});continue;
        }
        if(!allowExpensive()&&(!a.all||count(S)>6)){results.set(k,{status:'unknown',complete:false});continue;}
        try{
          const q=downwardProfile(a.n,[S],keys,{maxOrbits:16000,maxQueries:450000,deadlineMs:35000,...limits,computeObstacles:false});
          const qKeys=keys(q.positive);
          // Canonical representatives keep the exact splitting cache shared
          // when different templates contain equivalent marked subsets.
          q.positive=q.positive.map((T,i)=>a.all?BigInt('0x'+qKeys[i]):representatives.get(qKeys[i]));
          const start=now(),r=sharedCoherence(a,A,q,restriction,{gap:allowExpensive()&&gapSpent<gapBudget,gapTimeout,maxGapSets:256});
          gapSpent+=now()-start;
          const i=qKeys.indexOf(k);assert(i>=0);
          const complete=!r.status.includes('unknown');
          for(const [j,T] of q.positive.entries()){
            if(!T)continue;
            const old=marked.get(T),v=r.status[j];
            assert(!old||old==='unknown'||v==='unknown'||old===v,'Inconsistent action-level coherence');
            if(!old||old==='unknown')marked.set(T,v);
          }
          // The selected maximal set and each proper descendant are now
          // checked. Store only the maximal result here; own restriction
          // results remain shared in the compact action-level cache.
          results.set(k,{status:r.status[i],complete});
          checks++;
        }catch(e){
          if(!(e instanceof AuxiliaryBudget))throw e;
          unknownBatches++;results.set(k,{status:'unknown',complete:false});
        }
        // The optional raw-key cache is bounded independently of the
        // durable canonical representative/splitting dictionaries.
        if(rawKeys.size>250000)rawKeys.clear();
      }
    }
    return ks.map(k=>{const r=results.get(k);assert(r);return r;});
  }
  return {lookup,universal,marked:()=>[...marked].map(([S,status])=>[S.toString(16),status]),stats:()=>({checks,unknownBatches,gapSpent,maximalOrbits:results.size,restrictionOrbits:restriction.size})};
}
