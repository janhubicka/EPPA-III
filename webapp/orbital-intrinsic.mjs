// Independent, bounded exact enumeration of intrinsic EPPA sets.
// This is group-relative: a colouring whose full Aut group is this action
// obtains exactly its ordinary EPPA maxima by compatibility + containment.
// A budget exception is NOT a negative result or a complete table.
import {fromMask,imageMask,mask,count} from './core.mjs';
import {canonicalSelection,regularMaxima,pairPos,lex,prepareTemplates,witnesses,require} from './orbital-recipes.mjs';
export class IntrinsicBudget extends Error{}
function types(a,S){
  const v=fromMask(S,a.n),o=new Set();
  for(let j=1;j<v.length;j++)for(let i=0;i<j;i++){
    o.add(a.ids[pairPos(v[i],v[j])]);if(o.size>2)return null;
  }
  return [...o].sort((a,b)=>a-b);
}
function masksOfMaps(a){
  const M=Array.from({length:a.n},()=>Array(a.n).fill(0n));
  for(let j=0;j<a.all.length;j++){
    const bit=1n<<BigInt(j),p=a.all[j];for(let i=0;i<a.n;i++)M[i][p[i]]|=bit;
  }
  return M;
}
export function intrinsicTester(a,{maxSteps=5_000_000,maxCandidates=500_000}={}){
  require(a.all&&a.all.length>0,'An explicitly closed small action is required');
  const possible=masksOfMaps(a),full=(1n<<BigInt(a.all.length))-1n;
  let steps=0,candidates=0;
  const tick=()=>{if(++steps>maxSteps)throw new IntrinsicBudget('Intrinsic partial-map budget exhausted');};
  function good(S){
    if(++candidates>maxCandidates)throw new IntrinsicBudget('Intrinsic candidate budget exhausted');
    const v=fromMask(S,a.n),k=v.length,domain=[],range=[];
    if(!types(a,S))return false;
    // Test every possible partial colour-preserving injection into S.
    // Carry exactly the group elements still extending it.
    function visit(i,used,allowed){
      tick();
      if(i===k)return true;
      if(!visit(i+1,used,allowed))return false; // omit v[i]
      const x=v[i];
      for(let j=0;j<k;j++){
        const flag=1n<<BigInt(j);if(used&flag)continue;
        const y=v[j];
        if(!domain.every((z,h)=>a.ids[pairPos(z,x)]===a.ids[pairPos(range[h],y)]))continue;
        const next=allowed&possible[x][y];
        if(!next)return false;
        domain.push(x);range.push(y);
        const ok=visit(i+1,used|flag,next);
        domain.pop();range.pop();if(!ok)return false;
      }
      return true;
    }
    return visit(0,0n,full);
  }
  return {good,tick,stats:()=>({steps,candidates})};
}
export function intrinsicTemplates(a,budget={}){
  require(a.all,'Intrinsic solver only handles explicitly closed groups');
  if(a.all.length===a.n){
    const was=a.mode;a.mode=0;
    try{return {masks:regularMaxima(a),positiveOrbits:null,steps:0,candidates:0,regular:true};}
    finally{a.mode=was;}
  }
  const check=intrinsicTester(a,budget),tested=new Map(),typesCache=new Map(),root=canonicalSelection(a,1n);
  const queue=[root],result=[];
  tested.set(root,true);typesCache.set(root,[]);
  for(const S of queue){
    const colours=typesCache.get(S);let extendsSame=false;
    for(let i=0;i<a.n;i++){
      check.tick();const bit=1n<<BigInt(i);if(S&bit)continue;
      const T=canonicalSelection(a,S|bit);
      let c=typesCache.get(T);
      if(c===undefined){c=types(a,T);typesCache.set(T,c);}
      if(c===null)continue;
      let good=tested.get(T);
      if(good===undefined){good=check.good(T);tested.set(T,good);if(good)queue.push(T);}
      // The one-orbital maximal sets must remain in the table even when
      // some 2-orbital extension is intrinsically good: the latter may
      // be incompatible with a later edge/nonedge colouring.
      if(good&&(colours.length===0||c.length===colours.length))extendsSame=true;
    }
    if(!extendsSame)result.push(S);
  }
  return {masks:result.sort(lex),positiveOrbits:queue.length,...check.stats(),regular:false};
}
export function intrinsicOracle(a,m,budget){
  if(a.mode===0)return regularMaxima(a);
  const t=intrinsicTemplates(a,budget),old=a.mode;
  // A test helper for closed actions. It uses exactly the same filtering
  // rule as a decoded action template, but derives the table without
  // inspecting a single graph's maximal-witness list.
  a.mode=1;
  const templates=a.templates,prepared=a.prepared;
  try{a.templates=t.masks;a.prepared=prepareTemplates(a,t.masks);return witnesses(a,m);}
  finally{a.mode=old;a.templates=templates;a.prepared=prepared;}
}
