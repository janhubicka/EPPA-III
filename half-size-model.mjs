import {decode,vertices,edgeList,validGenerator} from './core.mjs';
export const examples={
  third:{code:'H?bB@_W',cycle:[0,4,8,3,7,2,6,1,5],selection:[0,3,6]},
  quarter:{code:'G?qa`_',cycle:[0,4,1,6,3,7,2,5],selection:[0,3]}
};
export function checkedCycle(name){
  const e=examples[name],H=decode(e.code),n=H.length;
  if(e.cycle.length!==n||new Set(e.cycle).size!==n||e.cycle.some(v=>!Number.isInteger(v)||v<0||v>=n))
    throw Error('Invalid cycle labels');
  if(!H.every((r,u)=>r.every((adj,v)=>{
    const i=e.cycle.indexOf(u),j=e.cycle.indexOf(v);
    return adj===((i-j+n)%n===1||(j-i+n)%n===1);
  })))throw Error('The graph is not the specified cycle');
  if(e.selection.some(u=>!e.selection.every(v=>!H[u][v])))throw Error('Expected independent selection');
  return {...e,H};
}
export function cyclePoints(cycle){
  const P=[];cycle.forEach((v,i)=>{
    const t=-Math.PI/2+2*Math.PI*i/cycle.length;
    P[v]={x:160+104*Math.cos(t),y:135+104*Math.sin(t)};
  });return P;
}
export function matchingExperiment(k){
  const e=checkedCycle('quarter'),n=e.H.length;
  if(!Number.isInteger(k)||k<1||k>n)throw Error('Invalid selection size');
  const S=e.cycle.slice(0,k),selected=new Set(S);
  const pairs=e.cycle.slice(0,n/2).map((v,i)=>[v,e.cycle[i+n/2]]);
  const internal=pairs.filter(([u,v])=>selected.has(u)&&selected.has(v)).length;
  const crossing=pairs.filter(([u,v])=>selected.has(u)!==selected.has(v)).length;
  return {...e,selection:S,pairs,internal,crossing,k,outside:n-k,forced:k>n/2};
}
export function dihedral(cycle){
  const n=cycle.length,perms=[];
  for(const sign of [-1,1])for(let t=0;t<n;t++){
    const P=[];cycle.forEach((v,i)=>P[v]=cycle[(sign*i+t+n)%n]);perms.push(P);
  }
  return perms;
}
