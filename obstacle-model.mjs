import {decode,validGenerator} from './core.mjs';
import {cyclePoints,dihedral} from './half-size-model.mjs';
export const examples={
  strict:{code:'EEh_',cycle:[0,3,1,5,2,4],initial:3,expectedStrict:true},
  sensitive:{code:'FCp\x60_',cycle:[0,3,6,2,5,1,4],initial:3,expectedStrict:false}
};
export const selectionKey=S=>S.slice().sort((a,b)=>a-b).join(',');
export function shortestPath(H,start,goal){
  const q=[start],parent=new Map([[start,null]]);
  for(let i=0;i<q.length&&!parent.has(goal);i++){
    const u=q[i];
    for(let v=0;v<H.length;v++)if(H[u][v]&&!parent.has(v)){q.push(v);parent.set(v,u);}
  }
  if(!parent.has(goal))throw Error('No path in the cycle');
  const path=[];for(let v=goal;v!==null;v=parent.get(v))path.push(v);
  return path.reverse();
}
export function checkedObstacle(name){
  const e=examples[name],H=decode(e.code),n=H.length,cyc=e.cycle;
  if(cyc.length!==n||new Set(cyc).size!==n||cyc.some(v=>!Number.isInteger(v)||v<0||v>=n)||
     !H.every((r,u)=>r.every((a,v)=>{
       const i=cyc.indexOf(u),j=cyc.indexOf(v);
       return a===((i-j+n)%n===1||(j-i+n)%n===1);
     })))throw Error('Invalid labelled cycle');
  const group=dihedral(cyc);
  if(group.length!==2*n||!group.every(p=>validGenerator(H,p)))throw Error('Invalid cycle automorphisms');
  return {...e,H,n,group,allowed:Array.from({length:n-4},(_,i)=>i+3),points:cyclePoints(cyc)};
}
export function analyse(e,t){
  if(!e.allowed.includes(t))throw Error('Invalid position for the isolated vertex');
  const [u,v]=e.cycle,w=e.cycle[t],S=[u,v,w].sort((a,b)=>a-b);
  if(!e.H[u][v]||e.H[u][w]||e.H[v][w])throw Error('Not an edge plus an isolated vertex');
  const paths=[shortestPath(e.H,u,w),shortestPath(e.H,v,w)],distances=paths.map(p=>p.length-1);
  const good=distances[0]===distances[1];
  const swap=e.group.find(p=>p[u]===v&&p[v]===u&&p[w]===w)??null;
  if(good!==(swap!==null))throw Error('Reflection and distance tests disagree');
  const href='index.html?host='+encodeURIComponent(e.code)+'&vertices='+encodeURIComponent(selectionKey(S));
  return {t,u,v,w,S,paths,distances,good,swap,href};
}
