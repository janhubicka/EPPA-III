import assert from 'node:assert/strict';
import {performance} from 'node:perf_hooks';
import {graphLayout,routeGraphEdges,triangularPrismPoints} from './layouts.mjs';
import {decode,edgeList} from './core.mjs';
function complete(n){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i!==j));}
function edges(n){return Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>[j,i])).flat();}
function point(P,r,t){
  const a=P[r.u],b=P[r.v],l=Math.hypot(b.x-a.x,b.y-a.y)||1,s=1-t;
  const h=3*s*t*(s*r.b1+t*r.b2);
  return {x:a.x+(b.x-a.x)*t-(b.y-a.y)*h/l,y:a.y+(b.y-a.y)*t+(b.x-a.x)*h/l};
}
function validate(P,E,R,radius){
  assert.equal(R.length,E.length);
  for(const [i,r] of R.entries()){
    assert.deepEqual([r.u,r.v],E[i]);for(const [t,v] of [[0,r.u],[1,r.v]]){const p=point(P,r,t);assert(Math.hypot(p.x-P[v].x,p.y-P[v].y)<1e-8,'changed endpoints');}
    assert.equal(r.curved,typeof r.path==='string');
    if(r.curved){assert(r.path.startsWith('M ')&&r.path.includes(' C '));assert(Math.max(Math.abs(r.b1),Math.abs(r.b2))>=24);}
    if(r.clear)for(let k=0;k<=256;k++){
      const p=point(P,r,k/256);
      assert(p.x>=0&&p.x<=320&&p.y>=0&&p.y<=260,'clipped certified route');
      for(const [j,v] of P.entries())if(j!==r.u&&j!==r.v)assert(Math.hypot(p.x-v.x,p.y-v.y)>=radius+4.9,'certified curve hits vertex');
    }
  }
}
let P=[{x:30,y:100},{x:120,y:100},{x:230,y:100},{x:180,y:100}];
let E=[[0,1],[1,2],[0,2],[0,3],[2,3]],R=routeGraphEdges(P,E);
assert(!R[0].curved&&R[1].curved&&R[2].curved&&R[3].curved&&!R[4].curved);
assert(R.every(r=>r.clear));assert.notEqual(R[2].path,R[3].path);
validate(P,E,R,5.6);
P=P.map((p,i)=>i===1||i===3?{x:p.x,y:160}:p);
R=routeGraphEdges(P,E);assert(!R[2].curved);
validate(P,E,R,5.6);
for(const n of [6,9,16,25,36]){
  P=graphLayout(complete(n),'grid').points;E=edges(n);const radius=n>20?4.3:5.6,t=performance.now();
  R=routeGraphEdges(P,E,{radius});const ms=performance.now()-t;
  validate(P,E,R,radius);
  assert(R.some(r=>r.curved));assert(R.some(r=>!r.curved));
  assert.deepEqual(R,routeGraphEdges(P,E,{radius}),'unstable geometry');
  if(n<=36){const moved=P.map((p,i)=>i===1?{x:p.x,y:p.y+7}:p),start=performance.now();const fast=routeGraphEdges(moved,E,{radius,fast:true,previousRoutes:R});validate(moved,E,fast,radius);console.log('EDGE_ROUTING_DRAG',JSON.stringify({order:n,ms:Math.round((performance.now()-start)*10)/10,curved:fast.filter(r=>r.curved).length}));}
  console.log('EDGE_ROUTING_GRID',JSON.stringify({order:n,edges:E.length,curved:R.filter(r=>r.curved).length,unresolved:R.filter(r=>!r.clear).length,ms:Math.round(ms*10)/10}));
}
// Real catalogue prism, including the precise manuscript two-row layout.
// The planar automatic choice must win over the old template.
const A=decode('EUxo'),prismEdges=edgeList(A),oldTemplate=[{x:50,y:100},{x:100,y:100},{x:150,y:100},{x:50,y:50},{x:100,y:50},{x:150,y:50}];
assert(triangularPrismPoints(A));
assert(!triangularPrismPoints(decode('EEh_')));
const planar=graphLayout(A,'auto',{template:oldTemplate});
assert.equal(planar.method,'Planar triangular prism');
for(const kind of ['auto','grid','rows','circle','blocks','force']){
  const P=graphLayout(A,kind,{template:oldTemplate,blocks:[[0,3],[1,4],[2,5]]}).points;
  const R=routeGraphEdges(P,prismEdges,{radius:5.6});assert(R.every(r=>r.clear),'prism route failed: '+kind);validate(P,prismEdges,R,5.6);
  if(kind==='auto')assert(R.every(r=>!r.curved),'planar prism unnecessarily bent');
}
console.log('PRISM_EXACT_GEOMETRY all layout modes passed');
console.log('Edge routing: exact edge identities, obstructed segments, non-obstructed segments, deterministic lanes, drag recomputation and certified cubic clearance passed.');
