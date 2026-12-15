import assert from 'node:assert/strict';
import {createResearchDirector} from './eppa-launch-research.mjs';
import {CABARET_COUNTS,drawResearchCampus,drawCabaret,campusGuests,openingCrewAt,drawRocketGuest} from './eppa-launch-cabaret.mjs';
import {simulation,graphTemplate,publicationPhase} from './eppa-launch.mjs';
assert.equal(publicationPhase(3,1,0,25),"pending");
assert.equal(publicationPhase(3,1,28.99,25),"pending");
assert.equal(publicationPhase(3,1,29,25),"announced");
assert.equal(publicationPhase(3,1,36.99,25),"announced");
assert.equal(publicationPhase(3,1,37,25),"published");
assert.equal(publicationPhase(3,2,0,20),"published");
assert.equal(publicationPhase(4,1,0,20),"published");
assert.deepEqual(CABARET_COUNTS,{math:16,joke:61});
// Exercise every scene at several animation phases without a browser.
// In particular the old fallback scenes must not swallow new indices.
const titles=new Set();
for(const W of [360,1200])for(const kind of ['math','joke'])for(let index=0;index<CABARET_COUNTS[kind];index++){
  for(const age of [42.1,44,47,50,52.2]){
    let depth=0;const strings=[];
    const dummy=()=>{};
    const ctx=new Proxy({save(){depth++},restore(){assert(depth>0);depth--},
      measureText(s){return {width:String(s).length*6}}},{
      get(o,key){return key in o?o[key]:dummy}
    });
    const world={W,H:700,ground:645,t:age,age,researchStart:42,assemblyStart:94,
      volume:3,research:{order:Array(5).fill({kind,index})}};
    const finite=(...v)=>assert(v.every(Number.isFinite));
    drawCabaret(ctx,world,{line:(x,y,a,b)=>finite(x,y,a,b),poly:p=>p.forEach(q=>finite(...q)),
      circle:(x,y,r)=>{finite(x,y,r);assert(r>=0)},text:(s,x,y,z)=>{finite(x,y,z);assert(z>0);strings.push(s)},
      roman:n=>String(n),graphTemplate});
    assert.equal(depth,0,'Unbalanced canvas state');
    assert(strings.length>1);
    if(W===360&&age===44){assert(!titles.has(strings[0]),strings[0]);titles.add(strings[0]);}
  }
}
assert.equal(titles.size,77);
assert(!titles.has("Malá Strana versus Karlín"),"Temporarily disabled sketch reached the public deck");
assert(titles.has("Jumbík's UPS firewall"),"Neighbouring sketch must remain enabled");
// Cross-check the exact illustrative graph data.
const tri=graphTemplate("Triangular T(5)");
assert.equal(tri.points.length,10);assert.equal(tri.edges.length,30);
const sch=graphTemplate("Schläfli"),a=[0,1,2,3,4],b=[6,7,8,11,24];
const adj=(i,j)=>sch.edges.some(([x,y])=>x===i&&y===j||x===j&&y===i);
for(const c of [a,b])for(const i of c)for(const j of c)if(i!==j)assert(adj(i,j));
assert.equal(a.flatMap(i=>b.filter(j=>adj(i,j))).length,6);
assert.deepEqual(sch.points.map((_,i)=>i).filter(i=>a.every(j=>adj(i,j))),[5]);
assert.equal(sch.points.map((_,i)=>i).filter(i=>b.every(j=>adj(i,j))).length,0);
// Verify the new diagrams against the exact cubic-surface model.
// Independent graph6 decoding + degree-filtered induced isomorphism search.
const N=sch.points.map((_,i)=>i).filter(i=>adj(0,i)), B=sch.points.map((_,i)=>i).filter(i=>i!==0&&!adj(0,i));
const countEdges=S=>sch.edges.filter(([a,b])=>S.includes(a)&&S.includes(b)).length;
assert.deepEqual(N,[1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26]);
assert.deepEqual(B,[7,8,9,10,11,12,13,14,15,16]);
assert.equal(countEdges(N),80);assert.equal(countEdges(B),40);
for(const v of N)assert.equal(N.filter(j=>adj(v,j)).length,10);
for(const v of B)assert.equal(B.filter(j=>adj(v,j)).length,8);
const pairs=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
const T=Array.from({length:15},(_,i)=>12+i);
assert.equal(countEdges(T),60);
for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)assert.equal(adj(T[i],T[j]),pairs[i].some(x=>pairs[j].includes(x)));
const H=N.filter(v=>v!==1&&v!==6).concat(7);
assert.equal(H.length,15);assert.equal(countEdges(H),66);assert(!adj(1,6));
const g6=String.raw`N]~~tIjdSfk\ZXTVjTw`,bits=[...g6.slice(1)].flatMap(c=>Array.from({length:6},(_,i)=>((c.charCodeAt(0)-63)>>(5-i))&1));
const M=Array.from({length:15},()=>Array(15).fill(0));let l=0;
for(let j=1;j<15;j++)for(let i=0;i<j;i++)M[i][j]=M[j][i]=bits[l++];
const deg=M.map(r=>r.reduce((a,b)=>a+b,0)),order=deg.map((_,i)=>i).sort((i,j)=>deg[j]-deg[i]),hdeg=H.map(i=>H.filter(j=>adj(i,j)).length);
const match=[],used=new Set();
function iso(k){
 if(k===15)return true;
 const a=order[k];for(let b=0;b<15;b++)if(!used.has(b)&&deg[a]===hdeg[b]&&order.slice(0,k).every(c=>!!M[a][c]===adj(H[b],H[match[c]]))){
   match[a]=b;used.add(b);if(iso(k+1))return true;used.delete(b);
 }return false;
}
assert(iso(0),'The illustrated surgery must be isomorphic to the manuscript graph6 08');
const TN=T.filter(v=>adj(12,v)),TB=T.filter(v=>v!==12&&!adj(12,v));
assert.equal(TN.length,8);assert.equal(TB.length,6);assert.equal(countEdges(TN),16);assert.equal(countEdges(TB),12);
// Across a complete shuffled deck, all new scene indices are reachable.
const deck=createResearchDirector(401,1200,CABARET_COUNTS);
const seen={math:new Set(),joke:new Set()};
for(let v=3;v<24;v++){
  const p=deck.next(42,94,910,v);
  assert.equal(p.order.filter(x=>x.kind==='math').length,2);
  assert.equal(p.order.filter(x=>x.kind==='joke').length,3);
  for(const s of p.order)seen[s.kind].add(s.index);
}
assert.equal(seen.math.size,16);assert.equal(seen.joke.size,61);
for(const W of [360,700,1200,1800])for(let seed=0;seed<16;seed++){
  const director=createResearchDirector(seed,W,CABARET_COUNTS);
  const p=director.next(42,94,W*.76,3);
  assert(p.visitor.begin>=60);
  assert.equal(p.visitorAt(59.999),null);
  assert.equal(p.visitorAt(94),null);
  const v=p.visitorAt(p.visitor.begin+(p.visitor.end-p.visitor.begin)*.58);
  assert(v.speak&&!v.walking&&v.x>0&&v.x<W);
  assert(p.visitorAt(p.visitor.begin+.01).walking);
  assert(p.visitorAt(p.visitor.end-.01).walking);
  assert.equal(new Set(p.antics.map(x=>x.kind)).size,2);
  for(const e of p.antics){
    assert(e.end<=94&&(e.end<=p.visitor.begin||e.begin>=p.visitor.end));
    const mid=(e.begin+e.end)/2,g=p.anticAt(mid);
    assert.equal(g.kind,e.kind);
    for(let i=0;i<5;i++){const q=p.position(i,mid);assert(q.x>=18&&q.x<=W-20);}
    if(e.kind==='proofreading'){
      assert(g.chase);
      const q=p.position(0,mid),other=p.position(1,mid);
      assert((other.x-q.x)*g.direction>20);
    }else assert(p.anticAt(e.begin+(e.end-e.begin)*.85).tame>.9);
  }
  assert.equal(p.anticAt(94),null);
}
// Guests enter smoothly, board before ignition, and fly with the rocket.
const guestSeen={stars:false,ride:false,max:false,board:false};
for(const W of [360,800,1200])for(let seed=0;seed<12;seed++){
 const w=simulation(W,700,seed);
 const initial=openingCrewAt(w,0);assert(initial.x>W&&initial.running);
 let lastX=initial.x,hasEntered=false;
 for(let k=0;k<2200;k++){
   w.step(.1);
   if(w.age<w.rolloutStart){
     const e=openingCrewAt(w,0);
     assert(Math.abs(e.x-lastX)<150);lastX=e.x;
     if(e.x<W&&e.running)hasEntered=true;
     if(w.age>w.rolloutStart-1.0)assert(!e.running);
   }
   const g=campusGuests(w);
   if(g.maria){
     assert(Number.isFinite(g.maria.x)&&Number.isFinite(g.maria.y));
     if(g.maria.pose==="stars")guestSeen.stars=true;
     if(g.maria.riding){guestSeen.ride=true;assert.equal(g.maria.y,w.rocket.y+25);assert(w.age>=w.ignition-.45);}
   }
   if(g.max){guestSeen.max=true;assert(g.max.y<=w.ground);assert(g.boardErase>=0&&g.boardErase<=1);}
   if(g.boardWrite===1)guestSeen.board=true;
 }
 assert(hasEntered);
}
assert(Object.values(guestSeen).every(Boolean));
const world=simulation(800,700,42);
world.setFireworkCeiling(210);
let shells=0,seenGraph=false;
for(let i=0;i<120*113;i++){
  world.step(1/120);
  for(const s of world.shells){assert(s.ty>=Math.min(world.ground-55,320));shells++;}
  if(world.stats.graphs>0)seenGraph=true;
}
assert(shells>0&&seenGraph&&world.stats.launches>=1);
console.log('77 enabled cabaret/proof scenes, shuffled decks, campus choreography and lower fireworks verified.');



// Editorial state machine and persistent chalkboard regression.
import { REPORTS, REVIEW_START, DELIVERY_END, READING_END, LAND_END, TOW_END, READY_AT, boardAt } from './eppa-launch-referee.mjs';
import { drawEditorialScene } from './eppa-launch-cabaret.mjs';
assert(REPORTS.accept.length>=6&&REPORTS.revise.length>=6);
const allReports=new Set();
const phases=new Set();
for(const W of [360,1200])for(const seed of [1,2,3]){
 const w=simulation(W,700,seed);assert.equal(w.cycleDuration,220);
 let initialBoard=w.board.design, prev=w.board, priorLabel=w.label,priorLaunch=-1,launches=0,priorVolume=w.volume,priorVersion=w.version;
 for(let k=0;k<220*6*5;k++){
   w.step(.2);
   phases.add(w.phase);allReports.add(w.report.outcome+":"+w.report.index);
   assert(Number.isFinite(w.rocket.x)&&Number.isFinite(w.rocket.y));
   if(w.phase==="gather"){
     assert.equal(w.rocket.x,w.workshopX);
     assert.equal(w.rocket.y,w.pad);
   }
   if(w.phase==="rollout"&&w.age<w.rolloutStart+.3){
     for(let i=0;i<5;i++)assert(!openingCrewAt(w,i).running,"crew not ready when trolley moves");
   }
   if(w.stats.launches>launches){
     if(priorLaunch>=0)assert(w.t-priorLaunch>=214&&w.t-priorLaunch<=221);
     priorLaunch=w.t;launches=w.stats.launches;
   }
   if(w.volume!==priorVolume||w.version!==priorVersion){
     assert.equal(w.board.design,prev.newDesign,"chalk must survive a relaunch");
     if(w.volume===priorVolume)assert.equal(w.version,priorVersion+1);
     else{assert.equal(w.volume,priorVolume+1);assert.equal(w.version,1);}
     priorVolume=w.volume;priorVersion=w.version;
   }
   const b=w.board;
   if(!prev.event&&!b.event)assert.equal(b.design,prev.design,"blackboard changed without an author");
   if(b.event){assert(w.phase==="research");assert(b.erase>=0&&b.erase<=1&&b.write>=0&&b.write<=1);}
   if(w.phase==="landing"){assert(w.returning&&!w.returning.landed);assert(w.rocket.y<=w.pad);}
   if(w.phase==="revision")assert(w.rocket.y===w.pad&&Math.abs(w.rocket.x-w.workshopX)<.001);
   if(w.phase==="party")assert(w.report.outcome==="accept");
   if(w.phase==="revision")assert(w.report.outcome==="revise");
   // Draw the real campus and editorial theatre together at all phase boundaries,
   // including the smallest supported width. No browser DOM is needed here.
   if(k%10===0){
     let depth=0;const dummy=()=>{};const finite=(...v)=>assert(v.every(Number.isFinite));
     const ctx=new Proxy({save(){depth++},restore(){assert(depth>0);depth--},measureText(s){return{width:String(s).length*6}}},{get(o,key){return key in o?o[key]:dummy}});
     const deps={line:(x,y,a,b)=>finite(x,y,a,b),poly:p=>p.forEach(q=>finite(...q)),circle:(x,y,r)=>{finite(x,y,r);assert(r>=0)},text:(s,x,y,z)=>{finite(x,y,z);assert(z>0)},roman:n=>String(n),graphTemplate,drawRocket:(x,y)=>finite(x,y)};
     drawResearchCampus(ctx,w,deps);drawEditorialScene(ctx,w,deps);drawRocketGuest(ctx,w,deps);assert.equal(depth,0);
   }
   prev=b;priorLabel=w.label;
 }
 assert(w.stats.accepted>0&&w.stats.revisions>0&&w.stats.returns===w.stats.revisions);
}
for(const phase of ["night","gather","rollout","countdown","celebration","research","delivery","report","party","landing","recovery","revision","assembly","ready"])assert(phases.has(phase),phase);
assert(allReports.size>=6);
console.log("Editorial delivery, acceptance, return, revisions, repeated launches and persistent authored chalkboards verified.");
