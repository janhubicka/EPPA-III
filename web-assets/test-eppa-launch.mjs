import assert from 'node:assert/strict';
import {createResearchDirector,balkoSceneAt,BALKO_SPAN,BALKO_ACT} from './eppa-launch-research.mjs';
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


// Banana vignettes are deterministic, use real campus actors, and never
// overlap assigned editorial/board/antic duties. No claimed new mathematics.
import { BANANA_REACTIONS,BANANA_THEOREMS,bananaStage } from './eppa-launch-research.mjs';
assert(BANANA_REACTIONS.length>=12);
assert.equal(new Set(BANANA_THEOREMS.map(t=>t.id)).size,3);
const bananaKinds=new Set(),victims=new Set(),theorems=new Set(),reactions=new Set();
for(const W of [360,800,1800])for(const seed of [0,1,2,3,17,42]){
 const w=simulation(W,700,seed);
 for(let k=0;k<220*4*5;k++){
   w.step(.2);
   const p=w.research, b=bananaStage(p,w.age,W);
   if(!b)continue;
   bananaKinds.add(b.kind);
   assert.equal(w.phase,"research");
   assert(p.deliveries.every(d=>d.begin>=b.end));
   assert(p.antics.every(e=>e.begin>=b.end));
   assert(p.visitor.begin>=b.end);
   assert(w.boardEvents.every(e=>e.banana||e.begin>=b.end||e.end<=b.begin));
   if(b.kind==="bananas"){
     victims.add(b.victim);theorems.add(b.theorem.id);reactions.add(b.reaction%BANANA_REACTIONS.length);
     assert.notEqual(b.victim,b.source);
     const source=b.meals.find(m=>m.person===b.source);
     assert(source.throwAt+.75<16);
     if(b.s>=15.8&&b.s<16.2)assert(Math.abs(b.actors[b.victim].x-source.peelX)<5);
     if(b.s>=17.12&&b.s<17.35)assert(b.actors[b.victim].impact&&Math.abs(b.actors[b.victim].tilt)>1.4);
     if(b.s>=20.5&&b.s<25.5){assert(w.board.event.banana);assert.equal(w.board.event.author,b.victim);assert.equal(w.board.newDesign,b.theorem.id);}
     if(b.s>=25.5)assert.equal(w.board.design,b.theorem.id);
   }else{
     const ids=new Set(b.butterflies.map(p=>p.i));
     assert(b.pairs.every(r=>ids.has(r.a)&&ids.has(r.b)&&r.a!==r.b));
     if(b.s>=17&&b.s<22)assert(b.pairs.some(r=>r.relation==="S")&&b.pairs.some(r=>r.relation==="R"));
     if(b.s>=30)assert.equal(ids.size,0);
   }
   if(k%11===0){
     let depth=0;const dummy=()=>{};const finite=(...v)=>assert(v.every(Number.isFinite));
     const ctx=new Proxy({save(){depth++},restore(){assert(depth>0);depth--},measureText(s){return{width:String(s).length*6}}},{get(o,key){return key in o?o[key]:dummy}});
     const deps={line:(x,y,a,b)=>finite(x,y,a,b),poly:p=>p.forEach(q=>finite(...q)),circle:(x,y,r)=>{finite(x,y,r);assert(r>=0)},text:(s,x,y,z)=>{finite(x,y,z);assert(z>0)},roman:n=>String(n),graphTemplate,drawRocket:(x,y)=>finite(x,y)};
     drawResearchCampus(ctx,w,deps);drawCabaret(ctx,w,deps);assert.equal(depth,0);
   }
 }
}
assert.deepEqual([...bananaKinds].sort(),["bananas","butterflies"]);
assert.equal(victims.size,4);assert.equal(theorems.size,3);assert(reactions.size>=3);
console.log("Banana handovers, peel collision, authored persistent theorem, rotating reactions and relational butterfly arrivals/departures verified.");

// Fresh performances must vary the actual order and timing, not just
// the artwork. Same seed remains deterministic for reproducible debugging.
const firstVisitors=new Set(),relativeOrders=new Set(),firstSpecials=new Set(),
  boardAuthors=new Set(),firstEntrants=new Set(),schedules=new Set(),
  visitTimes=new Set(),guestActivities=new Set();
function scheduleSignature(seed,check=false){
 const w=simulation(800,700,seed),visitors=[],signature=[];
 for(let n=0;n<8;n++){
   const p=w.research;
   if(p.banana?.kind==="butterflies")visitors.push("Manuel Bodirsky");
   if(p.visitor.name)visitors.push(p.visitor.name);
   if(check){
     if(n===0){
       firstVisitors.add(visitors[0]);firstSpecials.add(p.banana?.kind??"quiet");
       firstEntrants.add(p.entranceOrder[0]);
     }
     if(p.visitor.name){
       visitTimes.add(Math.round(p.visitor.begin));
       assert(p.visitor.begin>=p.start&&p.visitor.end<=p.end);
       assert(!p.banana||p.visitor.begin>=p.banana.end);
       assert(p.antics.every(e=>e.end<=p.visitor.begin||e.begin>=p.visitor.end));
       assert(w.boardEvents.every(e=>e.end<=p.visitor.begin||e.begin>=p.visitor.end));
       assert(!p.adam||p.adam.end<=p.visitor.begin||p.adam.begin>=p.visitor.end);
       const v=p.visitorAt((p.visitor.begin+p.visitor.end)/2);
       assert.equal(v.name,p.visitor.name);
     }
     if(p.adam)guestActivities.add(p.adam.kind);
     for(const e of w.boardEvents)if(typeof e.author==="number")boardAuthors.add(e.author);
     assert.equal(new Set(p.entranceOrder).size,5);
     for(let i=1;i<p.meetings.length;i++)assert(p.meetings[i-1].leave<p.meetings[i].arrive);
     if(p.banana)assert(p.banana.end<=p.end);
   }
   signature.push([p.banana,p.visitor,p.adam,p.order,p.boardChoices,p.idle,p.meetings,p.entranceOrder,w.boardEvents]);
   w.step(w.cycleDuration);
 }
 const b=visitors.indexOf("Manuel Bodirsky"),m=visitors.indexOf("Michael Pinsker");
 if(check&&b>=0&&m>=0)relativeOrders.add(b<m?"Bodirsky first":"Pinsker first");
 return JSON.stringify(signature);
}
for(let seed=0;seed<64;seed++)schedules.add(scheduleSignature(seed,true));
assert.equal(schedules.size,64);
assert(firstVisitors.has("Manuel Bodirsky")&&firstVisitors.has("Michael Pinsker")&&firstVisitors.has("David"));
assert.equal(relativeOrders.size,2);
assert.equal(firstSpecials.size,3);
assert.equal(boardAuthors.size,4);
assert.equal(firstEntrants.size,5);
assert.equal(guestActivities.size,3);
assert(visitTimes.size>=20);
assert.equal(scheduleSignature(19),scheduleSignature(19));
console.log("64 seeded shows: unique schedules, both Bodirsky/Pinsker orders, varied cameo timing, Adam activities, board authors and entrances.");

await import("./test-steiner-pirates.mjs");

// Secret director: exercise every enabled preview in place, independently of
// the existing world, through the actual renderers and original timelines.
import { penguinSceneAt, penguinLayout, PENGUIN_NAMES, PENGUIN_SPAN, createPenguinDebate, penguinStage } from "./eppa-launch-research.mjs";
import { SCENE_GROUPS } from './eppa-launch.mjs';
import { pirateSceneAt, adamSceneAt, evaSceneAt, evaSlideActor, evaSlideLayout, pinskerOperaAt, OPERA_TITLE, OPERA_SPAN } from './eppa-launch-research.mjs';
import { drawPirateBackground, drawPirateDialogue } from './eppa-launch-cabaret.mjs';
const sceneKeys=SCENE_GROUPS.flatMap(g=>g.scenes.map(e=>e[0]));
assert.equal(sceneKeys.length,new Set(sceneKeys).size);
assert.equal(sceneKeys.filter(k=>k.startsWith('math-')).length,CABARET_COUNTS.math);
assert.equal(sceneKeys.filter(k=>k.startsWith('joke-')).length,CABARET_COUNTS.joke);
assert.throws(()=>simulation(800,700,17,'not-a-scene'),RangeError);
const untouched=simulation(800,700,17),signature=()=>JSON.stringify([untouched.t,untouched.stats,untouched.research.order,untouched.research.banana,untouched.report]);
untouched.step(1);const originalSignature=signature();
for(const W of [360,1200])for(const key of sceneKeys){
 const w=simulation(W,700,19,key);assert.equal(w.preview,key);assert(w.previewUntil>w.age&&w.previewUntil<w.cycleDuration);
 const start=w.age, seen=new Set(), strings=new Set();let depth=0;
 const noop=()=>{},finite=(...v)=>assert(v.every(Number.isFinite));
 const ctx=new Proxy({save(){depth++},restore(){assert(depth>0);depth--},measureText(s){return {width:String(s).length*6}},createLinearGradient:()=>({addColorStop:noop})},{get(o,k){return k in o?o[k]:noop}});
 const deps={line:(x,y,a,b)=>finite(x,y,a,b),poly:p=>p.forEach(q=>finite(...q)),circle:(x,y,r)=>{finite(x,y,r);assert(r>=0)},text:(s,x,y,z)=>{finite(x,y,z);strings.add(s)},roman:n=>String(n),graphTemplate,drawRocket:(x,y)=>finite(x,y)};
 while(w.age<w.previewUntil){
  const p=w.research,age=w.age;
  seen.add(w.phase);
  const pirate=pirateSceneAt(p,age,W),adam=adamSceneAt(p,age,W),banana=bananaStage(p,age,W),visitor=p.visitorAt(age),gag=p.anticAt(age),delivery=p.deliveryAt(age),maria=campusGuests(w).maria;
  const eva=evaSceneAt(p,age,W);if(eva)seen.add('eva-'+eva.stage);
  if(w.snow)seen.add("snow-"+w.snow.stage);
  const opera=pinskerOperaAt(p,age);if(opera)seen.add("opera-"+opera.stage);
  const penguins=penguinSceneAt(p,age);if(penguins)seen.add("penguins-"+penguins.stage);
  const balko=balkoSceneAt(p,age);if(balko)seen.add("balko-"+balko.stage);
  for(let i=0;i<5;i++)if(evaSlideActor(eva,i,W,w.ground)?.riding)seen.add('rider-'+i);
  if(pirate){seen.add('pirate-'+pirate.outcome);if(pirate.battle)seen.add('battle');}
  if(adam)seen.add('adam-'+adam.kind);
  if(banana){seen.add(banana.kind);if(banana.kind==='bananas'&&w.board.event?.banana)seen.add('chalk');}
  if(visitor?.speak)seen.add('visitor-'+visitor.name);
  if(gag)seen.add(gag.kind);
  if(delivery)seen.add(delivery.reaction);
  if(maria?.riding)seen.add('maria-ride');if(maria?.pose==='stars')seen.add('maria-stars');
  if(w.board.event?.author==='Max')seen.add('max-board');
  drawPirateBackground(ctx,w,deps);drawResearchCampus(ctx,w,deps);drawRocketGuest(ctx,w,deps);drawCabaret(ctx,w,deps);drawPirateDialogue(ctx,w,deps);drawEditorialScene(ctx,w,deps);assert.equal(depth,0);
  w.step(.25);
 }
 assert(w.age-start<=w.previewUntil-start+.25);
 if(key.startsWith('math-')||key.startsWith('joke-')){
   const title=SCENE_GROUPS.flatMap(g=>g.scenes).find(e=>e[0]===key)[1];assert(strings.has(title),key);
 }else if(key==='accept'){assert(seen.has('report')&&seen.has('party'));}
 else if(key==='revise'){assert(seen.has('report')&&seen.has('landing')&&seen.has('revision'));}
 else if(key==='launch'){assert(seen.has('gather')&&seen.has('rollout')&&seen.has('countdown')&&seen.has('celebration'));}
 else if(key==='eva-palace'||key==='eva-modern'){
   for(const stage of ['arrival','inspection','design','construction','reveal','departure'])assert(seen.has('eva-'+stage),stage);
   const modern=key==='eva-modern';
   assert(strings.has('Eva')&&strings.has(modern?"EVA'S MODERN DESIGN":"EVA'S PALACE PLAN")&&strings.has('ROCKET WORKSHOP')&&strings.has(modern?'ROCKET INSTITUTE':'ROCKET PALACE'));
   assert(!strings.has(modern?'ROCKET PALACE':'ROCKET INSTITUTE'));
   assert.equal(w.palaceStyle,modern?'modern':'classical');
   assert.equal(w.palaceProgress,1);
 }
 else if(key==='eva-slide'){
   for(const stage of ['arrival','design','construction','rides','departure'])assert(seen.has('eva-'+stage),stage);
   for(let i=0;i<5;i++)assert(seen.has('rider-'+i));
   assert(strings.has("EVA'S TOBOGGAN PLAN")&&strings.has("TOBOGGAN"));
   assert.equal(w.slideProgress,1);assert.equal(w.palaceProgress,1);
 }
 else if(key==='sofia-snow'){
   for(const stage of ['delight','settling','battle','officer','arrest','escort','return'])assert(seen.has('snow-'+stage),stage);
   assert(strings.has('Officer')&&strings.has('FICTIONAL WINTER COMEDY'));
 }
 else if(key==='jakub-penguins'){
   for(const stage of ["arrival","count","choose","debate","squeeze","proof","departure"])assert(seen.has("penguins-"+stage),stage);
   for(const label of ["Jakub",...PENGUIN_NAMES,"PIGEONHOLE PRINCIPLE","7 > 6  ⇒  two penguins in one box"])assert(strings.has(label),label);
 }
 else if(key==='balko-erdos-szekeres'){
   for(const beat of BALKO_ACT)assert(seen.has("balko-"+beat.stage),beat.stage);
   for(const label of ["Martin Balko","Paul Erdős","George Szekeres","Řehoř","Becherovka","g(k) = 2^(k−2) + 1 ?","Not a convex hexagon!","FALSE","Řehoř: This is NOT a happy ending."])assert(strings.has(label),label);
 }
 else if(key==='pinsker-opera'){
   for(const stage of ["arrival","overture","aria","crisis","lament","bows"])assert(seen.has("opera-"+stage),stage);
   for(const label of ["Michael Pinsker","Violin","Cello","Harp","Timpani","THOMAS'S CONJECTURE  ·  TRAGIC OPERA IN ONE ACT","A fictional opera, not a mathematical result."])assert(strings.has(label),label);
 }
 else if(key==='coffee')assert(seen.has('sofiaCoffee'));
 else if(key==='plzen')assert(seen.has('honzaMath'));
 else if(key==='unetice')assert(seen.has('lecture'));
 else assert(seen.has(key),key);
 if(key==='pirate-solve')assert(seen.has('battle')&&w.board.design==='steiner-closure');
 if(key==='bananas')assert(seen.has('chalk')&&w.board.design===w.research.banana.theorem.id);
 assert.equal(signature(),originalSignature,'Preview mutated normal performance');
}
console.log(sceneKeys.length+' individually selectable, isolated scene previews verified at phone and desktop widths.');


// Eva renovates exactly once and later adds the toboggan. Her architecture lasts across
// future revisions and flights, without changing their rocket coordinates.
for(const W of [360,1200,1800])for(let seed=0;seed<32;seed++){
 const w=simulation(W,700,seed);assert.equal(w.palaceProgress,0);
 w.step(w.cycleDuration);const p=w.research,e=p.eva;
 assert(e&&e.begin>=p.start&&e.end<p.end);assert.equal(e.style,seed%2===0?"modern":"classical");
 const temporal=[...p.antics,...(p.banana?[p.banana]:[]),...(p.adam?[p.adam]:[]),...(p.pirates?[p.pirates]:[]),...(p.visitor.name?[p.visitor]:[]),...w.boardEvents];
 assert(temporal.every(a=>a.end<=e.begin||a.begin>=e.end));
 assert(p.deliveries.every(d=>d.begin>e.end&&d.end<=p.end+.000001));
 w.step(e.begin+20);assert(w.palaceProgress>0&&w.palaceProgress<1);
 w.step(8);assert.equal(w.palaceProgress,1);
 w.step(w.cycleDuration-w.age+.1);
 const slideMission=2+((seed>>>1)%3);
 let mission=2;while(mission<slideMission){assert(!w.research.eva);assert.equal(w.slideProgress,0);w.step(w.cycleDuration);mission++;}
 assert.equal(w.research.eva.kind,"slide");assert.equal(w.palaceStyle,e.style);
 const visit=w.research.eva;
 const others=[...w.research.antics,...(w.research.banana?[w.research.banana]:[]),...(w.research.adam?[w.research.adam]:[]),...(w.research.pirates?[w.research.pirates]:[]),...(w.research.visitor.name?[w.research.visitor]:[]),...w.boardEvents];
 assert(others.every(a=>a.end<=visit.begin||a.begin>=visit.end));
 assert(w.research.deliveries.every(d=>d.begin>visit.end&&d.end<=w.research.end+.000001));
 w.step(visit.begin+11-w.age);assert(w.slideProgress>0&&w.slideProgress<1);
 w.step(5);assert.equal(w.slideProgress,1);
 for(let i=0;i<5;i++){
   const age=visit.begin+15+i*3.4+1.6,scene=evaSceneAt(w.research,age,W),a=evaSlideActor(scene,i,W,w.ground),p=evaSlideLayout(W,w.ground).point(a.u);
   assert(a.riding&&a.x===p.x&&a.y===p.y);
   assert.equal(Array.from({length:5},(_,j)=>evaSlideActor(scene,j,W,w.ground)).filter(a=>a?.riding).length,1);
 }
 w.step(w.cycleDuration-w.age+.1);assert.equal(w.slideProgress,1);assert.equal(w.palaceProgress,1);assert.equal(w.palaceStyle,e.style);assert(!w.research.eva);
 w.step(w.cycleDuration);assert.equal(w.slideProgress,1);assert.equal(w.palaceProgress,1);assert(!w.research.eva);
}
console.log("Eva's architectural and toboggan visits, all five riders, non-overlap, and permanent campus verified across repeat launches.");

// The opera is a rare expanded Pinsker visit. Nothing in the performance
// establishes a result, and it cannot collide with a board event or Eva.
import { orchestraScoreAt } from './eppa-launch-sound.mjs';
let operaCount=0,ordinaryPinsker=0;
for(const W of [360,1200])for(let seed=0;seed<64;seed++){
 const w=simulation(W,700,seed);
 for(let mission=0;mission<12;mission++){
   const p=w.research,v=p.visitor;
   if(v.name==="Michael Pinsker"&&!v.opera)ordinaryPinsker++;
   if(v.opera){
     operaCount++;assert.equal(v.name,"Michael Pinsker");assert.equal(v.end-v.begin,OPERA_SPAN);assert(!p.eva);
     for(const a of [...p.antics,...[p.banana,p.adam,p.pirates].filter(Boolean),...w.boardEvents])assert(v.end<=a.begin||v.begin>=a.end);
     assert(p.deliveries.every(d=>d.begin>v.end&&d.end<=p.end+.000001));
     assert(!pinskerOperaAt(p,v.begin-.001));assert(!pinskerOperaAt(p,v.end));assert.equal(pinskerOperaAt(p,v.begin+15.2).title,OPERA_TITLE);
   }
   w.step(w.cycleDuration);
 }
}
assert(operaCount>50&&ordinaryPinsker>operaCount);
for(let i=0;i<64;i++){
 const a=orchestraScoreAt(i/2);
 if(i>=8&&i<62)assert(a&&Number.isFinite(a.melody)&&a.chord.length===3&&a.chord.every(Number.isFinite));
 else assert.equal(a,null);
}
console.log("Rare Pinsker opera visits, six theatre sections, four robotic instruments, 54 original orchestral score events, and conflict-free scheduling verified.",{operaCount,ordinaryPinsker});

await import("./test-launch-sound.mjs");

// Pointer hit regions and state transitions, independent from the renderer.
for(const W of [360,800,1800]){
  const w=simulation(W,700,17,'eva-slide');
  const y=w.ground;
  assert.equal(w.interact(W*.84,700*.19),'moon');assert.equal(w.stats.graphs,2);
  assert.equal(w.interact(W*.5,400),'fireworks');assert.equal(w.stats.graphs,3);
  assert.equal(w.interact(W*.18,y-90),'board');assert.equal(w.board.design,'K₄');
  assert.equal(w.interact(W*.4,y-15),'applause');assert(w.applauding);
  assert.equal(w.interact(-1,y),null);
  w.step(17);const l=evaSlideLayout(W,y),mid=l.point(.5);
  assert.equal(w.slideProgress,1);assert.equal(w.interact(mid.x,mid.y),'ride');
  assert.equal(w.rideQueue,1);while(w.age<104.2)w.step(.1);
  assert.equal(w.stats.manualRides,1);assert(w.manualRider);
  assert.equal(w.interact(mid.x,mid.y,true),'reset');assert.equal(w.palaceProgress,0);assert.equal(w.slideProgress,0);assert.equal(w.manualRider,null);
  const normal=simulation(W,700,17);normal.step(normal.cycleDuration);
  normal.step(normal.research.eva.begin+28);
  assert.equal(normal.interact(normal.workshopX,y-120),'reset');assert.equal(normal.palaceProgress,0);
  normal.step(normal.cycleDuration-normal.age+.01);assert(normal.research.eva&&normal.research.eva.kind==='architecture');
  const snow=simulation(W,700,17,'sofia-snow');
  let seenSnow=false,seenBalls=false,seenOfficer=false,seenArrest=false,seenEscort=false;
  while(snow.age<snow.previewUntil){
    const s=snow.snow;if(s){if(s.settled>0)seenSnow=true;if(s.balls.length){assert(seenSnow);seenBalls=true;}if(s.officer)seenOfficer=true;if(s.stage==='arrest'){assert(seenBalls&&seenOfficer);seenArrest=true;}if(s.stage==='escort'){assert(seenArrest);seenEscort=true;}}
    snow.step(.1);
  }
  assert(seenSnow&&seenBalls&&seenOfficer&&seenArrest&&seenEscort);
}
console.log('Interactive sky, moon, chalkboard, applause, ride and reset, plus snow accumulation and full winter cameo verified.');

// The regular rotation reserves its own full, conflict-free campus interval.
// Every proof concretely has seven named characters in six boxes, exactly
// one pair, without teleportation or an offscreen seventh penguin.
assert.deepEqual(PENGUIN_NAMES,["Ramsey","Halpern","Läuchli","Milliken","Hales","Jewett","Hindman"]);
let penguinVisits=0;
for(const W of [360,800,1800]){
 const z=Math.min(1.45,W/430),g=645;
 const a=penguinLayout(W,g,z,18);
 assert.equal(a.slots.length,6);assert.deepEqual(a.slots.map(b=>b.occupants.length),[1,1,1,1,1,1]);
 assert.equal(a.penguins.length,7);assert.equal(new Set(a.penguins.map(p=>p.name)).size,7);assert(!a.penguins[6].settled);
 const b=penguinLayout(W,g,z,33);
 assert.deepEqual(b.slots.map(q=>q.occupants.length).sort(),[1,1,1,1,1,2]);
 assert.deepEqual(b.slots.flatMap(q=>q.occupants).sort(),[0,1,2,3,4,5,6]);
 for(const p of b.penguins){assert(p.x>0&&p.x<W&&p.y>g&&p.y<700);}
 let last=penguinLayout(W,g,z,0);
 for(let t=.02;t<=PENGUIN_SPAN;t+=.02){
   const next=penguinLayout(W,g,z,t);
   for(let i=0;i<7;i++)assert(Math.hypot(next.penguins[i].x-last.penguins[i].x,next.penguins[i].y-last.penguins[i].y)<W*.025+2);
   last=next;
 }
 for(let seed=0;seed<12;seed++){
   const w=simulation(W,700,seed);let visits=0;
   for(let mission=0;mission<16;mission++){
     const p=w.research,e=p.penguins;
     if(e){visits++;penguinVisits++;
       assert.equal(e.end-e.begin,PENGUIN_SPAN);assert(e.begin>=p.start&&e.end<p.end);
       assert([p.eva,p.snow,p.banana,p.adam,p.pirates,p.visitor.name?p.visitor:null,...p.antics,...w.boardEvents,...p.deliveries].filter(Boolean).every(q=>q.end<=e.begin||q.begin>=e.end));
       assert(penguinSceneAt(p,e.begin+33).stage==="proof");
     }
     w.step(w.cycleDuration);
   }
   assert(visits>0,"Jakub must recur on every regular show seed");
 }
}
console.log("Shared penguin choreography: 7 distinct named penguins, 6 boxes, exactly one pair, continuous movement and exclusive normal-mode scheduling",{penguinVisits});

// The randomised debate stays seed-reproducible, with targeted material
// for every pair, two volunteers, two definite objections, and no lost penguin.
const debatePairs=new Set(),remainders=new Set(),quips=new Map();
for(let seed=0;seed<1024;seed++){
 const cast=createPenguinDebate(seed);
 assert.deepEqual(cast,createPenguinDebate(seed));
 assert.equal(new Set(cast.order).size,7);
 remainders.add(cast.remaining);debatePairs.add([cast.remaining,cast.roommate].join(":"));
 assert(cast.volunteers.includes(cast.roommate));
 assert.equal(new Set([...cast.volunteers,...cast.objectors,cast.remaining]).size,5);
 assert.equal(cast.turns.filter(t=>t.stance==="welcome").length,2);
 assert.equal(cast.turns.filter(t=>t.stance==="object").length,2);
 for(let i=0;i<4;i++){
   const t=cast.turns[i],stage=penguinStage(17+i*3,cast);
   assert.equal(stage.turn,t);assert.equal(t.target,cast.remaining);
   assert(t.text.length>8);
   const pair=[t.speaker,t.target].sort((a,b)=>a-b).join(":")+":"+t.stance;
   if(!quips.has(pair))quips.set(pair,new Set());quips.get(pair).add(t.text);
 }
 const proof=penguinLayout(800,645,1.45,33,cast);
 assert.deepEqual(proof.slots.map(b=>b.occupants.length).sort(),[1,1,1,1,1,2]);
 assert.deepEqual(proof.slots.find(b=>b.occupants.length===2).occupants.slice().sort(),[cast.roommate,cast.remaining].sort());
 assert.deepEqual(proof.slots.flatMap(b=>b.occupants).sort(),[0,1,2,3,4,5,6]);
}
assert.equal(remainders.size,7);assert.equal(debatePairs.size,42);
assert.equal(quips.size,42);assert([...quips.values()].every(s=>s.size===2));
console.log("1024 seeded debates: all seven possible latecomers, all 42 directed roommate debatePairs, all 84 pair-specific quips, exact pigeonhole proof.");

// The trio perform together in regular shows, without taking delivery or
// chalkboard time away from an already active guest or special.
let balkoVisits=0;
for(const W of [360,1200])for(let seed=0;seed<16;seed++){
 const w=simulation(W,700,seed);let visits=0;
 for(let mission=0;mission<20;mission++){
   const p=w.research,e=p.balko;
   if(e){
     visits++;balkoVisits++;
     assert.equal(e.end-e.begin,BALKO_SPAN);
     assert(e.begin>=p.start&&e.end<p.end);
     assert([p.eva,p.snow,p.banana,p.adam,p.pirates,p.penguins,p.visitor.name?p.visitor:null,...p.antics,...w.boardEvents,...p.deliveries].filter(Boolean).every(q=>q.end<=e.begin||q.begin>=e.end));
     assert.equal(p.deliveries.length,5);
     assert(!balkoSceneAt(p,e.begin-.01));assert(!balkoSceneAt(p,e.end));
     assert.equal(balkoSceneAt(p,e.begin+35).stage,"finale");
   }
   w.step(w.cycleDuration);
 }
 assert(visits>0,"Balko, Erdős and Szekeres must recur on every regular show seed");
}
console.log("Balko–Erdős–Szekeres: exact threshold, geometry, all seven beats, Becherovka, annoyed robot, recurring exclusive schedule",{balkoVisits});
