import assert from 'node:assert/strict';
import {createResearchDirector,pirateSceneAt} from './eppa-launch-research.mjs';
import {boardEvents,boardAt} from './eppa-launch-referee.mjs';
import {CABARET_COUNTS,drawPirateBackground,drawPirateDialogue,drawResearchCampus,drawCabaret} from './eppa-launch-cabaret.mjs';
import {simulation,graphTemplate} from './eppa-launch.mjs';
for(const W of [360,720,1800]){
 const count={solve:0,decline:0,unscheduled:0};
 for(let seed=0;seed<100;seed++){
  const d=createResearchDirector(seed,W,CABARET_COUNTS);
  for(let m=0;m<30;m++){
   const p=d.next(m===0?47:42,150,W*.76,m+3);
   const events=boardEvents(p.start,p.end,m+3,1,p.guestSeed,p);
   if(p.piratePreference&&!p.pirates)count.unscheduled++;
   if(!p.pirates)continue;
   const a=p.pirates;count[a.outcome]++;
   assert(a.begin>=p.start&&a.end<=p.end);
   assert([...p.antics,p.visitor.name?p.visitor:null,p.banana,p.adam].filter(Boolean).every(e=>a.end<=e.begin||a.begin>=e.end));
   assert(events.every(e=>e.pirates||e.begin>=a.end||e.end<=a.begin));
   const b=pirateSceneAt(p,a.begin+(a.end-a.begin)*.65,W);
   if(a.outcome==='solve'){
     assert(b.discovery);assert.equal(boardAt(a.begin+(a.end-a.begin)*.65,'C₅',events).design,'steiner-closure');
     for(let age=a.begin;age<a.end;age+=.2)d.advance(p,age);
     assert(a.discovered);
   }else{assert(!b.discovery);assert(!b.battle);}
   assert(!pirateSceneAt(p,a.begin-.01,W));assert(!pirateSceneAt(p,a.end,W));
  }
 }
 console.log(W,count);assert(count.solve>20&&count.decline>20);
}
const noop=()=>{};
const ctx=new Proxy({measureText:s=>({width:String(s).length*6}),createLinearGradient:()=>({addColorStop:noop})},{get:(o,k)=>k in o?o[k]:noop,set:(o,k,v)=>(o[k]=v,true)});
const deps={line:(...p)=>{assert(p.slice(0,4).every(Number.isFinite));},circle:(...p)=>{assert(p.slice(0,3).every(Number.isFinite));},poly:ps=>{assert(ps.flat().every(Number.isFinite));},text:(s,x,y)=>{assert(Number.isFinite(x)&&Number.isFinite(y));},roman:n=>String(n),graphTemplate,drawRocket:noop};
for(const W of [360,720,1800]){
 const w=simulation(W,700,17);
 let frames=0,types=new Set();
 for(let i=0;i<30*220*20;i++){
   w.step(.05);const p=pirateSceneAt(w.research,w.age,W);
   if(!p)continue;
   types.add(p.outcome);frames++;
   drawPirateBackground(ctx,w,deps);drawResearchCampus(ctx,w,deps);drawCabaret(ctx,w,deps);drawPirateDialogue(ctx,w,deps);
 }
 assert.equal(types.size,2);console.log(W,frames,"pirate frames");
}
