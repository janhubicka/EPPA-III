import {createSnowfall} from "./eppa-launch-snow.mjs";
import {christmasKeyMatcher,createChristmas,christmasStage,drawChristmas,CHRISTMAS_END,shouldStartChristmas,christmasSkyClear} from "./eppa-launch-christmas.mjs";
import {catalogueActivity} from "./eppa-catalogue-activity.mjs";
import { createLaunchSound } from "./eppa-launch-sound.mjs";
import { drawCabaret, drawResearchCampus, drawRocketGuest, drawEditorialScene, drawPirateBackground, drawPirateDialogue, CABARET_COUNTS, CABARET_TITLES } from "./eppa-launch-cabaret.mjs";
import { createResearchDirector, adamSceneAt, pirateSceneAt, bananaSceneAt, BANANA_THEOREMS, drinkReaction, scheduleEva, evaSceneAt, evaRenovationProgress, evaSlideProgress, EVA_SPAN, EVA_SLIDE_SPAN, evaSlideLayout, scheduleSnow, snowSceneAt, SNOW_SPAN, schedulePinskerOpera, pinskerOperaAt, OPERA_SPAN, OPERA_TITLE, schedulePenguins, penguinSceneAt, PENGUIN_SPAN, createPenguinDebate, scheduleBalko, balkoSceneAt, BALKO_SPAN, BALKO_TITLE } from "./eppa-launch-research.mjs";
import { createRefereeDirector, REPORTS, reviewPhase, returnedRocket, boardEvents, boardAt, REVIEW_START, DELIVERY_END, READING_END, PARTY_END, TOW_END, READY_AT, CYCLE_DURATION } from "./eppa-launch-referee.mjs";
// EPPA III launch celebration and imaginary sequels — procedural Canvas 2D.
// EPPA III is the actual milestone; IV and later are celebratory fiction.
function roman(n){
  if(n>3999)return String(n);
  let s="";
  for(const [v,c] of [[1000,"M"],[900,"CM"],[500,"D"],[400,"CD"],[100,"C"],[90,"XC"],[50,"L"],[40,"XL"],[10,"X"],[9,"IX"],[5,"V"],[4,"IV"],[1,"I"]]){
    while(n>=v){s+=c;n-=v;}
  }
  return s;
}
export function graphTemplate(type){
  const points=[],edges=[];
  const ring=(n,r,offset=-Math.PI/2)=>{
    for(let i=0;i<n;i++)points.push([r*Math.cos(offset+i*2*Math.PI/n),r*Math.sin(offset+i*2*Math.PI/n)]);
  };
  const cycle=(n,start=0)=>{for(let i=0;i<n;i++)edges.push([start+i,start+(i+1)%n]);};
  if(type==="C₅"){ring(5,85);cycle(5);}
  else if(type==="K₄"){ring(4,85);for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)edges.push([i,j]);}
  else if(type==="Petersen"){ring(5,93);ring(5,42);cycle(5);for(let i=0;i<5;i++)edges.push([i,i+5],[i+5,5+(i+2)%5]);}
  else if(type==="Triangular T(5)"){
    const pairs=[];for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)pairs.push([a,b]);
    ring(10,94);for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(pairs[i].some(v=>pairs[j].includes(v)))edges.push([i,j]);
  }
  else if(type==="K₃,₃"){ring(6,85);for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(i%2!==j%2)edges.push([i,j]);}
  else if(type==="Cube"||type==="Triangular prism"){
    const n=type==="Cube"?4:3;ring(n,94);ring(n,45);cycle(n);cycle(n,n);for(let i=0;i<n;i++)edges.push([i,n+i]);
  }else if(type==="Octahedron"){
    ring(6,90);for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(j-i!==3)edges.push([i,j]);
  }else if(type==="Icosahedron"){
    ring(5,98);ring(5,47,-Math.PI/2+Math.PI/5);
    points.push([0,0],[0,-137]);
    cycle(5);cycle(5,5);
    for(let i=0;i<5;i++)edges.push([i,5+i],[i,5+(i+4)%5],[i,11],[i+5,10]);
  }else if(type==="3×3 rook graph"){
    for(let i=0;i<9;i++)points.push([(i%3-1)*65,(Math.floor(i/3)-1)*65]);
    for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(i%3===j%3||Math.floor(i/3)===Math.floor(j/3))edges.push([i,j]);
  }else if(type==="Clebsch"){
    ring(8,99);ring(8,52,-Math.PI/2+Math.PI/8);
    const pop=n=>{let c=0;while(n){n&=n-1;c++;}return c;};
    const sets=Array.from({length:32},(_,i)=>i).filter(i=>pop(i)%2===0);
    for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(pop(sets[i]^sets[j])===4)edges.push([i,j]);
  }else if(type==="Wagner"){
    ring(8,94);cycle(8);for(let i=0;i<4;i++)edges.push([i,i+4]);
  }else if(type==="Shrikhande"){
    for(let i=0;i<16;i++)points.push([(i%4-1.5)*60,(Math.floor(i/4)-1.5)*60]);
    for(let i=0;i<16;i++)for(let j=i+1;j<16;j++){
      const a=(j%4-i%4+4)%4,b=(Math.floor(j/4)-Math.floor(i/4)+4)%4;
      if((b===0&&(a===1||a===3))||(a===0&&(b===1||b===3))||(a===b&&(a===1||a===3)))edges.push([i,j]);
    }
  }else if(type==="Schläfli"){
    // Disjointness graph of the 27 lines E_i,Q_i,L_ij on a cubic surface.
    ring(6,94);ring(6,48,-Math.PI/2+Math.PI/6);ring(15,125);
    const pairs=[];
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
    for(let i=0;i<27;i++)for(let j=i+1;j<27;j++){
      let adj=false;
      if(j<6||i>=6&&j<12)adj=true;
      else if(i<6&&j<12)adj=i===j-6;
      else if(i<12&&j>=12)adj=!pairs[j-12].includes(i%6);
      else if(i>=12)adj=pairs[i-12].filter(k=>pairs[j-12].includes(k)).length===1;
      if(adj)edges.push([i,j]);
    }
  }else if(type==="K₅"){ring(5,87);for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);}
  else if(type==="C₇"){ring(7,87);cycle(7);}
  return {points,edges};
}
// Only the first launch is the real arXiv publication. Later editorial
// events and sequel launches are fiction and cannot change its identifier.
export function publicationPhase(volume,version,age,ignition){
  if(volume!==3||version!==1)return "published";
  if(age<ignition+4)return "pending";
  return age<ignition+12?"announced":"published";
}
const GRAPH_TYPES=["C₅","K₄","Petersen","K₃,₃","Cube","Triangular prism","Octahedron","Icosahedron","3×3 rook graph","Clebsch","K₅","C₇","Wagner","Shrikhande","Schläfli"];
// Preview keys are stable; the menu and the isolated simulation use the same list.
export const SCENE_GROUPS=[
  {label:"Campus & visitors",scenes:[
    ["pirate-solve","Pirates: Steiner EPPA discovery & cannon battle"],
    ["pirate-decline","Pirates: not solved yet"],
    ["bananas","Colin: bananas, a fall and a theorem"],
    ["eva-palace","Eva rebuilds the mathematical rocket palace"],
    ["eva-modern","Eva rebuilds the rocket workshop in modern architecture"],
    ["eva-slide","Eva builds a toboggan — everyone takes a ride"],
    ["sofia-snow","Sofia’s snowball battle and the campus police"],
    ["butterflies","Manuel: relational banana butterflies"],
    ["pinsker-opera","Michael Pinsker’s tragic opera with robotic orchestra"],
    ["jakub-penguins","Jakub and seven mathematical penguins: the pigeonhole principle"],
    ["balko-erdos-szekeres","Balko, Erdős & Szekeres: the unhappy Happy Ending"],
    ["visitor-David","David's visit"],["visitor-Manuel Bodirsky","Manuel Bodirsky's visit"],["visitor-Michael Pinsker","Michael Pinsker's visit"],
    ["adam-solo","Adam's Excel breakthrough"],["adam-sport","Adam and Sofia's run"],["adam-party","Adam and Max's pushout dance"],
    ["maria-ride","Mariaclara rides the rocket"],["maria-stars","Mariaclara watches the stars"],["max-board","Max at the blackboard"],
    ["proofreading","Sofia's proofreading chase"],["counterexample","Řehoř tames a counterexample"],
    ["coffee","Štěpán brings Sofia a cappuccino"],["refuse","Sofia refuses a beer"],["plzen","Honza's Plzeň breakthrough"],["unetice","Honza's Únětice lecture"]]},
  {label:"Launch & editorial theatre",scenes:[["launch","Gather, push, countdown & liftoff"],["accept","Referee report: acceptance & party"],["revise","Referee report: revision & recovery"],["party","Acceptance party"],["landing","Rocket landing & repair"]]},
  ...[["math","Proof sketches"],["joke","Cabaret sketches"]].map(([kind,label])=>({label,scenes:CABARET_TITLES[kind].map((title,index)=>[kind+"-"+index,title])}))
];
const SCENE_LABELS=new Map(SCENE_GROUPS.flatMap(g=>g.scenes));
export function simulation(W,H,seed=12345,preview=null){
  if(preview!==null&&!SCENE_LABELS.has(preview))throw new RangeError("Unknown animation scene: "+preview);
  let rng=seed>>>0;
  const random=()=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng/4294967296};
  const range=(a,b)=>a+(b-a)*random();
  const colors=["#ffcf62","#ff6b99","#a58bff","#6cf1e2","#ff875b","#79caff","#fff5bb"];
  const ground=H-55, pad=ground-50;
  let fireworkCeiling=H*.23;
  const setFireworkCeiling=y=>{if(Number.isFinite(y))fireworkCeiling=Math.max(H*.23,Math.min(ground-8,y));};
  const workshopX=W*.76;
  const rocket={x:workshopX,y:pad,oldY:pad,oldX:workshopX};
  const planes=[], shells=[], sparks=[], smoke=[], rings=[], stars=[], graphs=[], parachutes=[], captions=[];
  const stats={bursts:0,rocket:0,fireworks:0,landed:0,rescued:0,graphs:0,launches:0,flown:0,departed:0,vertexPops:0,vertexSparks:0,breakthroughs:0,mathPoints:0,meetings:0,collabSeconds:0,drinks:0,refused:0,jointBreakthroughs:0,accepted:0,revisions:0,returns:0,applause:0,manualRides:0,campusResets:0,boardClicks:0};
  let t=0,wave=0,nextShell=5,nextPuff=0,burstNumber=0,volume=3,version=1,start=0,launched=false,assemblyCelebrated=false,reviewCounted=false,returnCounted=false;
  const cycleDuration=CYCLE_DURATION,openingDuration=5,gatherDuration=5,countdown=10,rolloutDuration=5,flightSpacing=3.4;
  const readyAt=READY_AT,reviewStart=REVIEW_START;
  let ignition=openingDuration+gatherDuration+rolloutDuration+countdown;
  const schedule=Array.from({length:7},(_,i)=>.15+i*flightSpacing);
  const local=()=>t-start;
  const gatherStart=()=>volume===3&&version===1?openingDuration:0;
  const rolloutStart=()=>gatherStart()+gatherDuration;
  const rolloutEnd=()=>rolloutStart()+rolloutDuration;
  // Leave room for the first mission's aircraft, banners and rescued proofs
  // to clear naturally before the Christmas handoff. Later missions and
  // on-demand previews retain their usual timetable.
  const researchStart=()=>ignition+(volume===3&&version===1&&!preview?33:22);
  const director=createResearchDirector(seed,W,CABARET_COUNTS);
  const referee=createRefereeDirector(seed);
  let report=referee(volume,version),boardBase="C₅";
  let researchPlan=director.next(researchStart(),reviewStart,workshopX,volume);
  let palaceBuilt=false,slideBuilt=false,missions=0,palaceStyle="classical",evaReturn=false,rebuildSlide=false,snowDone=false,penguinSlot=0;
  let rideQueue=0,rideStart=-Infinity,ridePerson=-1,applauseAt=-Infinity,manualBoard=null;
  if(!preview){if((seed%2)===0)snowDone=scheduleSnow(researchPlan);if(!snowDone)schedulePinskerOpera(researchPlan);}
  let chalkEvents=boardEvents(researchStart(),reviewStart,volume,version,researchPlan.guestSeed,researchPlan);
  const assemblyStart=()=>report.outcome==="accept"?PARTY_END:TOW_END;
  const milestones=()=>researchPlan.discoveries;
  const phase=()=>{
    const a=local();
    if(a<gatherStart())return "night";
    if(a<rolloutStart())return "gather";
    if(a<rolloutEnd())return "rollout";
    if(a<ignition)return "countdown";
    if(a<researchStart())return "celebration";
    if(a<reviewStart)return "research";
    return reviewPhase(a,report);
  };
  const roll=()=>Math.max(0,Math.min(1,(local()-rolloutStart())/rolloutDuration));
  const rollX=()=>W*.5+(workshopX-W*.5)*(1-roll())**1.25;
  const label=()=> "EPPA "+roman(volume)+(version>1?" v"+version:"");
  const nextLabel=()=>report.outcome==="revise"?"EPPA "+roman(volume)+" v"+(version+1):"EPPA "+roman(volume+1);
  const chalk=()=>{
    return manualBoard?boardAt(local(),manualBoard.design,chalkEvents.filter(e=>e.begin>manualBoard.age)):boardAt(local(),boardBase,chalkEvents);
  };
  const palaceProgress=()=>palaceBuilt?1:evaRenovationProgress(researchPlan,local());
  const slideProgress=()=>slideBuilt?1:evaSlideProgress(researchPlan,local());
  function cue(x,y,text){captions.push({x,y,age:0,life:2.6,text});}
  function actionAt(x,y,shift=false){
    if(!Number.isFinite(x)||!Number.isFinite(y)||x<0||x>W||y<0||y>H)return null;
    const l=evaSlideLayout(W,ground),shopW=Math.min(146,W*.29);
    if(slideProgress()>.99){
      const nearTrack=Array.from({length:25},(_,i)=>l.point(i/24)).some(p=>Math.hypot(x-p.x,y-p.y)<17);
      if(nearTrack||(Math.abs(x-l.x)<38&&y>=l.top-40&&y<=l.top+10)||(Math.abs(x-l.ladder)<14&&y>=l.top&&y<ground-16))return shift?"reset":"ride";
    }
    if(palaceProgress()>.99&&x>=workshopX-shopW/2-5&&x<=workshopX+shopW/2+5&&y>=ground-205&&y<=ground-60)return "reset";
    if(Math.abs(x-W*.18)<=Math.min(114,W*.23)/2+4&&y>=ground-116&&y<=ground-56)return "board";
    if(Math.hypot(x-W*.84,y-H*.19)<33)return "moon";
    if(y>=ground-56&&y<=ground+2)return "applause";
    if(y>fireworkCeiling+55&&y<ground-40)return "fireworks";
    return null;
  }
  function interact(x,y,shift=false){
    const action=actionAt(x,y,shift);if(!action)return null;
    if(action==="reset"){
      if(!palaceProgress()&&!slideProgress())return null;
      rebuildSlide=rebuildSlide||slideProgress()>.99;
      palaceBuilt=false;slideBuilt=false;researchPlan.eva=null;evaReturn=true;rideQueue=0;rideStart=-Infinity;stats.campusResets++;
      cue(workshopX,ground-140,"Campus reset — Eva will return!");
      for(let i=0;i<20;i++)puff(workshopX+range(-45,45),ground-10,range(-40,40),range(-70,-12),"#d7c6a9",range(5,15),range(.8,2));
    }else if(action==="ride"){
      rideQueue=Math.min(5,rideQueue+1);if(preview==="eva-slide")previewUntil=Math.min(reviewStart-.1,Math.max(previewUntil,(researchPlan.eva?.end??local())+5+rideQueue*4.4));cue(x,y-14,"One more toboggan ride!");
    }else if(action==="board"){
      if(chalk().event){cue(x,y-12,"A mathematician is at work!");return action;}
      const index=GRAPH_TYPES.indexOf(chalk().design);manualBoard={age:local(),design:GRAPH_TYPES[(index+1)%GRAPH_TYPES.length]};stats.boardClicks++;
      cue(x,y-10,"New graph on the chalkboard!");
    }else if(action==="applause"){
      applauseAt=t;stats.applause++;cue(x,ground-72,"Bravo!");
    }else{
      const by=action==="moon"?Math.max(fireworkCeiling+75,H*.36):y;
      burst(x,by,"#ffe78a",55,"firework",true);
      if(action==="moon")burst(Math.max(32,x-W*.15),by+45,"#9fe5ef",48,"firework",true);
    }
    return action;
  }
  function manualRider(){
    const s=t-rideStart;if(s<0||s>=4.2)return null;
    const l=evaSlideLayout(W,ground),wait=l.ladder+12,base=ground-12;
    if(s<1.2)return {person:ridePerson,x:wait+(l.x-wait)*Math.min(1,s/1.2),y:base+(l.top-base)*Math.min(1,s/1.2),pose:"run",walk:1.6,facing:-1};
    if(s<3.2){const f=(s-1.2)/2,u=f*f*(3-2*f);return {person:ridePerson,...l.point(u),u,riding:true,pose:"toboggan",walk:0,facing:-1};}
    return {person:ridePerson,x:l.point(1).x,y:base,pose:"cheer",walk:0,facing:1};
  }
  function sceneBusy(){
    const a=local(),p=researchPlan;
    return [p.eva,p.snow,p.banana,p.adam,p.pirates,p.penguins,p.balko,p.visitor?.name?p.visitor:null,...p.antics,...chalkEvents,...p.deliveries].filter(Boolean).some(e=>a<e.end+1&&a+4.3>e.begin);
  }
  for(let i=0;i<110;i++)stars.push({x:random()*W,y:random()*ground,r:range(.45,1.65),phase:range(0,6.28)});
  function rocketY(at){const u=Math.max(0,at-ignition);return pad-20*u-27*u*u;}
  function plane(i){
    const d=i%2===0?1:-1, x=d===1?-55:W+55;
    // First pilot crosses the rising rocket's corridor, but all crashes
    // require a real hit, not a scheduled explosion.
    const crossing=ignition+1.85;
    const crossingFlight=i===Math.max(0,Math.floor((ignition-rolloutStart()-2-.15)/flightSpacing))&&(volume===3||volume%4===0);
    const speed=crossingFlight?(W*.5+55)/(crossing-rolloutStart()-schedule[i]):range(90,147)+W*.045;
    const y=crossingFlight?rocketY(crossing):range(H*.53,H*.72);
    stats.flown++;
    planes.push({id:i,x,y,baseY:y,oldX:x,oldY:y,d,speed,phase:range(0,6.28),color:colors[i%colors.length],state:"flying",angle:0,vy:0,vx:0,crashedAt:0,crossingFlight,banner:label()+" launch to arXiv"});
  }
  function burst(x,y,color,count=66,kind="firework",forceGraph=false){
    if(kind==="firework")stats.bursts++;
    rings.push({x,y,r:4,age:0,color});
    for(let i=0;i<count;i++){
      const a=i*6.283185/count+range(-.13,.13), speed=range(22,74);
      sparks.push({x,y,ox:x,oy:y,vx:Math.cos(a)*speed,vy:Math.sin(a)*speed,life:range(1.8,3),max:3,color,size:range(1.1,2.8),kind});
    }
    if(kind==="firework"&&(++burstNumber%2===0||forceGraph)){
      const type=GRAPH_TYPES[Math.floor((burstNumber-1)/2)%GRAPH_TYPES.length];
      const template=graphTemplate(type);
      const points=template.points.map(([vx,vy])=>{
        const p={x,y,ox:x,oy:y,vx:vx*.67,vy:vy*.67,life:3.4,max:3.4,color,size:3.1,kind:"firework",popAt:1.92+(template.points.length>=16?.24:0)+range(0,.28),popped:false};
        sparks.push(p);return p;
      });
      graphs.push({points,edges:template.edges,type,color,age:0});stats.graphs++;
      if(graphs.length>18)graphs.splice(0,graphs.length-18);
    }
  }
  // A graph is visible as a coherent drawing before its vertices turn into
  // little starbursts. Each vertex pops once, with a short stagger.
  function popVertex(p,n){
    const count=n<=6?8:n<=12?6:5;
    const base=range(0,Math.PI*2);
    stats.vertexPops++;
    for(let j=0;j<count&&sparks.length<2000;j++){
      const a=base+j*2*Math.PI/count+range(-.14,.14);
      const speed=range(13,36)*(n<=6?1.13:1);
      const life=range(1.05,1.85);
      sparks.push({x:p.x,y:p.y,ox:p.x,oy:p.y,
        vx:p.vx*.32+Math.cos(a)*speed,vy:p.vy*.32+Math.sin(a)*speed,
        life,max:life,color:j===0?"#fff1c5":p.color,size:range(1.2,2.3),kind:"vertexburst"});
      stats.vertexSparks++;
    }
  }
  function puff(x,y,vx,vy,color,r=5,life=.8){
    smoke.push({x,y,vx,vy,color,r,age:0,life});
  }
  function crash(p,source){
    if(p.state!=="flying")return;
    p.state="falling";p.crashedAt=t;p.vx=p.d*p.speed*.52;p.vy=-28;p.angle=0;
    stats[source]++;
    const calls=["NOT A COUNTEREXAMPLE!","EPPA does not extend to aviation.","I blame Reviewer 2.","Proof by crash induction.","Please do NOT type c.","My extension chord snapped!","Automorphism not found!","Airspace is not homogeneous."];
    captions.push({x:p.x,y:p.y-22,age:0,life:2.2,text:calls[(stats.rocket+stats.fireworks-1)%calls.length]});
    parachutes.push({x:p.x,y:p.y,vx:p.d*range(9,23),vy:-26,age:0,landed:false,phase:range(0,6.28),label:["LEMMA","arXiv","DBW","QED","c","Lean","EPPA","PDF"][p.id%8]});
    burst(p.x,p.y,"#ffb55d",22,"debris");
    for(let i=0;i<7;i++)puff(p.x,p.y,range(-45,45),range(-60,10),"#8c91aa",range(5,12),range(.7,1.6));
  }
  function dist2(ax,ay,bx,by){return (ax-bx)**2+(ay-by)**2;}
  // Swept point against a moving circular target in relative coordinates.
  function hit(ax,ay,bx,by,px,py,qx,qy,r){
    const x=ax-px,y=ay-py,dx=bx-qx-x,dy=by-qy-y;
    const len=dx*dx+dy*dy;
    const u=len?Math.max(0,Math.min(1,-(x*dx+y*dy)/len)):0;
    return (x+u*dx)**2+(y+u*dy)**2<=r*r;
  }
  function fireworkHit(s,p,r){
    if(s.x<0||s.x>W)return false;
    // Swept ellipse approximates the fuselage's actual narrow silhouette.
    return hit(s.ox,s.oy*2.0,s.x,s.y*2.0,p.oldX,p.oldY*2.0,p.x,p.y*2.0,r);
  }
  function rocketHit(p){
    // Cover the rocket's body and nose with overlapping collision circles.
    for(const offset of [-29,-10,12,28])
      if(hit(rocket.oldX,rocket.oldY+offset,rocket.x,rocket.y+offset,p.oldX,p.oldY,p.x,p.y,25))return true;
    return false;
  }
  function shell(breakthrough=false){
    // Blooms are now in the middle/lower sky, with space above for the HUD.
    const duration=range(2.1,3.1);
    const low=random()<.12;
    const tx=range(W*.15,W*.85);
    const ty=Math.min(ground-55,Math.max(fireworkCeiling+110,low?range(H*.52,H*.58):range(H*.39,H*.49)));
    const x=tx+range(-38,38);
    shells.push({x,y:ground,ox:x,oy:ground,sx:x,sy:ground,tx,ty,age:0,duration,
      color:breakthrough?"#ffdb83":colors[Math.floor(random()*colors.length)],trail:[{x,y:ground}],nextTrail:.07,breakthrough});
  }
  function step(dt){
    t+=dt;
    if(evaRenovationProgress(researchPlan,local())>=1){palaceBuilt=true;palaceStyle=researchPlan.eva.style??"classical";}
    if(evaSlideProgress(researchPlan,local())>=1)slideBuilt=true;
    if(local()>=cycleDuration){
      boardBase=manualBoard?boardAt(cycleDuration,manualBoard.design,chalkEvents.filter(e=>e.begin>manualBoard.age)).newDesign:boardAt(cycleDuration,boardBase,chalkEvents).newDesign;manualBoard=null;
      start+=cycleDuration;
      if(report.outcome==="accept"){volume++;version=1;}else version++;
      report=referee(volume,version);wave=0;ignition=gatherDuration+rolloutDuration+countdown;
      launched=false;assemblyCelebrated=false;reviewCounted=false;returnCounted=false;nextShell=t;
      researchPlan=director.next(researchStart(),reviewStart,workshopX,volume);
      missions++;
      if(!preview){
        if(!palaceBuilt&&(missions===1||evaReturn)){scheduleEva(researchPlan,seed%2===0?"modern":"classical");evaReturn=false;}
        else if(palaceBuilt&&!slideBuilt&&(missions===2+((seed>>>1)%3)||rebuildSlide)){scheduleEva(researchPlan,palaceStyle,"slide");rebuildSlide=false;}
        else if(!snowDone&&missions>=2)snowDone=scheduleSnow(researchPlan);
        if(!researchPlan.eva&&!researchPlan.snow){
          // A recurring but infrequent guest, independent of the Christmas show.
          // Count only eligible cycles; keep the other established cameos.
          const slot=penguinSlot++;
          if((slot+((seed>>>3)%4))%4===0)schedulePenguins(researchPlan);
          else if((slot+((seed>>>3)%4))%4===2)scheduleBalko(researchPlan);
          if(!researchPlan.penguins&&!researchPlan.balko)schedulePinskerOpera(researchPlan);
        }
      }
      chalkEvents=boardEvents(researchStart(),reviewStart,volume,version,researchPlan.guestSeed,researchPlan);
      // Re-stage without sweeping the collision volume across the screen.
      rocket.x=rocket.oldX=rollX();rocket.y=rocket.oldY=pad;
    }
    const age=local();
    if(rideQueue>0&&slideBuilt&&!manualRider()&&phase()==="research"&&age+4.3<reviewStart&&!sceneBusy()){
      rideQueue--;ridePerson=(ridePerson+1)%5;rideStart=t;stats.manualRides++;
      if(preview)previewUntil=Math.min(reviewStart-.1,Math.max(previewUntil,age+4.4+(rideQueue?5:0)));
    }
    rocket.oldX=rocket.x;rocket.oldY=rocket.y;
    rocket.y=rocketY(age);
    rocket.x=rollX()+(age>ignition?Math.sin((age-ignition)*2.3)*Math.min(7,(age-ignition)*1.5):0);
    const ret=report.outcome==="revise"?returnedRocket(age,W,pad,workshopX):null;
    if(ret){rocket.x=ret.x;rocket.y=ret.y;}
    if(!reviewCounted&&age>=READING_END){reviewCounted=true;if(report.outcome==="accept")stats.accepted++;else stats.revisions++;}
    if(ret?.landed&&!returnCounted){returnCounted=true;burst(rocket.x,ground-15,"#e8a76d",28,"debris");stats.returns++;for(let i=0;i<16;i++)puff(rocket.x,ground-12,range(-55,55),range(-23,2),"#bda487",range(9,20),range(1,2));}
    if(phase()==="party"&&t>=nextShell){shell(true);nextShell=t+range(2.2,3.1);}
    if(!launched&&age>=ignition){launched=true;stats.launches++;}
    while(wave<schedule.length&&age>=rolloutStart()+schedule[wave])plane(wave++);
    if(age>=rolloutStart()&&age<ignition+12&&t>=nextShell){
      shell();nextShell=t+range(2,3.2);
    }
    if(phase()==="research"){
      const result=director.advance(researchPlan,age);
      stats.mathPoints+=result.points;stats.meetings+=result.meetings;stats.collabSeconds+=result.collabSeconds;
      stats.drinks+=result.drinks;stats.refused+=result.refused;
      if(result.breakthrough){
        shell(true);stats.breakthroughs++;
        if(result.joint)stats.jointBreakthroughs++;
      }
    }
    if(!assemblyCelebrated&&age>=assemblyStart()+8){
      shell(true);stats.breakthroughs++;assemblyCelebrated=true;
    }
    if((ret?ret.flame:age>ignition-.5&&age<researchStart())&&rocket.y>-90&&t>=nextPuff){
      for(let i=0;i<5;i++)puff(rocket.x+range(-9,9),rocket.y+37,range(-27,27),range(25,100),i<2?"#ffbb58":"#92a2c0",range(5,13),range(.55,1.25));
      nextPuff=t+.033;
    }
    for(const p of planes){
      p.oldX=p.x;p.oldY=p.y;
      if(p.state==="flying"){
        p.x+=p.d*p.speed*dt;p.y=p.baseY+(p.crossingFlight?0:Math.sin(t*1.7+p.phase)*6);
        if(age>=ignition&&age<researchStart()&&rocket.y>-90&&rocketHit(p))crash(p,"rocket");
      }else if(p.state==="falling"){
        p.vy+=185*dt;p.x+=p.vx*dt;p.y+=p.vy*dt;p.angle+=p.d*3.6*dt;
        if(random()<dt*23)puff(p.x,p.y,range(-25,25),range(-28,5),"#a1a5bb",range(4,9),1);
        if(p.y>=ground-12){p.state="landed";p.y=ground-12;stats.landed++;burst(p.x,p.y,"#ffad65",16,"debris");for(let i=0;i<8;i++)puff(p.x,p.y,range(-35,35),range(-65,-15),"#777f9a",range(6,12),1.6);}
      }
    }
    for(let i=shells.length-1;i>=0;i--){
      const s=shells[i];s.ox=s.x;s.oy=s.y;s.age+=dt;const u=Math.min(1,s.age/s.duration);
      s.x=s.sx+(s.tx-s.sx)*u;s.y=s.sy+(s.ty-s.sy)*(1-(1-u)**1.55);
      if(s.age>=s.nextTrail){s.trail.push({x:s.x,y:s.y});s.nextTrail+=.07;if(s.trail.length>20)s.trail.shift();}
      let contact=false;
      for(const p of planes)if(p.state==="flying"&&fireworkHit(s,p,7)){crash(p,"fireworks");contact=true;break;}
      if(contact||u>=1){burst(s.x,s.y,s.color,66,"firework",s.breakthrough);shells.splice(i,1);}
    }
    for(const s of sparks){
      s.ox=s.x;s.oy=s.y;s.vy+=15*dt;s.vx*=Math.exp(-.37*dt);s.vy*=Math.exp(-.29*dt);
      s.x+=s.vx*dt;s.y+=s.vy*dt;s.life-=dt;
      if((s.kind==="firework"||s.kind==="vertexburst")&&s.life>.12)for(const p of planes){
        if(p.state==="flying"&&fireworkHit(s,p,s.kind==="vertexburst"?5:8)){crash(p,"fireworks");s.life=0;break;}
      }
    }
    for(let i=sparks.length-1;i>=0;i--)if(sparks[i].life<=0)sparks.splice(i,1);
    if(sparks.length>2000)sparks.splice(0,sparks.length-2000);
    for(const s of smoke){s.x+=s.vx*dt;s.y+=s.vy*dt;s.age+=dt;s.r+=12*dt;}
    for(let i=smoke.length-1;i>=0;i--)if(smoke[i].age>=smoke[i].life)smoke.splice(i,1);
    if(smoke.length>700)smoke.splice(0,smoke.length-700);
    for(const r of rings){r.age+=dt;r.r+=54*dt;}
    for(let i=rings.length-1;i>=0;i--)if(rings[i].age>1.05)rings.splice(i,1);
    for(const g of graphs){
      g.age+=dt;
      for(const p of g.points){
        if(!p.popped&&p.life>0&&g.age>=p.popAt){
          p.popped=true;
          popVertex(p,g.points.length);
          // Remove the original vertex and its incident luminous edges.
          p.life=0;
        }
      }
    }
    for(let i=graphs.length-1;i>=0;i--)if(graphs[i].age>3.4)graphs.splice(i,1);
    for(const c of captions){c.age+=dt;c.y-=16*dt;}
    for(let i=captions.length-1;i>=0;i--)if(captions[i].age>captions[i].life)captions.splice(i,1);
    for(const p of parachutes){
      p.age+=dt;
      if(!p.landed){
        p.vy=Math.min(43,p.vy+100*dt);p.x=Math.max(16,Math.min(W-16,p.x+(p.vx+Math.sin(t*2+p.phase)*9)*dt));p.y+=p.vy*dt;
        if(p.y>=ground-10){p.y=ground-10;p.landed=true;stats.rescued++;captions.push({x:p.x,y:p.y-12,age:0,life:1.6,text:"QED. Safely extended."});}
      }
    }
    for(let i=parachutes.length-1;i>=0;i--)if(parachutes[i].age>18)parachutes.splice(i,1);
    for(let i=planes.length-1;i>=0;i--){
      const p=planes[i],done=p.state==="flying"&&(p.d===1?p.x>W+280:p.x<-280);
      if(done)stats.departed++;
      if(done||p.state==="landed"&&t-p.crashedAt>6||p.state==="falling"&&(p.x<-100||p.x>W+100))planes.splice(i,1);
    }
  }
  // An on-demand scene lives in a separate world with its own clock and
  // research/referee state. Never seek, mutate or consume the normal show.
  let previewUntil=null;
  if(preview){
    const p=researchPlan,begin=64;
    p.preview=preview;p.snow=null;p.penguins=null;p.balko=null;p.banana=null;p.adam=null;p.pirates=null;p.antics=[];p.deliveries=[];p.visitor={name:null};
    chalkEvents=[];p.guestSeed=0;p.nextThreshold=Infinity;
    let from=begin-1,to=begin+12;
    if(preview==="eva-palace"||preview==="eva-modern"){
      p.eva={begin,end:begin+EVA_SPAN,style:preview==="eva-modern"?"modern":"classical",kind:"architecture"};to=p.eva.end+4;
    }else if(preview==="eva-slide"){
      palaceBuilt=true;palaceStyle=seed%2===0?"modern":"classical";
      p.eva={begin,end:begin+EVA_SLIDE_SPAN,style:palaceStyle,kind:"slide"};to=p.eva.end+4;
    }else if(preview==="sofia-snow"){
      p.snow={begin,end:begin+SNOW_SPAN};to=p.snow.end+1;
    }else if(preview==="jakub-penguins"){
      p.penguins={begin,end:begin+PENGUIN_SPAN,cast:createPenguinDebate(seed)};to=p.penguins.end+1;
    }else if(preview==="balko-erdos-szekeres"){
      p.balko={begin,end:begin+BALKO_SPAN};to=p.balko.end+1;
    }else if(preview==="pinsker-opera"){
      p.visitor={name:"Michael Pinsker",begin,end:begin+OPERA_SPAN,side:1,opera:true,remark:"A tragic opera in one act."};
      to=p.visitor.end+2;
    }else if(preview.startsWith("pirate-")){
      const outcome=preview.slice(7),span=outcome==="solve"?29:16;
      p.pirates={outcome,begin,end:begin+span,discovered:false};to=p.pirates.end+1;
      if(outcome==="solve")chalkEvents.push({begin:begin+span*.40,end:begin+span*.62,author:0,design:"steiner-closure",pirates:true});
    }else if(preview==="bananas"||preview==="butterflies"){
      p.banana={kind:preview,begin,end:begin+34,victim:seed%4,source:seed%4===0?1:seed%4-1,theorem:BANANA_THEOREMS[seed%BANANA_THEOREMS.length],reaction:seed};
      if(preview==="bananas")chalkEvents.push({begin:begin+20.3,end:begin+25.5,author:p.banana.victim,design:p.banana.theorem.id,banana:true});
      to=p.banana.end+1;
    }else if(preview.startsWith("visitor-")){
      const name=preview.slice(8),remarks={David:"Nothing interesting!", "Manuel Bodirsky":"Have you tried adding another relation?", "Michael Pinsker":"Surely there is a clone for that."};
      p.visitor={name,begin,end:begin+9,side:seed%2?1:-1,remark:remarks[name]};to=p.visitor.end+1;
    }else if(preview.startsWith("adam-")){
      const kind=preview.slice(5),span=kind==="solo"?12:18;
      p.adam={kind,begin,end:begin+span,side:seed%2?1:-1};to=p.adam.end+1;
      if(kind==="party")chalkEvents.push({begin,end:begin+span,author:"Max",design:"pushout",adamParty:true});
    }else if(preview==="maria-ride"||preview==="launch"){
      from=preview==="launch"?0:rolloutEnd()-1;to=researchStart()-2;
    }else if(preview==="maria-stars"){
      from=researchStart()+2;to=researchStart()+14;
    }else if(preview==="max-board"){
      chalkEvents.push({begin,end:begin+12,author:"Max",design:"category"});to=begin+13;
    }else if(preview==="proofreading"||preview==="counterexample"){
      p.antics=[{kind:preview,begin,end:begin+9,direction:seed%2?1:-1,graph:"Petersen",task:"Proofread every lemma!"}];to=begin+10;
    }else if(["coffee","refuse","plzen","unetice"].includes(preview)){
      const person=["coffee","refuse"].includes(preview)?0:1,drink=preview==="coffee"?"cappuccino":preview==="refuse"?"plzen":preview;
      p.deliveries=[{person,drink,begin,arrival:begin+2.4,end:begin+6.5,mode:drink==="cappuccino"?"stepan":"parachute",side:1,reaction:drinkReaction(person,drink),served:false}];
    }else if(/^(math|joke)-/.test(preview)){
      const [kind,index]=preview.split("-");p.previewCabaret={kind,index:Number(index),begin,end:begin+20};to=begin+21;
    }else{
      const outcome=["accept","party"].includes(preview)?"accept":"revise";
      const index=seed%REPORTS[outcome].length;
      report={...REPORTS[outcome][index],outcome,index,volume,version};
      from=preview==="party"||preview==="landing"?READING_END-.1:REVIEW_START-.1;
      to=outcome==="accept"?PARTY_END:READY_AT;
    }
    previewUntil=to;t=Math.max(0,from);p.lastTick=Math.max(p.start,t);
    // The preview starts before the selected action, not after a fast-forward
    // through unrelated scenes. Skip only already-past launch effects.
    launched=t>=ignition;reviewCounted=t>=READING_END;
    wave=schedule.filter(at=>rolloutStart()+at<t).length;
    nextShell=t;rocket.x=rocket.oldX=rollX();rocket.y=rocket.oldY=rocketY(t);
  }
  return {preview,get previewUntil(){return previewUntil},W,H,ground,pad,workshopX,rocket,planes,shells,sparks,smoke,rings,stars,graphs,parachutes,captions,stats,step,hit,crash,burst,interact,actionAt,get manualRider(){return manualRider()},get rideQueue(){return rideQueue},get applauding(){return t-applauseAt<2.2},get snow(){return snowSceneAt(researchPlan,local(),W,ground)},setFireworkCeiling,get fireworkCeiling(){return fireworkCeiling},cycleDuration,countdown,rolloutDuration,openingDuration,gatherDuration,readyAt,reviewStart,get assemblyStart(){return assemblyStart()},get gatherStart(){return gatherStart()},get report(){return report},get version(){return version},get nextLabel(){return nextLabel()},get board(){return chalk()},get boardEvents(){return chalkEvents},get returning(){return report.outcome==="revise"?returnedRocket(local(),W,pad,workshopX):null},get t(){return t},get age(){return local()},get volume(){return volume},get ignition(){return ignition},get label(){return label()},get roll(){return roll()},get rolloutStart(){return rolloutStart()},get rolloutEnd(){return rolloutEnd()},get researchStart(){return researchStart()},get milestones(){return milestones()},get research(){return researchPlan},get palaceProgress(){return palaceProgress()},get palaceStyle(){return palaceBuilt?palaceStyle:researchPlan.eva?.style??"classical"},get slideProgress(){return slideProgress()},get phase(){return phase()}};
}
if(typeof document!=="undefined")(function install(simulation){
  "use strict";
  const key="eppa-iii-launch-20261215-v11", title="EPPA III launch to arXiv";
  const articleID=document.querySelector('meta[name="eppa-arxiv-id"]')?.content;
  const article=/^\d{4}\.\d{5}$/.test(articleID??"")?{
    id:articleID,url:"https://arxiv.org/abs/"+articleID
  }:null;
  const style=document.createElement("style");
  style.textContent=`
  #eppaLaunchDialog{position:fixed;inset:0;width:100%;height:100%;height:100dvh;max-width:none;max-height:none;margin:0;padding:0;border:0;overflow:hidden;background:#08152f;color:#fff;font-family:system-ui,sans-serif;box-sizing:border-box;z-index:2147483647}
  #eppaLaunchDialog::backdrop{background:#08152f}
  #eppaLaunchDialog canvas{position:absolute;inset:0;width:100%;height:100%;display:block;pointer-events:none}
  #eppaLaunchDialog .launch-hud{position:absolute;top:clamp(12px,3vh,30px);left:0;right:0;text-align:center;padding:0 12px;pointer-events:none;text-shadow:0 2px 12px #08152f,0 0 20px #08152f}
  #eppaLaunchDialog .launch-kicker{font-size:clamp(10px,1.6vw,15px);letter-spacing:.24em;font-weight:750;color:#bceaff;text-transform:uppercase;margin:0 0 5px}
  #eppaLaunchDialog .launch-hud h2{font-size:clamp(24px,5.2vw,64px);line-height:1.05;margin:0;color:#fff8e5;font-weight:850;letter-spacing:-.035em}
  #eppaLaunchDialog .launch-status{font-size:clamp(13px,2vw,20px);font-weight:650;color:#ffe29b;margin:8px 0}
  #eppaLaunchDialog .launch-publication{display:inline-flex;align-items:center;gap:.45em;padding:5px 12px;border:1px solid #e3cb85;background:#122645e8;border-radius:999px;color:#ffe8ad;text-decoration:none;font-size:clamp(11px,1.8vw,15px);font-weight:750;pointer-events:auto}
  #eppaLaunchDialog .launch-publication[hidden]{display:none}
  #eppaLaunchDialog .launch-publication:focus-visible{outline:3px solid #facc6a;outline-offset:3px}
  #eppaLaunchDialog .launch-publication:hover{text-decoration:underline}
  #eppaLaunchDialog .launch-publication[data-publication="announced"]{background:#e8c980;color:#17233b;border-color:#fff1b1;box-shadow:0 0 20px #fbcf635c}
  @media(prefers-reduced-motion:no-preference){#eppaLaunchDialog .launch-publication[data-publication="announced"]{animation:launch-arxiv-award .5s ease-out both}@keyframes launch-arxiv-award{from{transform:translateY(-8px) scale(.93);opacity:.2}to{transform:none;opacity:1}}}
  /* Keep the entire control box strictly to the left of the launch corridor. */
  #eppaLaunchDialog .launch-score{position:absolute;bottom:max(6px,env(safe-area-inset-bottom));left:max(8px,env(safe-area-inset-left));display:flex;align-items:center;gap:5px;color:#e5efff;background:#10223bdb;border:1px solid #536c93;border-radius:7px;padding:3px 5px;font-size:clamp(9px,1.05vw,11px);line-height:1.18;pointer-events:none;width:max-content;max-width:min(176px,calc(50% - 48px));box-sizing:border-box}
  #eppaLaunchDialog .launch-score b{color:#ffe19a;display:block;font-size:inherit}
  #eppaLaunchDialog .launch-score svg{display:block;width:clamp(23px,3vw,34px);height:auto;flex:none;overflow:visible;filter:drop-shadow(0 1px 2px #071227)}
  #eppaLaunchDialog .launch-score .score-copy{min-width:0;overflow-wrap:anywhere}
  #eppaLaunchDialog .launch-status[data-countdown="true"]{font-variant-numeric:tabular-nums;font-size:clamp(18px,3.2vw,29px);letter-spacing:.035em}
  @media(max-width:520px){#eppaLaunchDialog .launch-score{gap:3px;padding:3px}#eppaLaunchDialog .launch-controls button{font-size:11px;padding:8px 9px;line-height:1.3}}
  #eppaLaunchDialog .launch-controls{max-width:48%;position:absolute;right:max(12px,env(safe-area-inset-right));bottom:max(12px,env(safe-area-inset-bottom));display:flex;gap:8px;align-items:center;flex-wrap:wrap;justify-content:flex-end}
  #eppaLaunchDialog .launch-voice{font-size:11px;padding:6px 10px}
  #eppaLaunchDialog .launch-sound[aria-pressed="true"]{background:#e8c980;color:#17233b;border-color:#fff1b1}
  #eppaLaunchDialog button:disabled{opacity:.52;cursor:default}
  @media(max-width:520px){#eppaLaunchDialog .launch-controls{gap:4px}#eppaLaunchDialog .launch-controls button{padding:7px 9px}}
  #eppaLaunchDialog button{background:#14294e;color:white;border:1px solid #b2ccee;border-radius:999px;padding:11px 16px;font:600 14px system-ui;cursor:pointer;box-shadow:0 2px 8px #08152f}
  #eppaLaunchDialog button:focus-visible,#eppaLaunchReplay:focus-visible{outline:3px solid #facc6a;outline-offset:3px}
  #eppaLaunchDialog .launch-easter{position:absolute;left:max(12px,env(safe-area-inset-left));bottom:calc(max(6px,env(safe-area-inset-bottom)) + 58px);z-index:2;padding:5px 9px;font-size:15px;line-height:1.2;opacity:.72}
  #eppaLaunchDialog .launch-easter:hover,#eppaLaunchDialog .launch-easter:focus-visible,#eppaLaunchDialog .launch-easter[aria-expanded="true"]{opacity:1}
  #eppaLaunchDialog .launch-scene-menu{position:absolute;z-index:3;left:max(12px,env(safe-area-inset-left));bottom:calc(max(6px,env(safe-area-inset-bottom)) + 98px);width:min(360px,calc(100% - 24px));box-sizing:border-box;padding:14px;background:#10223bf5;border:1px solid #8da7c7;border-radius:12px;box-shadow:0 6px 24px #08152f;color:#fff;display:grid;gap:10px;font-size:13px}
  #eppaLaunchDialog .launch-scene-menu[hidden]{display:none}
  #eppaLaunchDialog .launch-scene-menu select{width:100%;min-width:0;background:#172e50;color:#fff;border:1px solid #b2ccee;border-radius:6px;padding:8px;font:inherit}
  #eppaLaunchDialog .launch-scene-menu select:focus-visible{outline:2px solid #facc6a;outline-offset:2px}
  #eppaLaunchDialog .launch-scene-actions{display:flex;gap:6px;flex-wrap:wrap}
  #eppaLaunchDialog .launch-scene-actions button{font-size:12px;padding:8px 11px}
  #eppaLaunchDialog .launch-scene-note{margin:0;color:#c3d5eb;font-size:12px}
  #eppaLaunchDialog .launch-end{display:none;position:absolute;left:50%;top:51%;transform:translate(-50%,-50%);width:min(82%,520px);padding:24px 16px;border:1px solid #e3cb85;border-radius:14px;background:rgba(10,23,48,.92);box-shadow:0 0 36px #fbd06c38;text-align:center}
  #eppaLaunchDialog .launch-end.visible{display:block}
  #eppaLaunchDialog .launch-end strong{font-size:clamp(22px,5vw,46px);color:#ffe19a;display:block;line-height:1.1}
  #eppaLaunchDialog .launch-end p{color:#dfeafa;margin:12px 0}
  #eppaLaunchReplay{border:1px solid currentColor;border-radius:999px;padding:.45em .9em;font:inherit;font-weight:650;cursor:pointer;background:transparent;color:inherit;white-space:normal}
  `;
  document.head.append(style);
  const replay=document.createElement("button");replay.type="button";replay.id="eppaLaunchReplay";replay.textContent="🚀 Replay EPPA III launch";
  const nav=document.querySelector(".catalogue-nav")||document.querySelector(".reference-links")||document.querySelector("header");
  if(nav)nav.append(replay);else document.body.prepend(replay);
  let active=null;
  const rnd=(a,b)=>a+(b-a)*Math.random();
  function launch(christmasMode=false){
    // Fresh entropy for each replay, stable throughout that performance.
    const showSeed=globalThis.crypto?.getRandomValues?globalThis.crypto.getRandomValues(new Uint32Array(1))[0]:Math.floor(Math.random()*4294967296);
    if(active)return;
    const dialog=document.createElement("dialog");dialog.id="eppaLaunchDialog";dialog.setAttribute("aria-label",title);
    dialog.innerHTML='<canvas aria-hidden="true"></canvas><div class="launch-hud"><p class="launch-kicker">The EPPA III mission</p><h2>EPPA III launch to arXiv</h2><p class="launch-status" aria-hidden="true">Preparing for liftoff…</p><a class="launch-publication" hidden target="_blank" rel="noopener noreferrer"></a></div><span class="launch-announcement" aria-live="polite" style="position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)"></span><div class="launch-end"><strong>MISSION LAUNCHED!</strong><p>Graphs with small EPPA witnesses<br>Congratulations to the whole EPPA III crew.</p><button type="button" class="launch-enter">Explore the catalogue →</button></div><div class="launch-score" aria-hidden="true"><svg viewBox="0 0 90 105" aria-hidden="true"><ellipse cx="43" cy="99" rx="29" ry="4" fill="#09152a"/><path d="M31 78L27 95H15M54 78L60 95H72" fill="none" stroke="#a9bad1" stroke-width="7" stroke-linecap="round"/><path d="M23 58L9 72" fill="none" stroke="#d3deef" stroke-width="7" stroke-linecap="round"/><g class="launch-wave-arm"><path d="M64 58L80 44" fill="none" stroke="#d3deef" stroke-width="7" stroke-linecap="round"/><circle cx="81" cy="43" r="6" fill="#e7c56c"/></g><rect x="23" y="48" width="40" height="33" rx="6" fill="#e7e8ea" stroke="#819dbd" stroke-width="2"/><rect x="16" y="13" width="54" height="37" rx="7" fill="#9eb3d1" stroke="#6c87a9" stroke-width="2"/><rect x="21" y="18" width="44" height="26" rx="5" fill="#243956"/><circle cx="33" cy="29" r="4" fill="#8af1e6"/><circle cx="53" cy="29" r="4" fill="#8af1e6"/><path d="M35 37Q43 43 51 37" stroke="#8af1e6" stroke-width="1.8" fill="none"/><path d="M43 13V5" stroke="#d1d9eb" stroke-width="3"/><circle cx="43" cy="5" r="4" fill="#ffe19a"/><text x="43" y="71" font-family="system-ui" font-size="24" font-weight="850" text-anchor="middle" fill="#203d61">Ř</text></svg><div class="score-copy"><b>Řehořek</b><span class="launch-tally">All proofs on board.</span></div></div><div class="launch-controls"><button type="button" class="launch-sound" aria-pressed="false" title="Enable original music, fictional opera and sound effects">🔇 Sound off</button><button type="button" class="launch-voice" aria-pressed="false" disabled>Referee voice</button><button type="button" class="launch-skip">Explore catalogue · Esc</button></div>';
    // A small egg, not a permanent menu covering the performance.
    const egg=document.createElement("button");egg.type="button";egg.className="launch-easter";egg.textContent="🥚";
    egg.title="Easter eggs · choose a scene";egg.setAttribute("aria-label","Easter eggs: choose a scene");egg.setAttribute("aria-expanded","false");egg.setAttribute("aria-controls","eppaLaunchScenes");
    const sceneMenu=document.createElement("section");sceneMenu.id="eppaLaunchScenes";sceneMenu.className="launch-scene-menu";sceneMenu.hidden=true;
    sceneMenu.innerHTML='<label for="eppaSceneSelect"><b>Secret scene director</b></label><select id="eppaSceneSelect"></select><p class="launch-scene-note">Preview a complete scene. The regular show pauses and resumes where you left it.</p><div class="launch-scene-actions"><button type="button" class="launch-scene-play">▶ Play scene</button><button type="button" class="launch-scene-resume" hidden>Return to show</button><button type="button" class="launch-scene-close">Close</button></div>';
    const sceneSelect=sceneMenu.querySelector("select"),resumeButton=sceneMenu.querySelector(".launch-scene-resume");
    for(const group of SCENE_GROUPS){const optgroup=document.createElement("optgroup");optgroup.label=group.label;for(const [key,label] of group.scenes){const option=document.createElement("option");option.value=key;option.textContent=label;optgroup.append(option);}sceneSelect.append(optgroup);}
    dialog.append(egg,sceneMenu);
    document.body.append(dialog);
    const canvas=dialog.querySelector("canvas"),ctx=canvas.getContext("2d"),status=dialog.querySelector(".launch-status"),heading=dialog.querySelector(".launch-hud h2"),kicker=dialog.querySelector(".launch-kicker"),end=dialog.querySelector(".launch-end"),skip=dialog.querySelector(".launch-skip"),tally=dialog.querySelector(".launch-tally"),waveArm=dialog.querySelector(".launch-wave-arm");
    const publicationLink=dialog.querySelector(".launch-publication");
    if(article){
      publicationLink.href=article.url;
      publicationLink.textContent="EPPA III · arXiv:"+article.id;
      publicationLink.setAttribute("aria-label","Read the published EPPA III preprint, arXiv:"+article.id+" (opens in a new tab)");
    }
    if(!ctx||typeof dialog.showModal!=="function"){dialog.remove();return;}
    let christmas=null,christmasPlayed=false,christmasPending=false,lastCrew=[],normalSnow=null,snowWorld=null,snowBegin=null;
    let world=null,normalWorld=null,previewSeed=showSeed,scale=1,offsetX=0,offsetY=0,dpr=1,raf=0,last=0,acc=0,closed=false;
    const voiceButton=dialog.querySelector(".launch-voice"),announcement=dialog.querySelector(".launch-announcement");
    const soundButton=dialog.querySelector(".launch-sound"),sound=createLaunchSound(window.AudioContext||window.webkitAudioContext);
    let soundRequested=false;
    function soundState(){
      soundButton.hidden=!sound.supported;
      soundButton.setAttribute("aria-pressed",String(soundRequested&&sound.enabled));
      soundButton.textContent=soundRequested&&sound.enabled?"🔊 Sound on":"🔇 Sound off";
      voiceState();
    }
    soundButton.addEventListener("click",async()=>{
      soundRequested=!soundRequested;
      if(!soundRequested){sound.disable();stopVoice();said="";soundState();return;}
      if(!await sound.enable())soundRequested=sound.enabled;
      if(closed)return;
      soundState();
      if(soundRequested&&!christmas&&sceneMenu.hidden&&!document.hidden&&world)speakReport();
    });
    function pauseSound(){sound.pause();stopVoice();said="";}
    function visibilityChanged(){if(document.hidden)pauseSound();last=0;acc=0;}
    document.addEventListener("visibilitychange",visibilityChanged);
    const speech=window.speechSynthesis,canSpeak=!!speech&&typeof window.SpeechSynthesisUtterance==="function";
    let voice=false,said="",utterance=null,announced="",publicationAnnounced=false;
    function stopVoice(){if(utterance){speech.cancel();utterance=null;}sound.setDucked(false);}
    function voiceState(){
      voiceButton.hidden=!!christmas||!canSpeak||!sound.supported;
      voiceButton.disabled=!soundRequested||!sound.enabled;
      voiceButton.setAttribute("aria-pressed",String(voice&&soundRequested&&sound.enabled));
      voiceButton.textContent=voice?"Referee voice on":"Referee voice off";
    }
    function speakReport(){
      if(christmas||!soundRequested||!sound.enabled||!voice||document.hidden||!sceneMenu.hidden||world.phase!=="report"){stopVoice();sound.setDucked(false);return;}
      const part=world.age-DELIVERY_END<10?0:1;
      const id=world.volume+":"+world.version+":"+part;
      if(id===said)return;
      said=id;stopVoice();
      utterance=new SpeechSynthesisUtterance(world.report.lines[part]);utterance.lang="en-GB";utterance.rate=1.12;
      const current=utterance;
      current.onend=current.onerror=()=>{if(utterance===current){utterance=null;sound.setDucked(false);}};
      sound.setDucked(true);
      try{speech.speak(current);}catch{utterance=null;sound.setDucked(false);}
    }
    voiceButton.addEventListener("click",()=>{if(!soundRequested||!sound.enabled)return;voice=!voice;said="";voiceState();if(voice&&world)speakReport();else stopVoice();});
    soundState();
    function startChristmas(manual=true,deferred=false){
      if(christmas||closed)return;
      if(!christmasSkyClear(world)){
        if(manual){christmasPending=true;announcement.textContent="Christmas is waiting for the aircraft and fireworks to clear.";}
        return;
      }
      christmasPending=false;christmasPlayed=true;
      draw(); // capture the exact last visible crew positions at the handoff.
      christmas=createChristmas(world.W,world.H,world.ground,showSeed^Date.now(),lastCrew);
      christmas.fireworkCeiling=world.fireworkCeiling;
      // Preserve ringing launch notes for the musical cadence into Christmas.
      resetSceneClock(true);sceneMenu.hidden=true;egg.hidden=true;publicationLink.hidden=true;
      dialog.querySelector(".launch-score").style.display="none";voiceButton.hidden=true;
      heading.textContent="Christmas at the institute";kicker.textContent="A fictional Christmas special";
      status.dataset.countdown="false";status.textContent=christmasStage(0)[1];
      announcement.textContent="Christmas special. Fictional festive wishes, not research announcements.";
      dialog.style.cursor="";dialog.title="";
      // Only an intentional keyboard gesture enables sound if muted;
      // automatic Christmas preserves the current sound preference.
      if(manual&&!deferred&&sound.supported&&!soundRequested){soundRequested=true;sound.enable().then(ok=>{if(closed)return;if(!ok)soundRequested=sound.enabled;soundState();});}
    }
    function finishChristmas(){
      christmas=null;resetSceneClock();egg.hidden=false;
      dialog.querySelector(".launch-score").style.display="";voiceState();
      announcement.textContent="Veselé Vánoce! Back to the rocket launch exactly where it paused.";
    }
    function resetSceneClock(preserveMusic=false){acc=0;last=0;announced="";if(preserveMusic){stopVoice();said="";}else pauseSound();}
    function closeSceneMenu(){sceneMenu.hidden=true;egg.setAttribute("aria-expanded","false");egg.focus({preventScroll:true});}
    function returnToShow(){
      if(!normalWorld)return;
      world=normalWorld;normalWorld=null;resumeButton.hidden=true;egg.title="Easter eggs · choose a scene";resetSceneClock();
    }
    egg.addEventListener("click",()=>{
      if(!sceneMenu.hidden){closeSceneMenu();return;}
      sceneMenu.hidden=false;egg.setAttribute("aria-expanded","true");pauseSound();sceneSelect.focus();
    });
    sceneMenu.querySelector(".launch-scene-close").addEventListener("click",closeSceneMenu);
    sceneMenu.querySelector(".launch-scene-play").addEventListener("click",()=>{
      if(!world)return;
      if(!normalWorld)normalWorld=world;
      previewSeed=(Math.imul(previewSeed,1664525)+1013904223)>>>0;
      world=simulation(normalWorld.W,normalWorld.H,previewSeed,sceneSelect.value);
      resumeButton.hidden=false;egg.title="Easter eggs · replay or return to the show";resetSceneClock();closeSceneMenu();
    });
    resumeButton.addEventListener("click",()=>{returnToShow();closeSceneMenu();});
    function resize(){
      const w=dialog.clientWidth||innerWidth,h=dialog.clientHeight||innerHeight;
      dpr=Math.min(2,devicePixelRatio||1);canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);
      if(!world){const W=Math.max(360,Math.min(1800,700*w/h));world=simulation(W,700,showSeed);}
      scale=Math.min(w/world.W,h/world.H);offsetX=(w-world.W*scale)/2;offsetY=(h-world.H*scale)/2;
    }
    function updateFireworkCeiling(){
      const bottom=dialog.querySelector('.launch-hud').getBoundingClientRect().bottom-dialog.getBoundingClientRect().top;
      world.setFireworkCeiling((bottom-offsetY)/scale+12);
    }
    function line(x1,y1,x2,y2,color,width=1){ctx.strokeStyle=color;ctx.lineWidth=width;ctx.beginPath();ctx.moveTo(x1,y1);ctx.lineTo(x2,y2);ctx.stroke();}
    function poly(points,fill,stroke){ctx.beginPath();ctx.moveTo(...points[0]);for(const p of points.slice(1))ctx.lineTo(...p);ctx.closePath();ctx.fillStyle=fill;ctx.fill();if(stroke){ctx.strokeStyle=stroke;ctx.lineWidth=1;ctx.stroke();}}
    function circle(x,y,r,fill){ctx.fillStyle=fill;ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();}
    function text(s,x,y,size,color,weight=600,align="center"){ctx.font=weight+" "+size+"px system-ui,sans-serif";ctx.textAlign=align;ctx.textBaseline="middle";ctx.fillStyle=color;ctx.fillText(s,x,y);}
    function plane(p,t){
      const d=p.d;
      if(p.state==="flying"){
        const tail=p.x-d*20,far=tail-d*174,top=p.y-10;
        line(tail,p.y,tail-d*17,p.y+2,"#e3eafa",1);
        ctx.save();ctx.translate(Math.min(far,tail-d*17),top);
        ctx.beginPath();ctx.moveTo(0,Math.sin(t*7)*2);ctx.lineTo(157,0);ctx.lineTo(157,23);ctx.lineTo(0,23+Math.sin(t*7)*2);ctx.closePath();
        ctx.fillStyle="#fff5d6";ctx.fill();ctx.strokeStyle=p.color;ctx.lineWidth=2;ctx.stroke();
        text(p.banner,78.5,11.5,Math.min(10.9,Math.max(7,155/(p.banner.length*.58))),"#192c4e",800);ctx.restore();
        text(["DBW Airlines","Reviewer 2","Air Overleaf","Captain c","Lean Airways","Sofia Air","Peter Express","Proof Express","arXiv Air"][p.id%9],p.x,p.y+21,9.5,"#dcecff",700);
      }
      if(p.state==="landed"){
        ctx.save();ctx.translate(p.x,p.y);ctx.rotate(p.angle*.25);
        poly([[-18,5],[-8,-8],[15,-4],[24,5]],"#627185","#23354a");
        line(-10,-8,11,7,"#ffb55d",2);
        ctx.restore();return;
      }
      ctx.save();ctx.translate(p.x,p.y);ctx.rotate(p.angle);ctx.scale(d,1);
      poly([[-15,1],[-25,-13],[-18,-13],[-6,-2]],p.color,"#1b2547");
      poly([[-9,0],[-1,17],[8,16],[6,1]],p.color,"#1b2547");
      poly([[-8,-1],[-3,-15],[6,-15],[4,0]],p.color,"#1b2547");
      ctx.fillStyle="#f6f4e6";ctx.beginPath();ctx.ellipse(0,0,20,7,0,0,Math.PI*2);ctx.fill();ctx.strokeStyle=p.color;ctx.lineWidth=2;ctx.stroke();
      ctx.fillStyle="#7cd5e8";ctx.beginPath();ctx.ellipse(5,-5,8,5,0,Math.PI,Math.PI*2);ctx.fill();
      ctx.fillStyle=p.color;ctx.fillRect(15,-4,6,8);
      line(23,-12*Math.abs(Math.cos(t*27)),23,12*Math.abs(Math.cos(t*27)),"#e9effb",2);
      ctx.restore();
    }
    // Four little co-author characters and honorary co-author Řehoř. Their feet,
    // arms and the trolley move with the same rollout clock as the rocket.
    function drawRocket(x,y,label,progress=1,flame=false){
      const f=Math.max(0,Math.min(1,progress));
      if(f<=0)return;
      const ease=x=>{x=Math.max(0,Math.min(1,x));return x*x*(3-2*x);};
      const body=ease(f/.34),nose=ease((f-.25)/.28),fins=ease((f-.48)/.26),finish=ease((f-.73)/.27);
      ctx.save();ctx.translate(x,y);
      if(flame){const l=20+Math.sin(world.t*36)*7;poly([[-9,32],[0,32+l+14],[9,32]],"#faaa4d");poly([[-4,32],[0,32+l],[4,32]],"#fff0aa");}
      if(fins>0){
        for(const d of [-1,1]){
          ctx.save();ctx.translate(d*25*(1-fins),0);ctx.globalAlpha=fins;
          poly([[d*10,16],[d*24,37],[d*10,32]],"#e75e5e","#79394a");ctx.restore();
        }
      }
      ctx.save();ctx.translate(0,27*(1-body));ctx.globalAlpha=body;
      const grad=ctx.createLinearGradient(-13,0,13,0);grad.addColorStop(0,"#9ab4d1");grad.addColorStop(.42,"#f8f5ed");grad.addColorStop(1,"#c6d9e9");
      ctx.beginPath();ctx.moveTo(-11,-31);ctx.lineTo(-13,-13);ctx.lineTo(-13,29);ctx.lineTo(13,29);ctx.lineTo(13,-13);ctx.lineTo(11,-31);ctx.closePath();
      ctx.fillStyle=grad;ctx.fill();ctx.strokeStyle="#526483";ctx.lineWidth=1;ctx.stroke();
      ctx.restore();
      if(nose>0){ctx.save();ctx.translate(0,-38*(1-nose));ctx.globalAlpha=nose;
        ctx.beginPath();ctx.moveTo(0,-51);ctx.quadraticCurveTo(-8,-43,-11,-31);ctx.lineTo(11,-31);ctx.quadraticCurveTo(8,-43,0,-51);ctx.closePath();ctx.fillStyle="#e75e5e";ctx.fill();ctx.strokeStyle="#9d4656";ctx.stroke();ctx.restore();}
      if(finish>0){ctx.save();ctx.globalAlpha=finish;
        circle(0,-19,6,"#25486b");circle(-1,-20,3,"#9ce9ef");
        ctx.translate(0,7);ctx.rotate(-Math.PI/2);text(label,0,0,Math.min(10,44/(label.length*.58)),"#263c59",850);ctx.restore();}
      ctx.restore();
    }
    function draw(){
      const {W,H,ground,rocket,planes,shells,sparks,smoke,rings,stars,graphs,parachutes,captions,t}=world;
      ctx.setTransform(dpr,0,0,dpr,0,0);const w=canvas.width/dpr,h=canvas.height/dpr;
      const smooth=v=>{v=Math.max(0,Math.min(1,v));return v*v*(3-2*v);};
      const glow=smooth((world.age-world.rolloutStart)/6)*(1-smooth((world.age-world.researchStart+9)/9));
      const mix=(a,b)=>"rgb("+a.map((v,i)=>Math.round(v+(b[i]-v)*glow)).join(",")+")";
      let sky=ctx.createLinearGradient(0,0,0,h);sky.addColorStop(0,"#08132e");
      sky.addColorStop(.55,mix([21,39,71],[35,49,94]));sky.addColorStop(1,mix([59,73,100],[135,87,117]));ctx.fillStyle=sky;ctx.fillRect(0,0,w,h);
      ctx.translate(offsetX,offsetY);ctx.scale(scale,scale);
      for(const s of stars){ctx.globalAlpha=.45+.35*Math.sin(s.phase+t*.8);circle(s.x,s.y,s.r,"#e6eeff");}ctx.globalAlpha=1;
      // Distant moon and silhouetted launch-site hills.
      circle(W*.84,H*.19,26,"#f7e7b1");circle(W*.84+10,H*.19-9,25,"#142448");
      for(let j=0;j<3;j++){
        ctx.beginPath();ctx.moveTo(0,ground+15);
        for(let i=0;i<=24;i++){let x=W*i/24,y=ground-24-j*10-Math.sin(i*.85+j*2)*17-Math.cos(i*.43+j)*11;ctx.lineTo(x,y);}
        ctx.lineTo(W,H);ctx.lineTo(0,H);ctx.closePath();ctx.fillStyle=["#343557","#252f4a","#1b293f"][j];ctx.fill();
      }
      if(!christmas)drawPirateBackground(ctx,world,{line,poly,circle,text});
      ctx.fillStyle="#111e31";ctx.fillRect(0,ground,W,H-ground);
      line(0,ground,W,ground,"#7b86a3",1);
      const px=W*.5;
      ctx.fillStyle="#45516b";ctx.fillRect(px-47,ground-9,94,9);ctx.fillRect(px-27,ground-14,54,5);
      for(let i=0;i<5;i++){line(px-46+i*18,ground-8,px-40+i*18,ground-1,"#e8bf73",3);}
      if(christmas){
        christmas.snow.drawGround(ctx,Math.min(1,Math.max(0,(CHRISTMAS_END-christmas.t)/3)));
        drawResearchCampus(ctx,world,{line,poly,circle,text,roman,graphTemplate,drawRocket,sceneryOnly:true});
        drawChristmas(ctx,christmas);
        return;
      }
      const snow=world.snow;
      if(snow){
        if(!normalSnow||snowWorld!==world||snowBegin!==snow.begin||normalSnow.t>snow.s+1e-6){
          normalSnow=createSnowfall(W,ground);snowWorld=world;snowBegin=snow.begin;
        }
        normalSnow.advanceTo(snow.s);normalSnow.drawGround(ctx,snow.blend);
      }else normalSnow=null;
      for(const s of smoke){ctx.globalAlpha=.42*(1-s.age/s.life);circle(s.x,s.y,s.r,s.color);}ctx.globalAlpha=1;
      // Clip only celebratory effects, not the rocket, people or background.
      ctx.save();ctx.beginPath();ctx.rect(0,world.fireworkCeiling,W,H-world.fireworkCeiling);ctx.clip();
      for(const r of rings){ctx.globalAlpha=.13*(1-r.age/1.05);ctx.strokeStyle=r.color;ctx.lineWidth=.8;ctx.beginPath();ctx.arc(r.x,r.y,r.r,0,Math.PI*2);ctx.stroke();}ctx.globalAlpha=1;
      for(const s of shells){
        for(let j=1;j<s.trail.length;j++){ctx.globalAlpha=.70*j/s.trail.length;line(s.trail[j-1].x,s.trail[j-1].y,s.trail[j].x,s.trail[j].y,s.color,.9+1.5*j/s.trail.length);}
        ctx.globalAlpha=.85;line(s.ox,s.oy,s.x,s.y,"#ffefbe",1.7);
        ctx.globalAlpha=.16;circle(s.x,s.y,7,s.color);
        ctx.globalAlpha=1;circle(s.x,s.y,2,"#fff1d5");
      }
      for(const s of sparks){
        const f=Math.max(0,Math.min(1,s.life/s.max)),twinkle=.8+.2*Math.sin(t*8+s.size*5);
        ctx.globalAlpha=.19*f;line(s.x-s.vx*.21,s.y-s.vy*.21,s.x-s.vx*.08,s.y-s.vy*.08,s.color,.8);
        ctx.globalAlpha=.57*Math.sqrt(f);line(s.x-s.vx*.08,s.y-s.vy*.08,s.x,s.y,s.color,Math.max(.8,s.size*.48));
        ctx.globalAlpha=.12*f;circle(s.x,s.y,s.size*1.8,s.color);
        ctx.globalAlpha=Math.sqrt(f)*twinkle;circle(s.x,s.y,Math.max(.65,s.size*.62),s.color);
      }ctx.globalAlpha=1;
      for(const g of graphs){
        const live=g.points.filter(p=>p.life>0);
        if(live.length){
          ctx.globalAlpha=Math.min(1,g.age/.45)*Math.max(0,Math.min(1,(3.4-g.age)/1.3))*.86;
          for(const [a,b] of g.edges){const p=g.points[a],q=g.points[b];if(p.life>0&&q.life>0)line(p.x,p.y,q.x,q.y,g.color,1.5);}
          const x=live.reduce((a,p)=>a+p.x,0)/live.length,y=live.reduce((a,p)=>a+p.y,0)/live.length;
          text(g.type,x,y,16,"#fff4d0",800);ctx.globalAlpha=1;
        }
      }
      ctx.restore();
      for(const p of planes)plane(p,t);
      for(const p of parachutes){
        if(!p.landed){
          ctx.beginPath();ctx.arc(p.x,p.y-22,13,Math.PI,2*Math.PI);ctx.lineTo(p.x+13,p.y-22);ctx.lineTo(p.x-13,p.y-22);ctx.fillStyle="#ffd281";ctx.fill();
          line(p.x-13,p.y-22,p.x,p.y-4,"#f6e6bc");line(p.x+13,p.y-22,p.x,p.y-4,"#f6e6bc");line(p.x,p.y-35,p.x,p.y-22,"#ee7759",2);
        }
        ctx.fillStyle="#fff5db";ctx.fillRect(p.x-8,p.y-8,16,13);text(p.label,p.x,p.y-1.5,6.8,"#294568",800);
      }
      for(const c of captions){
        ctx.globalAlpha=Math.min(1,(c.life-c.age)*2);
        const size=11;ctx.font="750 "+size+"px system-ui";const cw=Math.min(W-12,ctx.measureText(c.text).width+18),cx=Math.max(cw/2+5,Math.min(W-cw/2-5,c.x)),cy=Math.max(115,Math.min(ground-48,c.y));
        ctx.fillStyle="#142b4bea";ctx.fillRect(cx-cw/2,cy-10,cw,20);
        text(c.text,cx,cy,size,"#ffe8ad",750);ctx.globalAlpha=1;
      }
      // Draw the workshop and the researchers as a persistent ground scene.
      lastCrew=[];drawResearchCampus(ctx,world,{line,poly,circle,text,roman,graphTemplate,drawRocket,captureCrew:lastCrew});
      if(!["night","revision","ready","assembly"].includes(world.phase)&&rocket.y>-75){
        const ret=world.returning;
        drawRocket(rocket.x,rocket.y,world.label,1,ret?ret.flame:world.age>world.ignition-.5);
        if(ret&&ret.landingLegs>0){
          const z=ret.landingLegs;
          for(const d of [-1,1]){line(rocket.x+d*10,rocket.y+17,rocket.x+d*(12+18*z),rocket.y+41,"#a7bbce",3);line(rocket.x+d*(7+18*z),rocket.y+41,rocket.x+d*(17+18*z),rocket.y+41,"#e6dfcf",3);}
        }
      }
      drawRocketGuest(ctx,world,{line,circle,text});
      if(world.phase==="gather")text("ASSEMBLE THE PUSH CREW",px,ground+25,12,"#ffe09b",800);
      else if(world.phase==="rollout")text("ROLLING OUT "+world.label,px,ground+25,14,"#ffe09b",800);
      else if(world.phase==="countdown")text("T − "+Math.max(1,Math.ceil(world.ignition-world.age)),px,ground+25,20,"#ffe09b",800);
      else if(world.phase==="celebration"&&world.age<world.ignition+5)text("LIFTOFF!",px,ground+25,16,"#ffe09b",750);
      else if(world.phase==="research"&&!penguinSceneAt(world.research,world.age))text("RESEARCH "+Math.floor(world.research.points)+" · COLLAB +"+world.research.bonusRate.toFixed(1)+"/s",px,ground+25,Math.min(12,W*.029),"#b9cde7",700);
      else if(["assembly","ready","revision"].includes(world.phase))text("WORKSHOP · "+world.nextLabel,px,ground+25,12,"#ffe09b",700);
      // A separate SVG beside the score keeps the mascot visible on all screens.
      waveArm.setAttribute("transform","rotate("+ (18*Math.sin(t*5)) +" 64 58)");
      drawCabaret(ctx,world,{line,poly,circle,text,roman,graphTemplate});
      drawPirateDialogue(ctx,world,{line,poly,circle,text});
      drawEditorialScene(ctx,world,{line,poly,circle,text,roman});
      if(snow&&normalSnow)normalSnow.drawAir(ctx,snow.blend);
    }
    const previous=document.activeElement;
    function stop(){
      if(closed)return;closed=true;stopVoice();sound.close();document.removeEventListener("visibilitychange",visibilityChanged);cancelAnimationFrame(raf);window.removeEventListener("resize",resize);
      if(dialog.open)dialog.close();dialog.remove();active=null;catalogueActivity.resume();
      if(previous&&previous.isConnected&&typeof previous.focus==="function")previous.focus({preventScroll:true});
    }
    function frame(now){
      if(closed)return;
      if(!last)last=now;acc+=Math.min(.15,(now-last)/1000);last=now;
      if(!sceneMenu.hidden||document.hidden)acc=0;
      if(christmas){
        if(acc>0){christmas.step(acc);acc=0;}
        if(christmas.t>=CHRISTMAS_END){finishChristmas();raf=requestAnimationFrame(frame);return;}
        draw();
        const [stage,message]=christmasStage(christmas.t,christmas.penguinCast);
        if(status.textContent!==message){status.textContent=message;announcement.textContent=message;}
        if(!document.hidden)sound.updateChristmas(christmas.t);
        raf=requestAnimationFrame(frame);return;
      }
      while(acc>=1/120){world.step(1/120);acc-=1/120;if(world.previewUntil!==null&&world.age>=world.previewUntil){returnToShow();break;}}
      if(sceneMenu.hidden&&!document.hidden&&(christmasPending&&christmasSkyClear(world)||shouldStartChristmas(world,christmasPlayed))){
        startChristmas(christmasPending,true);draw();raf=requestAnimationFrame(frame);return;
      }
      draw();if(sceneMenu.hidden&&!document.hidden){sound.update(world);speakReport();}
      const t=world.t,age=world.age,ignition=world.ignition,phase=world.phase;
      const next=world.nextLabel;
      const party=["LIFTOFF!","All partial automorphisms cleared for takeoff.","Lean verified the proofs, not the flight plan.","The catalogue survived. Priorities!","The next paper awaits."];
      let message="",headline=world.label+" launch to arXiv";
      if(phase==="night"){message="A quiet night at the institute. Even the stars are doing mathematics.";headline="The night before the EPPA III launch";}
      else if(phase==="gather"){message="Wait for the whole team. Doors open, hands on the trolley…";}
      else if(phase==="rollout"){message="Sofia, Honza, DBW, Peter and honorary co-author Řehoř: push!";}
      else if(phase==="countdown"){message="Countdown: "+Math.max(1,Math.ceil(ignition-age));}
      else if(phase==="celebration"){message=party[Math.min(party.length-1,Math.floor((age-ignition)/4))];}
      else if(phase==="research"){
        const p=world.research,d=p.deliveryAt(age),names=["Sofia","Honza","DBW","Peter","Řehoř"];
        headline=world.label+" · awaiting peer review";
        const reaction=d&&age>=d.arrival?d.reaction:null;
        const gag=p.anticAt(age),visitor=p.visitorAt(age);
        const adam=adamSceneAt(p,age,world.W);
        const pirates=pirateSceneAt(p,age,world.W),banana=bananaSceneAt(p,age),eva=evaSceneAt(p,age,world.W),opera=pinskerOperaAt(p,age),penguins=penguinSceneAt(p,age),balko=balkoSceneAt(p,age);
         if(world.snow){headline="A snowy day at the institute";message=world.snow.message;}
         else if(penguins){headline="Jakub and the seven mathematical penguins";message=penguins.message;}
         else if(balko){headline=BALKO_TITLE;message=balko.heading+" · "+balko.lines.join(" ");}
         else if(opera){headline=OPERA_TITLE;message=opera.heading+" · "+opera.lines.join(" ");}
         else if(eva){headline=eva.kind==="slide"?"Eva’s mathematical toboggan":eva.style==="modern"?"Eva’s modern mathematical rocket institute":"Eva’s mathematical rocket palace";message=eva.message;}
         else if(pirates)message=pirates.ask?"Two pirate captains: Honza and Sofia, are the Steiner systems solved yet?":pirates.refuse?"Honza and Sofia shake their heads. Not yet!":pirates.wait?"Wait a moment…":pirates.proof?"The closure of a pair is encoded by a union of sets.":pirates.cheer?"Joint Steiner EPPA discovery!":pirates.sink>0?"Both ships sink. The proof survives!":pirates.battle?"An epic cannon salute for coherent EPPA!":pirates.solve?"Two mathematical pirate ships approach.":"The pirate ships sail away. Back to mathematics.";
         else if(adam?.kind==="party")message=adam.dance?"Adam + Max: the pushout commutes, the feet don't!":adam.fireworks?"Pushout fireworks authorised!":"A banana has met a category theorist.";
         else if(adam?.kind==="sport")message=adam.running?"Adam and Sofia's mathematical marathon · lap "+adam.lap+"/"+adam.laps:adam.finishing?"Finish-line celebration! A finite number of laps, infinite enthusiasm.":adam.joining?"Adam arrives in a tracksuit. Sofia is delighted to join him.":adam.f<.28?"Sofia and Adam: ready, set, prove!":"Back to mathematics after a cheerful run!";
         else if(adam?.excel)message=adam.rejoice?"Honza and Sofia: EXCEL-LENT! Joint spreadsheet breakthrough.":"Adam presents his magnificent Excel sheet.";
         else if(adam)message="A mysterious banana-suited mathematician has arrived.";
         else if(banana)message=banana.kind==="butterflies"?"Manuel releases relational banana butterflies.":banana.s<14?"Colin serves bananas to the mathematicians.":banana.s<18.3?"A slippery lemma!":banana.s<25.5?"An unexpected theorem falls into place.":"The proof survives the impact!";
         else if(visitor?.speak)message=visitor.name+': "'+visitor.remark+'"';
        else if(gag?.kind==="proofreading")message=gag.chase?"Sofia: "+gag.task:"The manuscript has been proofread!";
        else if(gag?.kind==="counterexample")message=gag.tame>.85?"The counterexample has been tamed. New lemma!":"Řehoř has brought a new counterexample!";
        else if(reaction==="sofiaCoffee")message="Sofia + cappuccino = accelerated mathematics!";
        else if(reaction==="refuse")message="Sofia declines the beer. Cappuccino, please!";
        else if(reaction==="honzaMath")message="Plzeň delivered. Honza starts another proof.";
        else if(reaction==="lecture")message="Únětice delivered. Honza is now lecturing on the Únětice culture.";
        else if(reaction==="happy")message=names[d.person]+" appreciates the refreshments!";
        else if(d&&d.drink==="cappuccino")message="Štěpán is bringing a cappuccino to "+names[d.person]+".";
        else if(age-p.lastBreakthrough<4)message=p.lastJoint?"Joint breakthrough! A theorem is more than the sum of its authors.":"A new idea! Firework authorised.";
        else if(p.activePairs.length)message="Collaborative mathematics · "+p.activePairs.length+" conversations · "+Math.floor(p.points)+" research points";
        else message="Reading, thinking, and looking for the next conversation · "+Math.floor(p.points)+" research points";
      }else if(phase==="delivery"){headline=world.label+" · official correspondence";message="Special delivery from the fictional editorial office.";}
      else if(phase==="report"){headline=world.label+" · referee report";message=["Sofia","Honza","DBW","Peter"][world.report.reader]+" reads the report aloud.";}
      else if(phase==="party"){headline=world.label+" · accepted!";message="Beer, cappuccinos, and a standing ovation from the solar system.";}
      else if(phase==="landing"){headline=world.label+" · revision requested";message="Return to launch site. Retroburn and landing legs deployed!";}
      else if(phase==="recovery"){headline=world.label+" · safely recovered";message="Tow the rocket back to the workshop.";}
      else if(phase==="revision"){headline=next+" · revisions in progress";message="Replace the faulty lemma, rewrite the proof, improve the rocket.";}
      else if(phase==="assembly"){headline=next+" · under construction";message="A new paper is taking shape. Assemble the lemmas!";}
      else{headline=next+" · ready for rollout";message="Proof checked. Bibliography checked. All five pushers accounted for.";}
      const publication=publicationPhase(world.volume,world.version,age,ignition);
      if(article){
        const hidden=publication==="pending";
        if(publicationLink.hidden!==hidden)publicationLink.hidden=hidden;
        if(publicationLink.dataset.publication!==publication)publicationLink.dataset.publication=publication;
        if(publication==="announced"&&!world.preview){
          headline="EPPA III is on arXiv!";
          message=age<ignition+8?"Official message from mission control: arXiv ID received!":"Everyone wants to engrave "+article.id+" on the rocket.";
        }
        if(!world.preview&&!hidden&&!publicationAnnounced){
          publicationAnnounced=true;
          announcement.textContent="The real EPPA III article, Graphs with small EPPA witnesses, is published on arXiv:"+article.id+". A link to the preprint is now available.";
        }
      }
      const realLaunch=world.volume===3&&world.version===1&&(phase==="night"||phase==="gather"||phase==="rollout"||phase==="countdown"||phase==="celebration");
      const subtitle=world.preview?"Easter egg preview · "+SCENE_LABELS.get(world.preview):realLaunch?"The EPPA III mission · real launch":world.volume===3?"Fictional peer review · the real preprint is unchanged":"Imaginary EPPA sequels · the celebration continues";
      if(heading.textContent!==headline)heading.textContent=headline;
      if(kicker.textContent!==subtitle)kicker.textContent=subtitle;
      const s=world.stats;
      const report="Launch "+s.launches+" · Accepted "+s.accepted+" · Returns "+s.returns+" · Graphs "+s.graphs+" · QED "+s.rescued;
      if(tally.textContent!==report)tally.textContent=report;
      if(status.textContent!==message)status.textContent=message;
      const operaAnnouncement=pinskerOperaAt(world.research,age);
      if(operaAnnouncement){
        const id="opera:"+world.volume+":"+world.version+":"+operaAnnouncement.part;
        if(announced!==id){announced=id;announcement.textContent=operaAnnouncement.heading+". "+operaAnnouncement.lines.join(" ");}
      }
      if(phase==="report"){
        const part=age-DELIVERY_END<10?0:1,id=world.volume+":"+world.version+":"+part;
        if(announced!==id){announced=id;announcement.textContent="Fictional referee report for "+world.label+". "+world.report.lines[part];}
      }
      const count=phase==="countdown";
      if(status.dataset.countdown!==String(count))status.dataset.countdown=String(count);
      updateFireworkCeiling();
      raf=requestAnimationFrame(frame);
    }
    dialog.addEventListener("cancel",e=>{e.preventDefault();if(!sceneMenu.hidden)closeSceneMenu();else if(normalWorld&&!christmas)returnToShow();else stop();});
    dialog.addEventListener("close",stop);
    skip.addEventListener("click",stop);dialog.querySelector(".launch-enter").addEventListener("click",stop);
    let lastClick=-Infinity,hoverAction=null;
    const actionTitles={fireworks:"Click for graph fireworks",moon:"Click the moon for a fireworks salute",ride:"Click for another ride · Shift-click to reset campus",reset:"Click to knock down palace and toboggan; Eva will return",board:"Click to change the chalkboard graph",applause:"Click to applaud"};
    function coords(e){const r=dialog.getBoundingClientRect();return [(e.clientX-r.left-offsetX)/scale,(e.clientY-r.top-offsetY)/scale];}
    function hover(e){
      const action=!christmas&&e.target===dialog&&sceneMenu.hidden&&world?world.actionAt(...coords(e),e.shiftKey):null;
      if(action!==hoverAction){hoverAction=action;dialog.style.cursor=action?"pointer":"";dialog.title=actionTitles[action]??"";}
    }
    dialog.addEventListener("pointermove",hover);
    dialog.addEventListener("pointerleave",()=>{hoverAction=null;dialog.style.cursor="";dialog.title="";});
    dialog.addEventListener("click",e=>{
      if(christmas||e.target!==dialog||!sceneMenu.hidden||!world||world.t-lastClick<.15)return;
      if(world.interact(...coords(e),e.shiftKey))lastClick=world.t;
    });
    try{dialog.showModal();}catch{dialog.remove();return;}
    catalogueActivity.pause();
    active={stop,startChristmas};
    try{sessionStorage.setItem(key,"1");}catch{}
    try{skip.focus();resize();if(christmasMode===true){draw();startChristmas();}updateFireworkCeiling();window.addEventListener("resize",resize);raf=requestAnimationFrame(frame);}catch(e){stop();console.error("Launch animation could not start",e);}
  }
  replay.addEventListener("click",()=>launch());
  const christmasKeys=christmasKeyMatcher();
  document.addEventListener("keydown",event=>{
    if(event.repeat||event.ctrlKey||event.metaKey||event.altKey||event.isComposing)return;
    const target=event.target;
    if(target?.closest?.("input,textarea,select,[contenteditable]:not([contenteditable='false'])"))return;
    if(christmasKeys(event.key,performance.now())){if(active)active.startChristmas();else launch(true);}
  });
  let seen=false;
  try{seen=sessionStorage.getItem(key)==="1";}catch{}
  const reduced=window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  if(!seen&&!reduced&&!location.search&&!location.hash)launch();
})(simulation);



