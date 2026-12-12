// Seeded, frame-independent choreography for the fictional EPPA research campus.
// Random choices are made once per paper, not while drawing a frame.
const clamp=x=>Math.max(0,Math.min(1,x));
const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
const NAMES=["Sofia","Honza","DBW","Peter","Řehoř"];
export const DRINK_LABELS={cappuccino:"Cappuccino",plzen:"Plzeň",unetice:"Únětice"};
export function drinkReaction(person,drink){
 if(person===0)return drink==="cappuccino"?"sofiaCoffee":"refuse";
 if(person===1)return drink==="plzen"?"honzaMath":drink==="unetice"?"lecture":"happy";
 return "happy";
}
function rngOf(seed){
 let a=seed>>>0;
 return ()=>{a=(a+0x6D2B79F5)>>>0;let t=Math.imul(a^(a>>>15),1|a);t^=t+Math.imul(t^(t>>>7),61|t);return ((t^(t>>>14))>>>0)/4294967296;};
}
export function createResearchDirector(seed,W,counts){
 const rng=rngOf((seed^0xA88F53C9)>>>0);
 const range=(a,b)=>a+(b-a)*rng();
 const pick=a=>a[Math.floor(rng()*a.length)];
 function shuffle(a){
   a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(rng()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;
 }
 const decks={math:[],joke:[]};
 const last={math:-1,joke:-1};
 function take(k){
   if(!decks[k].length){
     decks[k]=shuffle(Array.from({length:counts[k]},(_,i)=>i));
     if(decks[k].length>1&&decks[k][0]===last[k])[decks[k][0],decks[k][1]]=[decks[k][1],decks[k][0]];
   }
   const i=decks[k].shift();last[k]=i;return {kind:k,index:i};
 }
 const bound=x=>Math.max(18,Math.min(W-20,x));
 const size=Math.max(.73,Math.min(1.03,W/600));
 const offsets=[-49,-26,29,53,77].map(x=>x*size);
 const stations=[.16,.32,.45,.60,.78,.86];
 let previousOrder=null;
 function next(start,end,workshopX,volume){
   const duration=end-start;
   const order=shuffle([take("math"),take("math"),take("joke"),take("joke"),take("joke")]);
   if(previousOrder&&order[0].kind===previousOrder[4].kind&&order[0].index===previousOrder[4].index)[order[0],order[1]]=[order[1],order[0]];
   previousOrder=order;
   const safe=shuffle([.16,.30,.42,.63,.86]);
   const routes=safe.map(x=>[{q:0,x:x*W}]);
   const windows=[[.10,.25],[.36,.51],[.62,.78]];
   const meetings=[];
   let lastPair="";
   for(let k=0;k<windows.length;k++){
     const [arrive,leave]=windows[k];
     let group=shuffle([0,1,2,3]);
     const n=k===2&&rng()<.48?4:rng()<.55?3:2;
     group=group.slice(0,n);
     if(group.slice().sort().join()===lastPair)group=shuffle([0,1,2,3]).slice(0,n);
     lastPair=group.slice().sort().join();
     if(rng()<.45)group.push(4);
     const center=pick([.23,.40,.55,.67])*W;
     const spacing=Math.min(34,W*.070);
     const groupOrder=shuffle(group);
     const otherStations=shuffle(stations);
     for(let i=0;i<5;i++){
       const pos=groupOrder.indexOf(i);
       const x=pos>=0?bound(center+(pos-(group.length-1)/2)*spacing):bound(otherStations[i]*W+range(-.025,.025)*W);
       routes[i].push({q:arrive,x},{q:leave,x});
     }
     meetings.push({group,center,arrive,leave,topic:pick(["partial map","Taylor double","subconstituents","rank 3","a better bound","a tiny counterexample"])});
   }
   for(let i=0;i<5;i++)routes[i].push({q:1,x:bound(workshopX+offsets[i])});
   // Five spaced deliveries. Sofia sees a cappuccino and a rejected beer;
   // the rest vary from one launch to the next. A rotating choice ensures
   // both of Honza's beer reactions actually occur over repeated papers.
   const beer=()=>pick(["plzen","unetice"]);
   const honzaBeer=((volume+Math.floor(seed%2))%2)?"plzen":"unetice";
   const requests=shuffle([
     {person:0,drink:"cappuccino"},{person:0,drink:beer()},
     {person:1,drink:honzaBeer},{person:2,drink:pick(["cappuccino","plzen","unetice"])},
     {person:3,drink:pick(["cappuccino","plzen","unetice"])}
   ]);
   const deliveries=requests.map((r,i)=>{
     const begin=start+2+i*(duration-9)/5+range(0,.65);
     return {...r,begin,arrival:begin+2.4,end:Math.min(end,begin+6.5),
       mode:r.drink==="cappuccino"?"stepan":pick(["parachute","graph-cart","toy-train","spring"]),
       side:rng()<.5?-1:1,reaction:drinkReaction(r.person,r.drink),served:false};
   });
   // Seed once per paper: two little campus sketches, with a quiet gap
   // for the visiting mathematician. These do not change the proof corpus.
   const antics=shuffle(["proofreading","counterexample"]).map((kind,k)=>{
     const begin=start+duration*(k===0?range(.10,.14):range(.64,.68));
     return {kind,begin,end:begin+Math.min(9,duration*.17),
       direction:rng()<.5?-1:1,graph:pick(["C₅","Petersen","Cube","K₃,₃","Wagner"]),
       task:pick(["More theorems!","Proofread every lemma!","Check those citations!"])};
   });
   const visitBegin=Math.max(volume===3?61:0,start+duration*range(.38,.41));
   const visitor={begin:visitBegin,end:visitBegin+Math.min(9,duration*.19),side:rng()<.5?-1:1};
   const plan={guestSeed:Math.imul((seed^0x71F3A205)>>>0,16777619)+Math.imul(volume,2654435761)>>>0,volume,start,end,duration,safe,routes,meetings,deliveries,order,antics,visitor,points:0,bonusRate:0,activePairs:[],
     activeGroups:[],lastTick:start,nextThreshold:20,lastBreakthrough:-Infinity,lastJoint:false,discoveries:[],
     effects:[],lastMeetingKey:"",meetingCount:0,drinks:0,refused:0,collabSeconds:0};
   plan.anticAt=age=>{
     const e=antics.find(e=>age>=e.begin&&age<e.end);
     if(!e)return null;
     const f=clamp((age-e.begin)/(e.end-e.begin));
     return {...e,f,blend:smooth(f/.16)*smooth((1-f)/.16),
       chase:e.kind==="proofreading"&&f<.72,
       tame:e.kind==="counterexample"?smooth((f-.50)/.27):0};
   };
   plan.visitorAt=age=>{
     if(age<visitor.begin||age>=visitor.end)return null;
     const f=clamp((age-visitor.begin)/(visitor.end-visitor.begin));
     const edge=visitor.side<0?-32:W+32;
     const stop=visitor.side<0?Math.min(85,W*.19):W-Math.min(85,W*.19);
     const arrival=smooth(f/.29),departure=smooth((f-.70)/.30);
     return {x:edge+(stop-edge)*arrival*(1-departure),
       facing:f<.70?-visitor.side:visitor.side,walking:f<.29||f>.70,
       speak:f>=.49&&f<.70,stare:f>=.29&&f<.49};
   };
   plan.deliveryAt=age=>deliveries.find(e=>age>=e.begin&&age<=e.end)||null;
   plan.reactionAt=(i,age)=>deliveries.find(e=>e.person===i&&age>=e.arrival&&age<Math.min(end,e.arrival+(e.reaction==="refuse"?3.6:e.reaction==="lecture"?7:8)))||null;
   plan.position=(i,age)=>{
     const q=clamp((age-start)/duration),nodes=routes[i];
     let j=0;while(j<nodes.length-2&&q>nodes[j+1].q)j++;
     const a=nodes[j],b=nodes[j+1],u=clamp((q-a.q)/(b.q-a.q));
     const v=smooth(u),moving=Math.abs(a.x-b.x)>1&&u>.02&&u<.98;
     let x=a.x+(b.x-a.x)*v;
     const effect=plan.reactionAt(i,age);
     // Refusing a mug is a visible recoil, not a consumption event.
     if(effect?.reaction==="refuse"){
       const f=clamp((age-effect.arrival)/3.6);
       x-=effect.side*Math.sin(Math.PI*f)*Math.min(23,W*.055);
     }
     const gag=plan.anticAt(age);
     if(gag){
       const {f,blend,direction}=gag;
       let target,face=direction;
       const gap=Math.min(40,W*.084);
       if(gag.kind==="proofreading"){
         // Sofia follows the other four, with a clear gap and no contact.
         const travel=smooth((f-.08)/.58),span=Math.min(W*.32,150);
         const center=W*.5+direction*(travel-.5)*span;
         target=center+direction*(i-2)*gap;
       }else{
         const center=W*.5,spread=gap*(1+.35*(1-gag.tame));
         if(i===4)target=center-direction*spread*(2.55-1.35*smooth(f/.30));
         else target=center+(i<2?-1:1)*spread*(1.1+(i%2)*.78);
         face=target<center?1:-1;
       }
       x=x+(bound(target)-x)*blend;
       return {x:bound(x),walking:blend>.1&&(gag.chase||gag.kind==="counterexample"&&f<.72),facing:face};
     }
     return {x:bound(x),walking:moving,facing:b.x<a.x?-1:1};
   };
   return plan;
 }
 function advance(plan,age){
   const out={points:0,collabSeconds:0,meetings:0,drinks:0,refused:0,breakthrough:false,joint:false};
   if(age<plan.start||age>=plan.end||age-plan.lastTick<.12)return out;
   const dt=Math.min(.35,age-plan.lastTick);plan.lastTick=age;
   const positions=NAMES.map((_,i)=>plan.position(i,age).x);
   const pairs=[];
   for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
     // Conversation distance is in the same coordinates used for drawing.
     if(Math.abs(positions[i]-positions[j])<Math.min(49,W*.13))pairs.push([i,j]);
   }
   plan.activePairs=pairs;
   const groups=[];
   for(let i=0;i<5;i++){
     const hit=groups.filter(g=>g.some(j=>pairs.some(([a,b])=>(a===i&&b===j)||(b===i&&a===j))));
     if(hit.length){const g=[i,...hit.flat()];for(const old of hit)groups.splice(groups.indexOf(old),1);groups.push(g);}
     else groups.push([i]);
   }
   plan.activeGroups=groups.filter(g=>g.length>1);
   const humanPairs=pairs.filter(([a,b])=>a<4&&b<4).length;
   const robotPairs=pairs.length-humanPairs;
   plan.bonusRate=Math.min(1.65,.34*humanPairs+.17*robotPairs);
   const key=pairs.map(p=>p.join("-")).join(",");
   if(key&&key!==plan.lastMeetingKey&&age-(plan.lastMeetingAt??-Infinity)>2){
     plan.meetingCount++;out.meetings=1;plan.lastMeetingAt=age;
   }
   plan.lastMeetingKey=key;
   if(pairs.length){plan.collabSeconds+=dt;out.collabSeconds=dt;}
   for(const e of plan.deliveries){
     if(!e.served&&age>=e.arrival){
       e.served=true;
       if(e.reaction==="refuse"){plan.refused++;out.refused++;}
       else{plan.drinks++;out.drinks++;}
     }
   }
   let boost=0;
   for(let i=0;i<4;i++){
     const r=plan.reactionAt(i,age)?.reaction;
     if(r==="sofiaCoffee"||r==="honzaMath")boost+=.62;
     else if(r==="happy")boost+=.20;
     else if(r==="lecture")boost-=.10;
   }
   const delta=(.84+plan.bonusRate+boost)*dt;
   plan.points+=delta;out.points=delta;
   if(plan.points>=plan.nextThreshold&&age-plan.lastBreakthrough>=7&&age<plan.end-3){
     plan.nextThreshold+=24;plan.lastBreakthrough=age;plan.lastJoint=pairs.length>0;
     plan.discoveries.push(age);out.breakthrough=true;out.joint=plan.lastJoint;
   }
   return out;
 }
 return {next,advance};
}

