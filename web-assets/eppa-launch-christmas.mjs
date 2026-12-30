import {drawCharacter,drawPenguinShow} from "./eppa-launch-cabaret.mjs";
import {PENGUIN_SPAN,penguinStage,createPenguinDebate} from "./eppa-launch-research.mjs";
import {createSnowfall} from "./eppa-launch-snow.mjs";
const clamp=x=>Math.max(0,Math.min(1,x)), smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
const lerp=(a,b,t)=>a+(b-a)*t;
export const CHRISTMAS_CAST=['Sofia','Honza','DBW','Peter','Řehořek','Jarik','Petra'];
export const HONZA_START=100, SAD_START=110, RESCUE_START=112;
export const SONG_START=115, SONG_END=147, GIVE_END=168, FIREWORKS_START=194, GIFTS_END=210;
export const PENGUIN_START=GIFTS_END, FAREWELL_START=PENGUIN_START+PENGUIN_SPAN;
export const CHRISTMAS_END=FAREWELL_START+12;
export const CHRISTMAS_SOLOS=[
 {i:5,stage:'carol',name:'Jarik',label:'Jarik · Pásli ovce valaši',depart:23,start:27,end:42,join:44.5,kind:'voice',tonic:43},
 {i:3,stage:'guitar',name:'Peter',label:'Peter · Deck the Halls · guitar & singing',depart:45,start:48,end:59,join:61.5,kind:'guitar',tonic:48},
 {i:0,stage:'cello',name:'Sofia',label:'Sofia · O Tannenbaum · family choir & espresso machine',depart:62,start:65,end:77,join:79.5,kind:'cello',tonic:48},
 {i:2,stage:'clarinet',name:'DBW',label:'David Bradley · God Rest Ye Merry, Gentlemen · clarinet',depart:80,start:83,end:94,join:96.5,kind:'clarinet',tonic:45},
 {i:1,stage:'bad-carol',name:'Honza',label:'Honza · Narodil se Kristus Pán…',depart:97,start:HONZA_START,end:SAD_START,join:SONG_START,kind:'bad-voice',tonic:48},
 {i:4,stage:'comet',name:'Řehořek',label:'Řehořek · A Star for Every Theorem · an original AI carol',depart:RESCUE_START,start:SONG_START,end:SONG_END,join:SONG_END+3,kind:'ai-voice',tonic:48}
];
// All six performers share one hat, handed off while the next musician is
// still in the ring. After the rescue carol it returns to Santa.
export const HAT_PASSES=CHRISTMAS_SOLOS.map((s,k)=>({
 from:s.i,to:CHRISTMAS_SOLOS[k+1]?.i??5,
 start:s.stage==='bad-carol'?SAD_START+.65:s.end+.12,
 end:s.stage==='bad-carol'?RESCUE_START-.08:s.end+1.50
}));
export const FAMILY_ARRIVAL=60.3, FAMILY_EXIT=80.3;
const FAMILY_SINGERS=[
 {name:'Mum',kind:'sofia-mum',shirt:'#ac7298'},
 {name:'Dad',kind:'sofia-dad',shirt:'#6c819d'},
 {name:'Chris',kind:'sofia-chris',shirt:'#4da4c6'}
];
const soloAt=t=>CHRISTMAS_SOLOS.find(s=>t>=s.start&&t<s.end);
const REACTIONS={
 Sofia:["A theorem! Look, look!","We can finally prove it!"],
 Honza:["Wait… this really works!","My Christmas wish came true!"],
 DBW:["Remarkable! Let me read that.","The whole structure is there!"],
 Peter:["Splendid! Every detail checks!","What a beautiful proof!"],
 "Jarik":["Aha! Such a short proof!","Wonderful, let's tell everyone!"],
 Petra:["My very own secretary!","Wonderful! No more paperwork!"]
};
// Do not freeze any visible part of the launch spectacle behind Christmas.
// A plane's trailing banner, smoke, graph fragments and rescued proofs must
// also be gone; merely checking the launch timer is not enough.
export function christmasSkyClear(world){
 return ['planes','shells','sparks','smoke','rings','graphs','parachutes','captions'].every(k=>world[k].length===0);
}
// The first real launch sets the scene; previews and subsequent missions do not.
// Local calendar dates, inclusive: December 18–26 every year.
export function isChristmasSeason(date=new Date()){
 return date.getMonth()===11&&date.getDate()>=18&&date.getDate()<=26;
}
export function shouldStartChristmas(world,played,date=new Date()){
 return isChristmasSeason(date)&&!played&&!world.preview&&world.volume===3&&world.version===1&&world.stats.launches===1&&world.age>=world.ignition+12&&world.rocket.y<=-75&&christmasSkyClear(world);
}
// These are fictional mathematical wishes, never claims of actual results.
export const GIFT_POOLS=[
 ["Sofia",["EPPA for all finite tournaments","Coherent EPPA for Steiner systems","Polynomial-size EPPA witnesses for graphs","A classification of minimal tournament EPPA witnesses"]],
 ["Honza",["A short direct density Hales–Jewett proof","Polynomial density Hales–Jewett with explicit bounds","Rado’s boundedness conjecture","A one-page density structural Ramsey theorem"]],
 ["Jarik",["A short proof of the girth Ramsey theorem","A deterministic density girth Ramsey theorem","Sharp sparse Ramsey bounds","Girth Ramsey for all closed hypergraphs"]],
 ["DBW",["Exact big Ramsey degrees for pseudotrees","Big Ramsey structures for all free-amalgamation limits","A complete big Ramsey theory of homogeneous metric spaces","A tree coding theorem for higher-arity structures"]],
 ["Peter",["A constructive Ramsey theorem for finite groups","A classification of finite permutation-group Ramsey degrees","Explicit EPPA bounds from permutation groups","A universal finite-group amalgamation theorem"]],
 ["Petra",["Her own robotic secretary"]]
];
export const GIFTS=GIFT_POOLS.map(([name,pool])=>[name,pool[0]]);
export function christmasGifts(seed){
 let rng=seed>>>0;return GIFT_POOLS.map(([name,pool])=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return [name,pool[Math.floor(rng/4294967296*pool.length)]];});
}
export function christmasKeyMatcher(){
 let typed='',last=0;
 return (key,time)=>{if(time-last>2200)typed='';last=time;
   if(!/^[a-z]$/i.test(key)){typed='';return false;}
   typed=(typed+key.toLowerCase()).slice(-9);
   if(typed.endsWith('christmas')){typed='';return true;}return false;
 };
}
export function christmasStage(t,cast){
 if(t<7)return ['snow','Sofia: Snow! SNOW!'];
 if(t<19)return ['battle','Sofia starts a snowball fight!'];
 if(t<27)return ['arrival','Jarik arrives as Santa. Petra brings Vánoční stromeček!'];
 const solo=soloAt(t);if(solo)return [solo.stage,solo.label];
 if(t<SAD_START){
   const returning=CHRISTMAS_SOLOS.find(s=>t>=s.end&&t<s.join);
   const leaving=CHRISTMAS_SOLOS.find(s=>t>=s.depart&&t<s.start);
   return ['dance',returning?returning.name+' rejoins the dance.':leaving?leaving.name+' walks out for the next carol.':'Everyone dances together.'];
 }
 if(t<RESCUE_START)return ['sad','Honza: I have no talent…'];
 if(t<SONG_START)return ['rescue','Řehořek: Honza, you make the theorems. I’ll sing!'];
 if(t<GIVE_END)return ['give','Řehořek brings a gift to each friend.'];
 if(t<FIREWORKS_START)return ['gift','Christmas wishes come true!'];
 if(t<GIFTS_END)return ['fireworks','A sky full of fireworks for the Christmas theorems!'];
 if(t<FAREWELL_START)return ['penguins',penguinStage(t-PENGUIN_START,cast).message];
 return ['farewell','Petra takes Vánoční stromeček home. Veselé Vánoce!'];
}
// The choreography is evaluated from absolute time, not frame count. Each
// entrance, change of formation, solo and exit has a continuous path.
export function createChristmas(W,H,ground,seed=251226,origins=[]){
 const snow=createSnowfall(W,ground,seed,{rampSeconds:15,initialFraction:.035});
 const gifts=christmasGifts(seed),sz=Math.min(1.45,W/430);
 let rng=(seed^0x7d2f3621)>>>0;
 const rand=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 const order=gifts.map((_,i)=>({i,r:rand()})).sort((a,b)=>a.r-b.r);
 const unwrap=Object.fromEntries(order.map(({i},k)=>[gifts[i][0],{start:GIVE_END+.35+k*1.35+rand()*.65,duration:1.55+rand()*1.20,reaction:REACTIONS[gifts[i][0]][rand()<.5?0:1]}]));
 const home=CHRISTMAS_CAST.slice(0,5).map((name,i)=>{const a=origins[i];return a&&Number.isFinite(a.x)&&Number.isFinite(a.y)?{x:a.x,y:a.y,scale:a.scale??sz,pose:a.pose??'stand',facing:a.facing??1}:{x:W*(.15+.7*i/4),y:ground-12,scale:sz,pose:'stand',facing:1};});
 return {W,H,ground,snow,gifts,home,unwrap,penguinCast:createPenguinDebate(seed^0x44a9c5),fireworks:makeFireworks(seed),fireworkCeiling:H*.23,t:0,step(dt){this.t=Math.min(CHRISTMAS_END,this.t+dt);snow.advanceTo(this.t);}};
}
const point=(x,y)=>({x,y});
const mixPoint=(a,b,f)=>point(lerp(a.x,b.x,f),lerp(a.y,b.y,f));
function treePosition(w,t){
 const {W,ground:g}=w,sz=Math.min(1.45,W/430);
 return point(t<27?lerp(W+65*sz,W/2,smooth((t-19)/8)):t<FAREWELL_START+1?W/2:lerp(W/2,W+100*sz,smooth((t-FAREWELL_START-1)/7)),g-11*sz);
}

function actorPoint(w,i,t){
 const {W,ground:g,home}=w,sz=Math.min(1.45,W/430),c=W/2,base=g-3;
 const tree=treePosition(w,t);
 const battle=u=>point(W*(.15+.7*i/4)+Math.sin(u*2+i)*Math.min(12,W*.025)*smooth((u-5)/2),base);
 const start=i<5?mixPoint(home[i],battle(t),smooth(t/4)):
   i===5?point(lerp(-38*sz,W*.10,smooth((t-19)/8)),base):point(tree.x+22*sz,tree.y+8*sz);
 // Dissolve the round into the audience gradually. The orbit continues under
 // the formation blend, so no discontinuity occurs even at a solo handover.
 // When the carol goes wrong the ring slows to a horrified standstill,
 // then gently regains its rhythm after the apology.
 const u=t-HONZA_START,v=t-RESCUE_START;
 const ringTime=u<=0?t:u<2?HONZA_START+u-u*u/4:v<=0?HONZA_START+1:v<2?HONZA_START+1+v*v/4:HONZA_START+v;
 const a=(ringTime-27)*.62+i*2*Math.PI/7,rx=Math.min(W*.28,140*sz);
 const ring=point(c+Math.cos(a)*rx,tree.y+Math.sin(a)*29*sz);
 // For the visiting ensemble the other dancers gently yield the left
 // foreground, then return to the same round as the family departs.
 const familyBlend=smooth((t-62)/3)*(1-smooth((t-77)/3.3));
 if(i!==0&&familyBlend>0){
   const f=(i-1)%3,row=Math.floor((i-1)/3),right=point(W*(.65+.135*f),g+(row?18:-33)*sz);
   Object.assign(ring,mixPoint(ring,right,familyBlend));
 }
 const entry=i<5?battle(Math.min(t,19)):i===5?point(W*.10,base):point(c+22*sz,tree.y+8*sz);
 let p=t<19?start:t<27? (i<5?mixPoint(battle(19),entry,smooth((t-19)/8)):start):mixPoint(entry,ring,smooth((t-27)/3.2));
 // The soloists have an actual performance station outside the dancers'
 // orbit; the robot sings well to the right of them, in the foreground.
 const soloPoint=i=>i===4?point(Math.min(W-30*sz,c+rx+72*sz),g+23*sz):point(Math.max(28*sz,c-rx-54*sz),base-1);
 for(const solo of CHRISTMAS_SOLOS){
   if(i!==solo.i)continue;
   const leave=solo.i===1?RESCUE_START:solo.end;
   const weight=smooth((t-solo.depart)/(solo.start-solo.depart))*(1-smooth((t-leave)/(solo.join-leave)));
   p=mixPoint(p,soloPoint(i),weight);
 }
 // Move into the gift formation while the last phrase is still ringing.
 // The giver walks between the waiting recipients on the foreground path.
 const slots=[1,2,3,4,0,5,6],span=Math.min(W*.84,420*sz),giftX=j=>c-span/2+span*j/6,giftY=j=>g+(j===3?25:16-(j%2)*4)*sz;
 const dest=point(giftX(slots[i]),giftY(slots[i]));
 p=mixPoint(p,dest,smooth((t-SONG_END)/2.5));
 if(i===4&&t>=SONG_END+2.5){
   // Walk from left to right with actual pauses at every recipient.
   const route=[4,0,1,2,3,5,6];
   const ks=route.map(j=>point(giftX(slots[j])-(j===4?0:22*sz),g+36*sz));
   const u=clamp((t-(SONG_END+2.5))/(GIVE_END-(SONG_END+2.5)))*(ks.length-1);
   const k=Math.min(ks.length-2,Math.floor(u));
   const visit=mixPoint(ks[k],ks[k+1],smooth((u-k)/.75));
   p=mixPoint(p,visit,smooth((t-(SONG_END+2.5))/.4));
 }

 if(t>=PENGUIN_START){
   // Walk from the gift row to a rear viewing area on both sides of the
   // tree. Leave the entire foreground clear for Jakub and his penguins.
   const audience=point(W*[.075,.20,.27,.745,.90,.80,.95][i],g-[29,53,29,53,29,20,68][i]*sz);
   const from=i===4?point(giftX(6)-22*sz,g+36*sz):dest;
   p=mixPoint(from,audience,smooth((t-PENGUIN_START)/4.3));
   if(t>=FAREWELL_START){
     const f=smooth((t-FAREWELL_START)/(CHRISTMAS_END-FAREWELL_START-1));
     if(i<5)p=mixPoint(audience,home[i],f);
     else if(i===5)p=mixPoint(audience,point(-60*sz,base),f);
     else p=mixPoint(audience,point(tree.x+22*sz,tree.y+8*sz),smooth((t-FAREWELL_START)/2.0));
   }
 }
 return p;
}
export function christmasActors(w,t=w.t){
 const sz=Math.min(1.45,w.W/430);
 return CHRISTMAS_CAST.map((name,i)=>{
  const p=actorPoint(w,i,t),a=actorPoint(w,i,Math.max(0,t-.025)),b=actorPoint(w,i,Math.min(CHRISTMAS_END,t+.025)),speed=Math.hypot(b.x-a.x,b.y-a.y)/.05;
  const walk=Math.min(2,speed/(13*sz)),facing=Math.abs(b.x-a.x)>.12?(b.x<a.x?-1:1):1;
  let pose='stand',jump=0,sad=false,speaking=false,distressed=false;
  if(t<7&&i===0){pose='cheer';jump=4*sz*Math.abs(Math.sin(t*7))*smooth(t/1.5);}
  else if(t<7&&i<5)pose=walk>.3?'stand':'stars';
  else if(t>=7&&t<19&&i<5)pose=Math.sin(t*5+i)>0?'snowthrow':'avoid';
  else if(i===6&&t>=19&&t<27||i===6&&t>=FAREWELL_START+1)pose='push';
  else if(t>=27&&t<SONG_END){pose=CHRISTMAS_SOLOS.some(s=>s.i===i&&((t>=s.depart&&t<s.start)||(t>=s.end&&t<s.join)))?'stand':'cheer';}
  const stage=christmasStage(t)[0],musician={carol:'Jarik',guitar:'Peter',cello:'Sofia',clarinet:'DBW','bad-carol':'Honza',comet:'Řehořek'}[stage];
  if(musician===name){pose=stage==='comet'?'lecture':'stand';speaking=stage==='carol'||stage==='comet'||((stage==='guitar'||stage==='bad-carol')&&christmasVocalActive(t,stage==='guitar'?'peter-voice':'bad-voice'));if(stage==='guitar')pose='guitar';}
  // Reactions start individually, grow increasingly horrified, then
  // relax as Honza apologizes. Everyone other than Honza covers their ears.
  if(i!==1&&t>=HONZA_START+.40+(i%4)*.36&&t<SAD_START){
    pose='ears';sad=true;distressed=true;
  }
  if(i!==1&&t>=SAD_START&&t<RESCUE_START)pose='stand';
  const pass=HAT_PASSES.find(p=>t>=p.start-.22&&t<p.end+.24);
  if(pass&&(i===pass.from&&t<pass.start+.22||i===pass.to&&t>pass.end-.42))pose='catch';
  if(name==='Honza'&&t>=SAD_START&&t<RESCUE_START){pose=pass&&i===pass.from&&t<pass.start+.22?'catch':'stand';sad=true;speaking=t<SAD_START+.65;}
  if(name==='Honza'&&t>=RESCUE_START&&t<SONG_START+7)pose=t<SONG_START+2?'stars':'cheer';
  const gift=w.unwrap[name],elapsed=gift?t-gift.start:-1,reveal=gift?gift.start+gift.duration:Infinity;
  if(t>=GIVE_END&&t<GIFTS_END&&gift){
    if(elapsed>=0&&t<reveal)pose='work';
    else if(t>=reveal){
      const d=t-reveal;
      pose=d<1.6?(i===2?'read':i===1?'think':'cheer'):d<4.2?(i===6?'lecture':i===3?'read':'cheer'):i===6?'cheer':'read';
      if(i!==2&&i!==1)jump=sz*(i===0?13:7)*Math.abs(Math.sin(d*(i===0?7:4.7)))*(1-smooth((d-1)/3));
      if(i===1&&d>1.6&&d<4)jump=sz*8*Math.abs(Math.sin((d-1.6)*5.5))*smooth((4-d)/.45);
      speaking=d>.25&&d<2.8;
    }
  }
  if(stage==='fireworks'){
    pose='cheer';speaking=false;
    jump=sz*(i===0?10:5)*Math.abs(Math.sin(t*(3.7+.3*i)+i))*smooth((t-FIREWORKS_START)/.8)*smooth((GIFTS_END-t)/2);
  }
  if(t>=PENGUIN_START&&t<FAREWELL_START){pose=walk>.25?'stand':penguinStage(t-PENGUIN_START,w.penguinCast).stage==='proof'?'cheer':'stand';}
  if(t>=FAREWELL_START&&i!==6)pose=walk>.25?'stand':'cheer';
  if((t<.12||t>=CHRISTMAS_END-1)&&i<5)pose=w.home[i].pose;
  const scale=i<5?lerp(w.home[i].scale,sz,smooth(t/3)*(1-smooth((t-FAREWELL_START)/11))):sz;
  return {name,i,x:p.x,y:p.y-jump,contactY:p.y,walk,pose,facing:i<5&&(t<.12||t>=CHRISTMAS_END-1)?w.home[i].facing:i===6&&pose==='push'?-1:facing,scale,sad,speaking,distressed,visible:i<5||t>=19||p.x>0&&p.x<w.W};
 });
}
// The airborne hat follows the actual moving recipients, with a parabolic
// arc, and shares the same geometry as the worn hat. No duplicate prop.
function hatAnchor(a){
 const z=a.scale*(a.i===5?.94:a.i===0?.88:1);
 return {x:a.x,y:a.y-(a.i===4?55:53)*z,z};
}
export function christmasHatState(w,t=w.t,actors=christmasActors(w,t)){
 if(t<19)return null;
 let holder=5;
 for(const p of HAT_PASSES){
   if(t<p.start)break;
   if(t<p.end){
     const u=(t-p.start)/(p.end-p.start),a=hatAnchor(christmasActors(w,p.start)[p.from]),b=hatAnchor(christmasActors(w,p.end)[p.to]);
     return {holder:null,from:p.from,to:p.to,x:lerp(a.x,b.x,u),y:lerp(a.y,b.y,u)-4*u*(1-u)*Math.min(96,65*a.z),z:lerp(a.z,b.z,u),rotation:Math.sin(u*Math.PI)*Math.sin(u*2*Math.PI)*.9};
   }
   holder=p.to;
 }
 return {holder,...hatAnchor(actors[holder]),rotation:0};
}
// All entrances, voice activity, brewing and cup levels use the same
// absolute score clock, so replay, frame rate and resizing cannot duplicate
// a coffee or move the machine out of musical time.
export function christmasFamilyState(w,t=w.t){
 const {W,ground:g}=w,sz=Math.min(1.45,W/430),solo=CHRISTMAS_SOLOS[2];
 if(t<FAMILY_ARRIVAL||t>=FAMILY_EXIT)return null;
 const x=Math.max(28*sz,W/2-Math.min(W*.28,140*sz)-54*sz);
 const wide=x>=160*sz;
 const targets=(wide?[-104,-66,38]:[34,67,100]).map(d=>x+d*sz);
 const exit=smooth((t-solo.end)/(FAMILY_EXIT-solo.end));
 const singers=FAMILY_SINGERS.map((p,i)=>{
   const arrive=smooth((t-FAMILY_ARRIVAL-i*.21)/(solo.start-FAMILY_ARRIVAL-i*.21));
   const from=-(i===2?140:35+43*i)*sz;
   return {...p,x:lerp(lerp(from,targets[i],arrive),from,exit),y:g-4+(i===1?-8:0)*sz,
     scale:sz*.92,walk:t<solo.start||t>=solo.end?1.5:0,
     facing:t>=solo.end?-1:1,speaking:christmasVocalActive(t,p.kind)};
 });
 const chris=singers[2],machineX=chris.x+34*sz;
 const cups=SOFIA_COFFEES.filter(e=>t>=e.time).map(e=>({...e,fill:smooth((t-e.time)/e.duration)}));
 const brewing=cups.find(e=>e.fill<1);
 return {singers,machine:{x:machineX,y:g+6*sz,scale:sz,cups,brewing:brewing??null,
   beeping:christmasVocalActive(t,'espresso-beep'),visible:machineX>-40*sz&&machineX<W+40*sz}};
}
const DELIVERY_ROUTE=['Sofia','Honza','DBW','Peter','Jarik','Petra'];
const deliveryTime=name=>SONG_END+2.5+(DELIVERY_ROUTE.indexOf(name)+.90)*(GIVE_END-SONG_END-2.5)/6;
export function giftState(w,name,t=w.t){
 const u=w.unwrap[name];if(!u)return null;
 const reveal=u.start+u.duration,open=smooth((t-u.start)/u.duration);
 return {...u,reveal,open,revealed:t>=reveal,age:t-reveal};
}
// Independent, deterministic fireworks: no collisions or changes to the
// paused launch world.  A rising sequence, two salvos and a grand finale.
export const FIREWORK_TIMES=Object.freeze([
  1,1.7,2.3,3.05,3.55,4.1,4.55,5.1,
  5.65,6.15,6.6,7.05,7.55,8.05,8.4,8.85,
  9.25,9.65,10.05,10.4,10.7,11.05,11.35,11.7,12.0,12.25,12.55,12.8
].map(dt=>FIREWORKS_START+dt));
const FESTIVE_COLORS=['#ffd064','#ff7ba6','#86eadc','#8abfff','#ef9bf5','#fff5ba'];
function makeFireworks(seed){
 let state=(seed^0xffd064)>>>0;
 const rand=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296);
 return FIREWORK_TIMES.map((time,i)=>{
   // Three lanes leave space for the tree and smiling mathematician stars.
   const lane=[.21,.77,.44,.60,.12,.87][i%6];
   const particles=Array.from({length:52},(_,j)=>{
     const angle=2*Math.PI*(j/52+(rand()-.5)*.021),r=.56+.44*rand();
     return {x:Math.cos(angle)*r,y:Math.sin(angle)*r,life:1.75+rand()*.95,phase:rand()*8};
   });
   const graph=i%4===2||i%5===4, n=i%3===0?5:6;
   const points=Array.from({length:n},(_,j)=>[Math.cos(j*2*Math.PI/n),Math.sin(j*2*Math.PI/n)]);
   const edges=points.flatMap((_,j)=>[[j,(j+1)%n],...(j<n/2&&n===6?[[j,j+3]]:[])]);
   return {time,launch:time-(.72+rand()*.19),life:2.9,x:lane+(rand()-.5)*.055,y:rand(),color:FESTIVE_COLORS[i%FESTIVE_COLORS.length],
     particles,graph,points,edges,radius:55+rand()*35};
 });
}
export function activeChristmasFireworks(w,t=w.t){
 return w.fireworks.filter(b=>t>=b.launch&&t<b.time+b.life);
}
function drawChristmasFireworks(ctx,w){
 const {W,ground:g,t}=w,sz=Math.min(1.45,W/430);
 const active=activeChristmasFireworks(w);if(!active.length)return;
 const treeHeight=Math.min(235*sz,W<850?230:g-365),crown=g-11*sz-treeHeight;
 // Keep the star portraits and labels clear, and no display over the HUD.
 const top=Math.max(245,w.fireworkCeiling+8);
 ctx.save();ctx.beginPath();ctx.rect(0,top,W,Math.max(1,g-top));ctx.clip();
 for(const b of active){
   const x=W*b.x,age=t-b.time;
   const nearTree=Math.abs(x-W/2)<treeHeight*.52;
   // Large side bouquets occupy the open sky above the campus. Smaller
   // central ones stay above the tree's crown rather than hiding behind it.
   const bottom=Math.max(top+34,nearTree?crown-10:g-135*sz);
   const zone=bottom-top,range=Math.max(15,Math.min(82*sz,zone*.39,W*.14));
   const y=top+range+(zone-2*range)*b.y;
   const r=Math.min(b.radius*sz,range);
   if(age<0){
     const u=clamp((t-b.launch)/(b.time-b.launch)),sx=W*(b.x<.5?.10:.90),sy=g-4;
     const pos=f=>[lerp(sx,x,f),lerp(sy,y,1-(1-f)**1.4)];
     const [px,py]=pos(u);
     for(let j=7;j>=1;j--){const [tx,ty]=pos(Math.max(0,u-j*.032));ctx.globalAlpha=(1-j/8)*.70;ctx.fillStyle=b.color;ctx.beginPath();ctx.arc(tx,ty,Math.max(.7,(3-j*.29)*sz),0,Math.PI*2);ctx.fill();}
     ctx.globalAlpha=.95;ctx.fillStyle='#fffbea';ctx.beginPath();ctx.arc(px,py,2.4*sz,0,Math.PI*2);ctx.fill();
     continue;
   }
   const expand=1-Math.exp(-age*2.35),fall=5*sz*age*age;
   if(age<.32){
     ctx.globalAlpha=.48*(1-age/.32);ctx.fillStyle=b.color;ctx.beginPath();ctx.arc(x,y,Math.max(1,r*.48*(.3+age*2)),0,Math.PI*2);ctx.fill();
     ctx.globalAlpha=.92*(1-age/.32);ctx.fillStyle='#fffde8';ctx.beginPath();ctx.arc(x,y,Math.max(1,5*sz*(1-age/.32)),0,Math.PI*2);ctx.fill();
   }
   // Draw faint sparkling trails behind each coloured point.
   ctx.strokeStyle=b.color;ctx.fillStyle=b.color;ctx.lineWidth=Math.max(.65,sz*.9);
   for(const p of b.particles){
     if(age>=p.life)continue;
     const alpha=(1-age/p.life)**.78*(.70+.30*Math.sin(age*15+p.phase)**2);
     const xx=x+p.x*r*expand,yy=y+p.y*r*expand+fall;
     const old=Math.max(0,age-.19),back=1-Math.exp(-old*2.35);
     ctx.globalAlpha=alpha*.72;ctx.beginPath();ctx.moveTo(x+p.x*r*back,y+p.y*r*back+5*sz*old*old);ctx.lineTo(xx,yy);ctx.stroke();
     ctx.globalAlpha=alpha;ctx.beginPath();ctx.arc(xx,yy,Math.max(.8,sz*(2.2-age*.39)),0,Math.PI*2);ctx.fill();
   }
   // Some bouquets form illuminated cycles or prism graphs.
   if(b.graph&&age<2.55){
     const alpha=smooth(age/.36)*(1-smooth((age-1.25)/1.3)),q=r*.78*expand;
     const xy=b.points.map(([u,v])=>[x+u*q,y+v*q+fall]);
     ctx.globalAlpha=alpha*.65;ctx.strokeStyle=b.color;ctx.lineWidth=1.5*sz;ctx.beginPath();
     for(const [a,d] of b.edges){ctx.moveTo(...xy[a]);ctx.lineTo(...xy[d]);}ctx.stroke();
     ctx.globalAlpha=alpha;ctx.fillStyle='#fff7d6';for(const [u,v] of xy){ctx.beginPath();ctx.arc(u,v,2.7*sz,0,Math.PI*2);ctx.fill();}
   }
 }
 ctx.restore();
}

export function drawChristmas(ctx,w){
 const {W,H,ground:g,t,snow,gifts}=w,stage=christmasStage(t)[0],c=W/2,sz=Math.min(1.45,W/430);
 const line=(a,b,x,y,color,width=1)=>{ctx.beginPath();ctx.strokeStyle=color;ctx.lineWidth=width;ctx.lineCap='round';ctx.moveTo(a,b);ctx.lineTo(x,y);ctx.stroke();};
 const circle=(x,y,r,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();};
 const ellipse=(x,y,rx,ry,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill();};
 const text=(s,x,y,n,color='#fff4d1',weight=750)=>{ctx.font=(weight>=700?'bold ':'')+n+'px sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle=color;ctx.fillText(s,x,y);};
 const poly=(ps,color)=>{ctx.beginPath();ctx.moveTo(...ps[0]);for(const p of ps.slice(1))ctx.lineTo(...p);ctx.closePath();ctx.fillStyle=color;ctx.fill();};
 const star=(x,y,r,color)=>{let ps=[];for(let i=0;i<10;i++){let a=-Math.PI/2+i*Math.PI/5,d=i%2?r*.42:r;ps.push([x+d*Math.cos(a),y+d*Math.sin(a)]);}poly(ps,color);};
 const box=(x,y,r,color,open=0)=>{ctx.fillStyle=color;ctx.fillRect(x-r,y-r*1.2,r*2,r*1.5);ctx.fillStyle='#ffdc8c';ctx.fillRect(x-r*.16,y-r*1.2,r*.32,r*1.5);ctx.fillRect(x-r,y-r*.65,r*2,r*.22);ctx.save();ctx.translate(x,y-r*1.2);if(open){ctx.translate(r*.8*open,-r*.70*open);ctx.rotate(.95*open);}ctx.fillStyle=color;ctx.fillRect(-r*1.12,-r*.32,r*2.24,r*.38);ctx.fillStyle='#ffdc8c';ctx.fillRect(-r*.16,-r*.32,r*.32,r*.38);line(0,-r*.32,-r*.42,-r*.65,'#ffdc8c',2);line(0,-r*.32,r*.42,-r*.65,'#ffdc8c',2);ctx.restore();};
 // The caller has rendered the ordinary launch sky, moon, terrain,
 // launch pad, snowfall accumulation, and permanent workshop.
 const base=g-3,treeY=g-11*sz,tableY=g-21*sz;
 const treeX=treePosition(w,t).x;
 drawChristmasFireworks(ctx,w);
 function tree(x,y){
   const h=Math.min(235*sz,W<850?230:g-365),r=h*.34;
   ctx.fillStyle='#805137';ctx.fillRect(x-6*sz,y-25*sz,12*sz,25*sz);
   for(let i=3;i>=0;i--){const a=i/4;poly([[x,y-h+(.54*h)*a],[x-r*(.46+.18*i),y-h+(.44+.15*i)*h],[x+r*(.46+.18*i),y-h+(.44+.15*i)*h]],['#1f8368','#1b735b','#17614e','#12503f'][i]);}
   for(let j=0;j<20;j++){const f=(j+1)/22,y0=y-h+f*h*.90,x0=x+Math.sin(j*3.1)*f*r*.83;circle(x0,y0,(2.6+j%2)*sz,['#ffdb8d','#f39983','#a9dcff'][j%3]);}
   for(let j=0;j<14;j++){let f=j/14;circle(x+Math.sin(j*2.5)*f*r*.7,y-h+f*h,.9*sz,'#fff6b8');}
   star(x,y-h-2*sz,13*sz,'#ffdf76');
   text('Vánoční stromeček',x,y-(stage==='penguins'?120:46)*sz,Math.min(11*sz,W*.032),'#fff4d1');
 }

 const actor=(name,x,y,options={})=>{const z=options.scale??sz;ellipse(x,y+2,11*z,3*z,'#111f3766');drawCharacter(ctx,w,{line,circle,text},name,x,y,{scale:z,happy:true,...options,santa:name==='Jarik',santaHat:false,nameOffsetY:options.nameOffsetY??(name==='Jarik'?-10*z:0)});};
 const positions=christmasActors(w),hat=christmasHatState(w,t,positions);
 function drawHat(h){
   ctx.save();ctx.translate(h.x,h.y);ctx.rotate(h.rotation);ctx.scale(h.z,h.z);
   ctx.beginPath();ctx.moveTo(-11,0);ctx.quadraticCurveTo(-3,-22,13,-10);ctx.lineTo(15,-2);ctx.lineTo(8,0);ctx.closePath();
   ctx.fillStyle='#c22c40';ctx.fill();line(-11,0,11,0,'#fff9ec',4);circle(15,-2,4,'#fff9ec');ctx.restore();
 }
 const musician={carol:'Jarik',guitar:'Peter',cello:'Sofia',clarinet:'DBW','bad-carol':'Honza',comet:'Řehořek'}[stage];
 function instrument(a){
   const {x,y,name}=a;ctx.save();ctx.translate(x,y);ctx.scale(sz,sz);
   if(name==='Peter'){
     // Visible fretting, an angled fretboard, strumming wrist and strings
     // move with the actual accompaniment's scheduled chord strikes.
     const play=christmasGuitarState(t),strum=play.stroke;
     ctx.save();ctx.rotate(-.07*Math.sin((t-48)*3));
     ctx.save();ctx.translate(8,-26);ctx.rotate(-.58);
     ellipse(-3,0,11,10,'#805035');ellipse(3,0,10,9,'#d59a53');ellipse(-5,0,8.5,9,'#edb974');
     circle(4,0,3.5,'#56402d');line(12,0,36,0,'#754a34',6);
     line(35,0,42,0,'#c68b4d',7);
     for(let k=0;k<6;k++){line(15+k*3,-3,15+k*3,3,'#ddc8a9',.65);line(-7,-1.7+k*.68,40,-1.7+k*.68,'#f6ead1',.36);}
     line(-7,-4,-7,4,'#65432c',2);
     for(let k=0;k<3;k++){circle(37+k*1.7,-4,1,'#e9d8b8');circle(37+k*1.7,4,1,'#e9d8b8');}
     const fret=18+play.fret*3;
     // Pick hand crosses the sound hole on alternating down/up strokes.
     const pickY=5.5*strum;
     line(-5,6,-1,pickY,'#efc5a4',3.3);circle(-1,pickY,2.2,'#efc5a4');
     for(let j=0;j<3;j++)line(fret+j*2,-5,fret+j*2,-.8+(j%2)*2,'#efc5a4',1.8);
     ctx.restore();
     const angle=-.58,fx=8+fret*Math.cos(angle)+4*Math.sin(angle),fy=-26+fret*Math.sin(angle)-4*Math.cos(angle);
     line(-9,-32,-14,-20,'#efc5a4',3.8);line(-14,-20,8-1*Math.cos(angle)-pickY*Math.sin(angle),-26-Math.sin(angle)+pickY*Math.cos(angle),'#efc5a4',3.3);
     line(9,-31,19,-22,'#efc5a4',3.8);line(19,-22,fx,fy,'#efc5a4',3.3);circle(fx,fy,2.4,'#efc5a4');
     ctx.restore();
   }
   if(name==='Sofia'){ellipse(8,-14,8,13,'#b77139');ellipse(8,-25,6,8,'#d39054');line(8,-21,8,-45,'#724731',4);line(8,-40,8,-2,'#f1e0a6',.7);line(8,-2,8,4,'#795d42',1);line(-3+4*Math.sin(t*6),-20,21+4*Math.sin(t*6),-16,'#e6d5bd',2);}
   if(name==='DBW'){line(2,-40,16,-14,'#171c29',4);for(let i=0;i<5;i++)circle(5+i*2.1,-34+i*3.8,1,'#f7d8ab');ellipse(16,-14,3,2,'#11202b');}
   ctx.restore();
 }
 // Painter's algorithm based on each object’s contact with the ground.
 // Back dancers are genuinely occluded by both the tree and the table.
 const layers=[];
 const family=christmasFamilyState(w,t);
 if(family){
   for(const a of family.singers)layers.push({y:a.y,draw(){
     actor(a.name,a.x,a.y,{scale:a.scale,shirt:a.shirt,walk:a.walk,facing:a.name==='Chris'&&a.walk?-1:a.facing,pose:a.name==='Chris'&&a.walk?'push':'stand',speaking:a.speaking,nameOffsetY:a.name==='Dad'?-3*a.scale:0});
     if(a.speaking){
       const f=(t*1.35+(a.name==='Mum'?.1:a.name==='Dad'?.45:.75))%1;
       ctx.save();ctx.globalAlpha=(1-f)*.8;text('♪',a.x+12*a.scale,a.y-(70+24*f)*a.scale,13*a.scale,'#ffe2a1');ctx.restore();
     }
   }});
   const m=family.machine;
   if(m.visible)layers.push({y:m.y,draw(){
     ctx.save();ctx.translate(m.x,m.y);ctx.scale(m.scale,m.scale);
     // A compact mobile stainless steel espresso bar: wheels, reservoir,
     // pressure gauge, brew head, portafilter, lit controls, and cups.
     ellipse(0,1,18,3,'#111f3766');
     for(const d of [-1,1]){
       line(d*14,-12,d*14,-2,'#9b9ba0',2.2);circle(d*14,-1,3.2,'#283043');
     }
     ctx.fillStyle='#75523d';ctx.fillRect(-18,-16,36,4);
     ctx.fillStyle='#576879';ctx.fillRect(-16,-51,32,35);
     ctx.fillStyle='#d2deea';ctx.fillRect(-14,-49,28,12);
     ctx.fillStyle='#a1afbc';ctx.fillRect(-16,-37,4,21);ctx.fillRect(12,-37,4,21);
     ctx.fillStyle='#29384a';ctx.fillRect(-12,-37,24,17);
     circle(-7,-44,3.4,'#eaf3f3');line(-7,-44,-5.5,-46,'#59697a',1);
     circle(8,-44,2.4,m.beeping?'#ffde72':'#87c6aa');
     ctx.fillStyle='#aebeca';ctx.fillRect(-8,-37,16,3);ctx.fillRect(-5,-34,10,2);
     line(5,-35,12,-32,'#c7ccd1',2.3);
     ctx.fillStyle='#d7e0e5';ctx.fillRect(-14,-19,28,3);
     // One cup per distinct return to C, with a stream only during brewing.
     // The first cup slides to the side when the second arrives.
     const first=m.cups[0],second=m.cups[1],cupX=i=>i===0?lerp(0,-8,second?smooth((t-second.time)/.22):0):lerp(8,3,second?smooth((t-second.time)/.22):0);
     function cup(x,fill){
       ellipse(x,-18.5,4.7,1.3,'#243140');
       ctx.fillStyle='#f8edd8';ctx.fillRect(x-3.5,-26,7,7);
       ctx.strokeStyle='#f8edd8';ctx.lineWidth=1.3;ctx.beginPath();ctx.arc(x+4,-23,2.6,-Math.PI/2,Math.PI/2);ctx.stroke();
       ctx.fillStyle='#815034';ctx.fillRect(x-2.7,-20.3-5.0*fill,5.4,5*fill);
       ellipse(x,-20.3-5*fill,2.7,.65,'#d7aa67');
     }
     if(!first)cup(0,0);
     else{cup(cupX(0),first.fill);if(second)cup(cupX(1),second.fill);}
     if(m.brewing){
       const cx=m.brewing===first?cupX(0):cupX(1);
       line(0,-32,cx,-26,'#d39b61',1.8);
       for(let j=0;j<3;j++){const f=((t-m.brewing.time)*1.6+j/3)%1;ctx.save();ctx.globalAlpha=(1-f)*.65;line(cx+Math.sin(f*4+j)*2,-27-8*f,cx+Math.sin(f*5+j)*3,-30-8*f,'#f8f2df',1);ctx.restore();}
     }
     if(m.beeping){text('♫',18,-48,11,'#ffde72');circle(8,-44,3,'#ffe590');}
     ctx.restore();
     text('Espresso',m.x,W<540?m.y+14*m.scale:m.y-58*m.scale,Math.min(11*m.scale,W*.031),'#ffe3a2');
     if(m.brewing)text('C!',m.x,m.y-72*m.scale,Math.min(13*m.scale,W*.035),'#aef0c2');
   }});
 }

 if(t>=19&&t<FAREWELL_START+8)layers.push({y:treeY,draw(){tree(treeX,treeY);}});
 if(t>=24&&t<GIFTS_END+4)layers.push({y:tableY+28*sz,draw(){
   ctx.save();ctx.translate(lerp(W+120*sz-c,0,smooth((t-24)/3))+lerp(0,-W*.5-65*sz,smooth((t-GIFTS_END)/4)),0);
   line(c-35*sz,tableY,c-40*sz,tableY+28*sz,'#886446',5*sz);line(c+35*sz,tableY,c+40*sz,tableY+28*sz,'#886446',5*sz);
   ellipse(c,tableY,47*sz,15*sz,'#b93144');ellipse(c,tableY-2*sz,44*sz,12*sz,'#f6ead1');
   for(let i=0;i<5;i++)circle(c+(i-2)*14*sz,tableY,3*sz,'#b98746');
   line(c,tableY,c,tableY-17*sz,'#fff0c9',3);circle(c,tableY-19*sz,3*sz,'#ffd472');ctx.restore();
 }});
 for(const a of positions.filter(a=>a.visible))layers.push({y:a.contactY,draw(){
   actor(a.name==='Řehořek'&&t>=CHRISTMAS_END-1?'Řehoř':a.name,a.x,a.y,{pose:a.pose,walk:a.walk,facing:a.facing,scale:a.scale,sad:a.sad,happy:!a.sad,headShake:a.distressed,speaking:a.speaking,nameOffsetY:hat?.holder===a.i?-16*a.scale:t>=SONG_END+2.5&&t<GIFTS_END?(a.name==='DBW'?76*sz:W<540?(a.i%2?7:-9)*sz:undefined):undefined});
   if(musician===a.name&&['guitar','cello','clarinet'].includes(stage))instrument(a);
   if(hat?.holder===a.i)drawHat(hat);
   if(a.distressed&&[0,2,3,5,6,4][Math.min(5,Math.floor((t-HONZA_START)/1.6))]===a.i){
     const msg=['Oh no!','', 'The wrong key!', 'Not that note!', 'Pitch error!', 'Ach jo…','My ears!'][a.i];
     text(msg,Math.max(46,Math.min(W-46,a.x)),a.y-85*a.scale,Math.min(11*a.scale,W*.029),'#ffb8a6');
   }
   const gift=giftState(w,a.name),i=gifts.findIndex(q=>q[0]===a.name);
   if(gift&&t>=deliveryTime(a.name)&&t<GIFTS_END+1){
     const f=clamp((t-deliveryTime(a.name))/.45);
     const z=6.7*sz,px=a.x+10*sz,py=a.contactY-7*sz;
     if(!gift.revealed||gift.age<3.0){ctx.save();ctx.globalAlpha=f*(1-smooth((gift.age-2)/1));box(px,py,z,['#aa4158','#4d9d92','#426fa5','#b078b0','#bc7754','#4d8caa'][i],gift.open);ctx.restore();}
     // A cascade of ribbons and paper stars follows the lid, at each
     // person's independent reveal time. The proof grows out of the box.
     if(gift.open>0&&gift.age<1.8){
       for(let j=0;j<9;j++){const v=smooth(gift.open)*(.7+.3*Math.sin(j*4.1)),elapsed=Math.max(0,t-gift.start);const xx=px+Math.sin(j*4.3)*sz*(8+20*v),yy=py-12*sz-v*(8+j%4*5)*sz+Math.max(0,gift.age)*8*sz;ctx.save();ctx.globalAlpha=(1-smooth(gift.age/1.8))*.85;ctx.translate(xx,yy);ctx.rotate(elapsed*3+j);ctx.fillStyle=['#ffd574','#ff879f','#a6ebe2'][j%3];ctx.fillRect(-2*sz,-3*sz,4*sz,6*sz);ctx.restore();}
     }
     if(gift.revealed&&a.name!=='Petra'){
       const f=smooth(gift.age/.75),proofX=a.x+14*sz,proofY=a.y-27*sz-11*sz*f;
       ctx.save();ctx.translate(proofX,proofY);ctx.rotate((i%2?1:-1)*.16+.1*Math.sin(t*3+i));ctx.scale(f,Math.max(.05,f));ctx.fillStyle='#ffefd2';ctx.fillRect(-8*sz,-13*sz,16*sz,26*sz);
       text('Q.E.D.',0,-7*sz,5.5*sz,'#235667');
       for(let k=0;k<3;k++)line(-5*sz,(-1+3*k)*sz,5*sz,(-1+3*k)*sz,'#8294a1',.8*sz);
       if(i===0){line(-4*sz,8*sz,4*sz,8*sz,'#428b85',1);circle(-4*sz,8*sz,1.6*sz,'#428b85');circle(4*sz,8*sz,1.6*sz,'#428b85');}else text('∎',4*sz,8*sz,6*sz,'#235667');
       ctx.restore();
     }
   }
 }});
 layers.sort((a,b)=>a.y-b.y).forEach(o=>o.draw());
 if(hat&&hat.holder===null)drawHat(hat);
 if(stage==='battle'&&snow.landed>0){for(let k=0;k<28;k++){let u=(t-7-k*.39)/.78;if(u<0||u>1)continue;let from=k%2?1+k%4:0,to=from===0?1+k%4:0;let a=positions[from],b=positions[to];circle(lerp(a.x,b.x,u),lerp(a.y,b.y,u)-34*sz-160*sz*u*(1-u),3.7*sz,'#fff');}}
 if(stage==='give'){
   const name=DELIVERY_ROUTE.find(name=>t>=deliveryTime(name)-.55&&t<deliveryTime(name));
   if(name){const target=positions.find(a=>a.name===name),robot=positions[4],f=smooth((t-deliveryTime(name)+.55)/.55);
    box(lerp(robot.x,target.x+10*sz,f),lerp(robot.y-27*sz,target.contactY-7*sz,f),8*sz,'#bd445e');}
 }
 const petraGift=giftState(w,'Petra');
 if(petraGift.revealed&&t<GIFTS_END+9){
   const p=positions[6],f=smooth(petraGift.age/1.15),x=p.x-8*sz-(12*sz*f),y=p.y+13*sz;
   ctx.save();ctx.globalAlpha=f*(1-smooth((t-(GIFTS_END+7))/2));actor('Secretary',x,y,{robot:true,scale:sz*.70*f,pose:petraGift.age<2?'cheer':t>=GIFTS_END?'stand':'work',walk:t>=GIFTS_END?p.walk:0});ctx.restore();
 }
 if(stage==='comet'){
   const r=positions[4];for(let j=0;j<7;j++){let f=(t*1.1+j/7)%1;ctx.save();ctx.globalAlpha=(1-f)*.8;text(['♪','♫','✧'][j%3],r.x+Math.sin(j*3.1+t*2)*33*sz,r.y-65*sz-f*63*sz,12*sz,'#ffecaa');ctx.restore();}
   if(t>=SONG_START+1&&t<SONG_START+15){const f=clamp((t-SONG_START-1)/14),x=lerp(-30,W+30,f),y=146+23*Math.sin(f*Math.PI);
   for(let i=28;i>0;i--)line(x-i*4*sz,y+i*1.4*sz,x-(i-1)*4*sz,y+(i-1)*1.4*sz,'rgba(255,222,144,'+(.03+.5*(1-i/28))+')',Math.max(1,7*sz*(1-i/28)));
   star(x,y,14*sz,'#fff3b1');}
 }
 if(t>=SONG_START+10&&t<CHRISTMAS_END-2){
   const heavens=['Erdős','Euler','Gauss','Ramsey','Rado','Noether'];
   const rr=Math.min(17,W*.042),bright=t>=GIVE_END?1:0;
   // Two graceful arcs below the HUD; the central sky and tree stay clear.
   const coords=[[.095,205],[.255,169],[.41,205],[.59,205],[.745,181],[.905,205]];
   for(let i=0;i<heavens.length;i++){
     const [xf,yy0]=coords[i],xx=W*xf,yy=yy0+1.5*Math.sin(t*1.2+i);
     ctx.save();ctx.globalAlpha=smooth((t-SONG_START-10)/1.8)*smooth((CHRISTMAS_END-2-t)/3);
     circle(xx,yy,rr*1.55,bright?'#ffd57433':'#f4cb6c15');
     star(xx,yy,rr*(1+.07*Math.sin(t*3+i)),bright?'#ffe09a':'#eec978');
     circle(xx,yy,rr*.55,'#fff2c4');circle(xx-rr*.19,yy-rr*.1,rr*.06,'#544251');circle(xx+rr*.19,yy-rr*.1,rr*.06,'#544251');
     ctx.strokeStyle='#544251';ctx.lineWidth=1.4;ctx.beginPath();ctx.arc(xx,yy+rr*.02,rr*.24,0,Math.PI);ctx.stroke();
     text(heavens[i],xx,yy+rr+10,Math.min(12,W*.029),'#ffedbc');
     if(bright){const surprise=Math.max(...Object.keys(w.unwrap).map(n=>{const a=giftState(w,n).age;return a>=0&&a<2?Math.sin(a*Math.PI/2):0;}));for(let k=0;k<4;k++){const a=t*1.3+k*Math.PI*.5+i,rad=rr*(1.3+.22*Math.sin(t*4+k));star(xx+Math.cos(a)*rad,yy+Math.sin(a)*rad,2.4+surprise*2.7,'#fff8d7');}}
     ctx.restore();
   }
 }
 if(stage==='cello'){
   const verse=t<69.3?'O Tannenbaum, o Tannenbaum,':'wie treu sind deine Blätter!';
   text(verse,c,Math.min(175,H*.25),Math.min(19,W*.04),'#fff4d1');
   text('Sofia, Mum, Dad & Chris · espresso in C',c,Math.min(202,H*.30),Math.min(13,W*.032),'#b8e4cf');
 }
 if(stage==='guitar'){
   const verse=t<51.5?'Deck the halls with boughs of holly':t<55?'Fa la la la la…':'…la la la la!';
   text(verse,c,Math.min(175,H*.25),Math.min(19,W*.04),'#fff4d1');
 }
 if(stage==='carol'){
   const verse=t<33?'Pásli ovce valaši':t<37?'při betlémské salaši':'Hajdom, hajdom, tydlidom!';
   text(verse,c,Math.min(175,H*.25),Math.min(19,W*.046),'#fff4d1');
 }
 if(stage==='bad-carol'){
   const a=positions[1],u=t-HONZA_START;
   text(u<5?'Narodil se Kristus Pán…':'…veselme se?',c,Math.min(175,H*.25),Math.min(19,W*.046),'#fff4d1');
   for(let j=0;j<3;j++){
     const f=(u*.9+j/3)%1;
     ctx.save();ctx.globalAlpha=(1-f)*.85;text(['♪','♯?','♭!'][j],a.x+Math.sin(j*3.1+u*5)*22*sz,a.y-69*sz-f*42*sz,12*sz,'#ffb8a6');ctx.restore();
   }
 }
 if(stage==='sad'){const a=positions[1];text('I have no talent…',Math.max(70,Math.min(W-70,a.x)),a.y-95*sz,Math.min(15*sz,W*.037),'#d0e7ff');}
 if(stage==='rescue'||stage==='comet'){
   const h=positions[1];
   if(t<SONG_START+1.5)text('Honza, you make the theorems. I’ll sing!',c,235,Math.min(18,W*.036),'#ffe3a2');
   const lyric=christmasLyricAt(t);
   if(lyric){const y=262,fs=Math.min(18,W*.035);text(lyric,c,y,fs,'#fff2c7');}
   if(t<SONG_START+6&&t>=SONG_START+2){const f=smooth((t-SONG_START-2)/.8)*(1-smooth((t-SONG_START-5)/1));ctx.save();ctx.globalAlpha=f;star(h.x,h.y-84*sz,8*sz,'#ffe1a0');ctx.restore();}
 }
 if(stage==='gift'){
   // Each recipient gets its own simultaneous, readable announcement.
   // Two wings avoid the tree; at phone width the cards sit above its crown.
   const cw=Math.min(284,W*.46),ch=W<540?65:67,top=234,fs=Math.min(13,W*.031);
   for(let i=0;i<gifts.length;i++){
     const [name,gift]=gifts[i],col=Math.floor(i/3),row=i%3,x=col?W-cw/2-5:cw/2+5,y=top+row*(ch+4);
     const state=giftState(w,name),f=smooth((t-state.reveal)/.65)*(1-smooth((t-(FIREWORKS_START-1.6))/1.6));if(f<=0)continue;
     ctx.save();ctx.globalAlpha=f;
     ctx.fillStyle='#142e46ee';ctx.fillRect(x-cw/2,y,cw,ch);ctx.strokeStyle='#e8cc8d';ctx.strokeRect(x-cw/2+.5,y+.5,cw-1,ch-1);
     text(name+' · HURRAH!',x,y+10,fs,'#ffe39c');
     ctx.font='bold '+fs+'px sans-serif';const rows=[];let rowText='';
     for(const word of gift.split(' ')){if(rowText&&ctx.measureText(rowText+' '+word).width>cw-12){rows.push(rowText);rowText=word;}else rowText+=(rowText?' ':'')+word;}if(rowText)rows.push(rowText);
     const fss=Math.min(fs,(ch-39)/Math.max(1,rows.length-1)-1);
     for(let j=0;j<rows.length;j++)text(rows[j],x,y+22+j*(fss+1),fss,'#fff8df');
     ctx.font=(fs-1)+'px sans-serif';const rs=Math.min(fs-1,(fs-1)*(cw-10)/Math.max(1,ctx.measureText(state.reaction).width));
     text(state.reaction,x,y+ch-8,rs,'#a6e9d5',650);
     ctx.restore();
   }
   // The persistent HUD already marks the entire scene as fictional.
 }
 if(stage==='penguins')drawPenguinShow(ctx,w,{line,circle,text},t-PENGUIN_START,w.penguinCast);
 snow.drawAir(ctx,(.35+.65*smooth(t/5))*(1-smooth((t-(CHRISTMAS_END-3))/3)));
}

// Traditional public-domain melodies in original, deliberately simple
// arrangements; the finale is an original melody with luminous arpeggios.
function score(start,notes,beat,kind){
 let t=start;return notes.map(([note,d=1,v='ah'])=>{const e={time:t,note,duration:d*beat*.98,kind,v,amp:1};t+=d*beat;return e;});
}
const pasli=[[55,1,'ah'],[62,1,'eh'],[62,1,'oh'],[60,1,'eh'],[59,1,'ah'],[60,1,'ah'],[62,2,'eh'],[55,1,'eh'],[62,1,'eh'],[62,1,'eh'],[60,1,'eh'],[59,1,'ah'],[57,1,'ah'],[55,2,'eh'],[59,1,'ah'],[59,1,'oh'],[59,1,'ah'],[60,1,'oh'],[59,1,'eh'],[57,1,'eh'],[55,2,'oh']];
const deck=[[79,1.5],[77,.5],[76,1],[74,1],[72,1],[74,1],[76,1],[72,1],[74,.5],[76,.5],[77,.5],[74,.5],[76,1.5],[74,.5],[72,2]];
const tannen=[[55,1],[60,1.5],[60,.5],[60,2],[62,1],[64,1.5],[64,.5],[64,2],[64,1],[62,.5],[64,.5],[65,1],[59,1],[62,1],[60,2]];
const merry=[[57,1],[57,1],[64,1],[64,1],[62,1],[60,1],[59,1],[57,1],[55,1],[57,1],[59,1],[60,1],[62,2],[64,2],[64,1],[62,1],[60,1],[59,1],[57,3]];
const finale=[[72,1],[76,1],[79,2],[81,1],[79,1],[76,2],[74,1],[77,1],[81,2],[79,1],[77,1],[74,2],[72,1],[76,1],[83,2],[84,1],[83,1],[79,2],[76,1],[74,1],[72,3]];
// A single score, never the ordinary campus music layered over a solo.
// Traditional performances remain unaccompanied except for a very soft
// sustained tonic, or a single chord at phrase boundaries.
function fillPhrase(start,end,phrase,b,kind){let out=[],t=start;
 const length=phrase.reduce((sum,n)=>sum+(n[1]??1),0)*b;
 while(t<end){out.push(...score(t,phrase,b,kind).filter(e=>e.time<end).map(e=>({...e,duration:Math.min(e.duration,end-e.time)})));t+=length;}
 return out;
}
const EVENTS=[],GUITAR_STROKES=[],SOFIA_COFFEES=[];
function add(time,note,duration,kind,amp=1,v='ah'){
 if(time<CHRISTMAS_END&&duration>0)EVENTS.push({time,note,duration:Math.min(duration,CHRISTMAS_END-time),kind,amp,v});
}
const C=[48,55,60,64,67],G=[43,55,59,62,67],Am=[45,52,57,60,64],F=[41,53,57,60,65],Dm=[50,57,62,65,69],Em=[40,55,59,64,67];
function chamber(start,end,phrase,beat,kind,chords){
 const lead=fillPhrase(start,end,phrase,beat,kind);EVENTS.push(...lead);
 for(let t=start,k=0;t<end-1e-6;t+=4*beat,k++){
   const h=chords[k%chords.length];
   add(t,h[0],Math.min(beat*4.02,end-t),'bass',.6);
   for(let j=0;j<4&&t+j*beat<end;j++)add(t+j*beat,h[j+1],Math.min(beat*1.7,end-t-j*beat),'bell',.56);
 }
}
// Ring off the launch soundtrack first. The opening bells enter gently
// on the final C-major chord (the audio engine supplies that cadence).
chamber(3,25,finale,.45,'star',[C,Am,F,G]);
function transitionMusic(start,end,tonic){
 // A short original, quiet dance interlude: a ringing tonic and an answer.
 // No next soloist is audible until the previous one has rejoined the ring.
 const d=end-start;
 add(start,tonic,Math.min(d,.95),'solo-bed',.48);
 add(start+.1,tonic+19,Math.min(d-.1,1.3),'bell',.42);
 if(d>2){add(start+1.5,tonic+12,1.3,'bell',.27);add(start+2.7,tonic+7,Math.min(d-2.7,1.6),'bell',.32);}
 if(d>4.5)add(end-1.6,tonic,1.6,'solo-bed',.5);
}
// Each traditional tune is played exactly once, with a phrase-ending
// ritardando, longer final tonic and a diminuendo, never a clipped repeat.
const phrases=[pasli,deck,tannen,merry];
for(const [i,s] of CHRISTMAS_SOLOS.slice(0,4).entries()){
 const phrase=phrases[i],tempo=phrase.map((n,k)=>(n[1]??1)*(k===phrase.length-1?1.38:k===phrase.length-2?1.22:k===phrase.length-3?1.08:1));
 const tail=s.kind==='guitar'?1.0:.55;
 const scale=(s.end-s.start-tail)/tempo.reduce((a,b)=>a+b,0);
 let time=s.start;
 for(let k=0;k<phrase.length;k++){
   const [note,,v='ah']=phrase[k],length=tempo[k]*scale;
   const duration=length*(k===phrase.length-1?.97:.95),amp=k===phrase.length-1?.66:k===phrase.length-2?.82:.94;
   add(time,note,duration,s.kind,amp,v);
   if(s.kind==='guitar')add(time,note-12,duration,'peter-voice',amp*.93,['ah','eh','oh','ah'][k%4]);
   if(s.kind==='cello'){
     // Three separate voices harmonize the cello in C major. The parents
     // and Chris have intentionally distinct registers, not voice clones.
     const pc=note%12,chord=pc===5?[41,57]:pc===2||pc===11?[43,59]:[48,64];
     const vowel=['oh','ah','eh','ah','oo'][k%5];
     add(time,note+12,duration,'sofia-mum',amp*.48,vowel);
     add(time,chord[0],duration,'sofia-dad',amp*.51,'oo');
     add(time,chord[1],duration,'sofia-chris',amp*.45,vowel);
     // The espresso machine beeps quietly in tune at selected notes, and
     // always gives a distinctive double tonic beep on a return to C.
     const tonic=pc===s.tonic%12&&(k===0||phrase[k-1][0]%12!==pc);
     if(k%2===0||tonic)add(time,note+24,Math.min(.13,length*.45),'espresso-beep',tonic?.8:.40);
     if(tonic){
       add(time+.16,note+24,.12,'espresso-beep',.58);
       const pour=Math.min(.85,s.end-time-.15);
       SOFIA_COFFEES.push({time,duration:pour,note});
       add(time,note,pour,'espresso-pour',.70);
     }
   }
   time+=length;
 }
 // Sparse, almost inaudible tonic support; no second melody.
 if(s.kind==='guitar'){
   // Guitar voicings in the verse, then a clearly resolved final C chord.
   const beat=scale,voicings=[[48,52,55,60,64],[41,48,53,57,60,65],[43,47,50,55,59,67]];
   const melody=EVENTS.filter(e=>e.kind==='peter-voice');
   for(let t=s.start,k=0;t<s.end-tail-.16;t+=beat,k++){
     const pitch=melody.findLast(e=>e.time<=t+.012)?.note%12;
     const chordIndex=pitch===5?1:pitch===2||pitch===11?2:0,chord=voicings[chordIndex];
     const down=k%2===0,strings=down?chord:[...chord].reverse();
     for(const [j,n] of strings.entries()){
       const at=t+j*.025;
       add(at,n,Math.min(beat*.74,s.end-tail-at),'guitar-strum',down?.57:.32);
     }
     GUITAR_STROKES.push({time:t,down,fret:chordIndex});
   }
 }else for(let t=s.start;t<s.end-tail-.1;t+=2.0)add(t,s.tonic,Math.min(2.02,s.end-tail-t),'solo-bed',.20);
 const next=CHRISTMAS_SOLOS[i+1];
 transitionMusic(s.end,next.start,s.tonic);
}
transitionMusic(25,27,48);
// The traditional opening of Narodil se Kristus Pán (Franus hymnal,
// 1505; notes transposed to C), with increasingly wrong pitches and timing.
// Traditional melody source: https://www.pavelhokr.cz/soubory/noty/Narodil%20se%20kristus%20pan.pdf
export const HONZA_TUNE=[60,60,62,64,66,67,67,67,66,67,69,67];
const wrong=[.38,-.75,.2,1.6,-1.1,.65,2.7,-.9,1.4,-2.3,.73,-3.1];
const irregular=[.61,.29,.88,.36,.91,.44,1.38,.22,.52,.79,.34,1.47];
let honzaAt=HONZA_START;
for(const [i,n] of HONZA_TUNE.entries()){
 const d=irregular[i],amp=i===11?.48:.73;
 add(honzaAt,n+wrong[i],Math.min(d*.82,SAD_START-honzaAt-.3),'bad-voice',amp,['ah','oh','ih','eh'][i%4]);
 honzaAt+=d+(i===6?.31:.11);
}
// No other music competes with the attempted singing. The final botched
// note stops before the apology; the usual two-second sigh follows.
export function christmasCoffeeCues(){return SOFIA_COFFEES.map(e=>({...e}));}
export function christmasVocalActive(t,kind){return EVENTS.some(e=>e.kind===kind&&t>=e.time&&t<e.time+e.duration);}
export function christmasGuitarState(t){
 const s=GUITAR_STROKES.findLast(q=>q.time<=t)??GUITAR_STROKES[0];
 const u=clamp((t-s.time)/.20);
 return {stroke:(s.down?1:-1)*Math.sin(u*Math.PI),fret:s.fret,beat:s.time};
}
// Honza's two-second sigh, then an ORIGINAL 16-bar carol. The robot's
// voiced, legato melody and warm answering choir take the foreground.
// Lyrics are original and synchronized to phrases as sung-vowel subtitles.
export const CAROL_LINES=[
 "A star for every theorem,",
 "A light for every friend.",
 "When winter hides the pathway,",
 "Our questions never end.",
 "Let every proof be kindness,",
 "Let every voice belong.",
 "Together through the darkness,",
 "We find our Christmas song."
];
export function christmasLyricAt(t){
 const i=Math.floor((t-SONG_START)/4);
 return t>=SONG_START&&t<SONG_END?CAROL_LINES[i]??'':'';
}
const hymn=[
 [C,[[64,1,'ah'],[67,1,'ah'],[69,1,'eh'],[67,1,'er']]], [Am,[[64,1,'eh'],[62,1,'eh'],[60,2,'ah']]],
 [F,[[65,1,'ah'],[69,1,'ah'],[72,1,'eh'],[69,1,'er']]], [G,[[67,1,'eh'],[65,1,'eh'],[62,2,'eh']]],
 [Am,[[64,1,'eh'],[69,1,'ih'],[72,1,'ah'],[71,1,'oh']]], [Em,[[67,1,'ah'],[64,1,'eh'],[59,2,'ah']]],
 [F,[[65,1,'ah'],[67,1,'eh'],[69,1,'ah'],[72,1,'eh']]], [G,[[71,1,'eh'],[69,1,'eh'],[67,2,'ah']]],
 [C,[[72,1,'eh'],[76,1,'eh'],[79,1,'ah'],[76,1,'oh']]], [Am,[[74,1,'eh'],[72,1,'eh'],[69,2,'ih']]],
 [F,[[69,1,'eh'],[72,1,'eh'],[77,1,'oh'],[76,1,'oh']]], [G,[[74,1,'oh'],[72,1,'oh'],[71,2,'oh']]],
 [Dm,[[69,1,'oh'],[74,1,'eh'],[77,1,'ah'],[81,1,'ah']]], [G,[[79,1,'eh'],[77,1,'ah'],[74,2,'ah']]],
 [F,[[76,1,'eh'],[77,1,'ah'],[81,1,'ih'],[79,1,'eh']]], [C,[[76,.75,'ih'],[74,.75,'ah'],[72,2.5,'oh']]]
];
add(SAD_START,45,2,'solo-bed',.35);add(SAD_START,60,.85,'bell',.38);add(SAD_START+1,57,.95,'bell',.32);
transitionMusic(RESCUE_START,SONG_START,48);
for(let i=0;i<hymn.length;i++){
 const [chord,phrase]=hymn[i],t=SONG_START+i*2,energy=.62+i/16*.32;
 let at=t;
 for(const [n,d,v] of phrase){add(at,n,d*.49,'ai-voice',energy,v);at+=d*.5;}
 add(t,chord[0],2.01,'hymn-bass',.78);
 for(const [j,n] of chord.slice(1).entries())add(t+j*.09,n,1.96-j*.09,'hymn-pad',.53+(i>=8?.20:0));
 // Answering choir arrives after the opening phrase and broadens at the climax.
 if(i>=4&&(i%2===1||i>=12)){add(t,chord[3],1.9,'choir',i>=12?.65:.40,'oo');add(t+.08,chord[4],1.82,'choir',.36,'ah');}
 add(t+.02,chord[2]+12,.8,'bell',i>=8?.68:.38);
 add(t+1,chord[4]+12,.8,'bell',i>=8?.65:.35);
}
chamber(SONG_END,FIREWORKS_START,[...deck,...finale],.45,'guitar',[C,F,G,C,Am,Dm,G,C]);
chamber(FIREWORKS_START,GIFTS_END,finale,.44,'star',[C,F,G,C,Am,F,G,C]);
for(const [i,time] of FIREWORK_TIMES.entries()){
 add(time,[36,43,48,36,43,48][i%6],.86,'festive-firework',i>=FIREWORK_TIMES.length-5?1:.76);
}
chamber(PENGUIN_START,FAREWELL_START,[[72],[76],[79],[76],[74],[77],[81],[79],[76],[74],[72,2]],.43,'star',[C,F,G,C]);
chamber(FAREWELL_START,CHRISTMAS_END,[[76],[74],[72,2],[67],[72,3]],.51,'star',[F,G,C]);
EVENTS.sort((a,b)=>a.time-b.time);
export function christmasScoreBetween(from,to){return EVENTS.filter(e=>e.time>from&&e.time<=to);}
