import assert from 'node:assert/strict';
import {simulation,graphTemplate} from './eppa-launch.mjs';
import {drawResearchCampus} from './eppa-launch-cabaret.mjs';
import {createSnowfall} from './eppa-launch-snow.mjs';
import {isChristmasSeason,christmasKeyMatcher,christmasStage,createChristmas,drawChristmas,christmasScoreBetween,CHRISTMAS_END,GIFTS,GIFT_POOLS,christmasGifts,christmasActors,giftState,shouldStartChristmas as seasonalStart,christmasLyricAt,CAROL_LINES,GIVE_END,GIFTS_END,FIREWORKS_START,FIREWORK_TIMES,activeChristmasFireworks,christmasSkyClear,CHRISTMAS_SOLOS,SONG_START,SONG_END,SAD_START,RESCUE_START,PENGUIN_START,FAREWELL_START,HONZA_START,HONZA_TUNE,HAT_PASSES,christmasHatState,christmasGuitarState,christmasVocalActive,christmasFamilyState,christmasCoffeeCues,FAMILY_ARRIVAL,FAMILY_EXIT} from './eppa-launch-christmas.mjs';
// Use a fixed season for choreography tests; calendar checks cover both boundaries.
const seasonDate=new Date(2026,11,20);
const shouldStartChristmas=(world,played)=>seasonalStart(world,played,seasonDate);
for(const [month,day,expected] of [[11,17,false],[11,18,true],[11,25,true],[11,26,true],[11,27,false],[0,1,false],[6,20,false]]){
 assert.equal(isChristmasSeason(new Date(2027,month,day,12)),expected);
}
for(const spelling of ['christmas','CHRISTMAS']){
 const match=christmasKeyMatcher();let results=[...spelling].map((k,i)=>match(k,i*100));
 assert.equal(results.filter(Boolean).length,1);assert.equal(results.at(-1),true);
}
const match=christmasKeyMatcher();
assert(![...'chrism'].some((k,i)=>match(k,i*100)));assert(!match('a',3500));assert(!match('s',3600));
for(const W of [360,800,1800]){
 const snow=createSnowfall(W,645);
 assert(snow.flakes.length>92);assert(snow.bins.every(x=>x===0));assert.equal(snow.landed,0);
 const old=snow.flakes.slice(),coords=old.map(f=>[f.x,f.y]);
 snow.advanceTo(.1);
 for(let i=0;i<old.length;i++){assert(old[i].x>coords[i][0]);assert(old[i].y>coords[i][1]);assert(old[i].y-coords[i][1]<4.2);}
 snow.advanceTo(7);assert(snow.landed>0);assert(snow.bins.some(x=>x>0));
 const m=snow.deposited,b=snow.bins.slice();snow.advanceTo(12);
 assert(snow.deposited>m);assert(snow.bins.every((x,i)=>x>=b[i]));
 const w=createChristmas(W,700,645),stages=new Set(),words=new Set();
 const heavy=createSnowfall(W,645),ramp=createChristmas(W,700,645).snow;
 assert(ramp.flakes.length<heavy.flakes.length*.08,'gradual initial flakes');
 const opening=ramp.flakes.length;
 ramp.advanceTo(3);assert(ramp.flakes.length<heavy.flakes.length*.20);
 ramp.advanceTo(15);assert(ramp.flakes.length>opening*3);
 let depth=0;const finite=(...args)=>{assert(args.every(Number.isFinite));};
 const ctx=new Proxy({globalAlpha:1,save(){depth++;},restore(){assert(depth>0);depth--;},createLinearGradient(){return {addColorStop(){}};},measureText(s){return {width:String(s).length*6}},fillText(s,...p){words.add(s);finite(...p);},moveTo:finite,lineTo:finite,translate:finite,scale:finite,arc:finite,ellipse:finite,fillRect:finite,strokeRect:finite,rotate:finite,quadraticCurveTo:finite},{get(o,k){return k in o?o[k]:()=>{};}});
 const campus=simulation(W,700,82),deps={line:(a,b,c,d)=>finite(a,b,c,d),poly:p=>p.forEach(q=>finite(...q)),circle:(a,b,c)=>finite(a,b,c),text:(s,x,y,z)=>{words.add(s);finite(x,y,z);},roman:n=>String(n),graphTemplate,drawRocket:()=>{},sceneryOnly:true};
 drawResearchCampus(ctx,campus,deps);assert.equal(depth,0);assert(words.has('ROCKET WORKSHOP'));assert(words.has('Overleaf'));assert(!words.has('Sofia'));
 for(let t=0;t<CHRISTMAS_END;t+=.5){w.step(t-w.t);stages.add(christmasStage(t)[0]);drawChristmas(ctx,w);assert.equal(depth,0);}
 // Observe depth ordering directly: a back dancer is drawn before the tree's label, a front dancer after it.
 w.t=33;const order=[];const prior=ctx.fillText;ctx.fillText=(s,...p)=>{order.push(s);prior(s,...p);};drawChristmas(ctx,w);ctx.fillText=prior;
 const tree=order.indexOf('Vánoční stromeček');const people=['Sofia','Honza','DBW','Peter','Řehořek','Jarik','Petra'];assert(people.some(n=>order.indexOf(n)<tree));assert(people.some(n=>order.indexOf(n)>tree));
 assert.deepEqual([...stages],['snow','battle','arrival','carol','dance','guitar','cello','clarinet','bad-carol','sad','rescue','comet','give','gift','fireworks','penguins','farewell']);
 for(const name of ['Sofia','Honza','Jarik','Petra','Řehořek','Erdős','Euler','Gauss','Secretary','Vánoční stromeček','Jakub','Ramsey','Halpern','Läuchli','Milliken','Hales','Jewett','Hindman','PIGEONHOLE PRINCIPLE','7 > 6  ⇒  two penguins in one box'])assert(words.has(name),name);
 for(const name of ['Mum','Dad','Chris','Espresso','C!'])assert(words.has(name),name);
 for(const [name] of GIFTS)assert(words.has(name+' · HURRAH!'),name);
 words.clear();w.t=FIREWORKS_START-5;drawChristmas(ctx,w);for(const [name] of GIFTS)assert(words.has(name+' · HURRAH!'),name);
 for(const name of ['Erdős','Euler','Gauss'])assert(words.has(name));
}
const events=christmasScoreBetween(-1,CHRISTMAS_END);
for(const [kind,start,end] of [...CHRISTMAS_SOLOS.map(s=>[s.kind,s.start,s.end]),['choir',SONG_START,SONG_END],['hymn-pad',SONG_START,SONG_END]]){
 const notes=events.filter(e=>e.kind===kind&&e.time>=start&&e.time<end);assert(notes.length>=(kind==='choir'?8:12),kind);
}
assert(events.every(e=>e.time>=0&&e.time<CHRISTMAS_END&&e.duration>0));
// The opening cadence is played by the ordinary soundtrack engine;
 // the quiet handoffs deliberately allow a little acoustic decay.
 for(let t=3;t<CHRISTMAS_END;t+=.1)assert(events.some(e=>e.time<=t+.65&&e.time+e.duration>=t-.65),`musical gap at ${t}`);
assert.equal(christmasStage(SONG_START)[0],'comet');
for(const [name,pool] of GIFT_POOLS){const values=new Set(Array.from({length:100},(_,i)=>christmasGifts(i*98413+17).find(x=>x[0]===name)[1]));assert.equal(values.size,pool.length,name);}
// All distinct gift titles are chosen once per show and never change during it.
for(const W of [360,800,1800]){
 const w=createChristmas(W,700,645,71032);
 const reveals=GIFTS.map(([n])=>giftState(w,n).reveal);
 assert(new Set(reveals).size===6 && Math.max(...reveals)-Math.min(...reveals)>5);
 assert(GIFTS.every(([n])=>giftState(w,n,GIVE_END).open===0));
 assert(GIFTS.every(([n])=>giftState(w,n,FIREWORKS_START-5).revealed));
 let prior=christmasActors(w,0);
 for(let t=.02;t<=CHRISTMAS_END;t+=.02){
  const next=christmasActors(w,t);
  for(let i=0;i<next.length;i++){
    const a=prior[i],b=next[i];assert(Math.hypot(a.x-b.x,a.contactY-b.contactY)<W*.025+2,`position cut at ${t}: ${b.name}`);
  }
  prior=next;
 }
 for(let i=0;i<5;i++){const a=christmasActors(w,CHRISTMAS_END)[i];assert(Math.abs(a.x-w.home[i].x)<1e-6&&Math.abs(a.y-w.home[i].y)<1e-6);}
}
// Do not cut away at a fixed timer when a plane, banner, rescued proof
// or fireworks can still be visible. Check 96 full first-flight simulations.
let normal;
for(const W of [360,800,1800])for(let seed=1;seed<=32;seed++){
  const w=simulation(W,700,seed*98413);
  let triggered=false;
  for(let k=0;k<1200;k++){
    w.step(.05);
    if(!christmasSkyClear(w))assert(!shouldStartChristmas(w,false));
    if(shouldStartChristmas(w,false)){
      assert(w.stats.launches===1&&w.age>=w.ignition+12);
      assert(w.age<w.researchStart,'Christmas must fit before the next scene');
      assert(christmasSkyClear(w)&&w.rocket.y<=-75);
      assert(!shouldStartChristmas(w,true));
      normal=w;triggered=true;break;
    }
  }
  assert(triggered,'Every launch must reach Christmas');
}
for(const k of ['planes','shells','sparks','smoke','rings','graphs','parachutes','captions']){
  assert(!christmasSkyClear({...normal,[k]:[{}]}));
  assert(!shouldStartChristmas({...normal,[k]:[{}]},false));
}
assert.deepEqual(events.filter(e=>e.kind==='festive-firework').map(e=>e.time),FIREWORK_TIMES);
assert(FIREWORK_TIMES.length>=24);
const finale=createChristmas(800,700,645,17);
assert(GIFTS.every(([name])=>giftState(finale,name,FIREWORKS_START).revealed));
assert.equal(activeChristmasFireworks(finale,FIREWORKS_START-.01).length,0);
assert.equal(activeChristmasFireworks(finale,GIFTS_END).length,0);
assert.equal(activeChristmasFireworks(finale,CHRISTMAS_END).length,0);
assert(christmasActors(finale,FIREWORKS_START+4).every(a=>a.pose==='cheer'));
assert(activeChristmasFireworks(finale,FIREWORKS_START+11).length>=5);
assert(!shouldStartChristmas({...normal,preview:'launch'},false));assert(!shouldStartChristmas({...normal,volume:4},false));
for(const [i,s] of CHRISTMAS_SOLOS.slice(0,4).entries()){
 const notes=events.filter(e=>e.time>=s.start&&e.time<s.end);
 assert(notes.every(e=>e.kind===s.kind||e.kind==='solo-bed'||s.kind==='guitar'&&['peter-voice','guitar-strum'].includes(e.kind)||s.kind==='cello'&&['sofia-mum','sofia-dad','sofia-chris','espresso-beep','espresso-pour'].includes(e.kind)));
 const lead=notes.filter(e=>e.kind===s.kind);
 assert(lead.at(-1).time+lead.at(-1).duration<s.end);
 assert(lead.at(-1).duration>lead.at(-2).duration);
 assert(lead.at(-1).amp<lead.at(-2).amp);
 assert.equal(lead.at(-1).note%12,s.tonic%12);
 assert(s.join<CHRISTMAS_SOLOS[i+1].depart,'musicians alternate, never leave together');
}
for(const W of [360,800,1800]){
 const w=createChristmas(W,700,645),sz=Math.min(1.45,W/430);
 for(const s of CHRISTMAS_SOLOS.slice(0,4)){
   const a=christmasActors(w,s.join+.05)[s.i];
   assert.equal(a.pose,'cheer');
   assert(Math.abs(a.x-W/2)<=Math.min(W*.28,140*sz)+1e-6);
 }
 for(let t=SONG_START;t<SONG_END;t+=.1){
   const actors=christmasActors(w,t),robot=actors[4];
   assert(actors.every(a=>a.i===4||robot.x-a.x>40*sz),'soloist must be spatially distinct from all dancers');
 }
 const honza=christmasActors(w,SAD_START+.2)[1];
 for(const solo of CHRISTMAS_SOLOS.slice(0,4)){
   const a=christmasActors(w,solo.start+.1)[solo.i];
   assert(Math.abs(a.x-honza.x)<1e-6&&Math.abs(a.contactY-honza.contactY)<1e-6,'Honza uses the same performer station');
 }
 assert.equal(christmasStage(PENGUIN_START)[0],'penguins');
 assert.equal(christmasStage(FAREWELL_START)[0],'farewell');
 assert.equal(activeChristmasFireworks(w,PENGUIN_START).length,0);
 const d=christmasActors(w,SONG_END+4).find(a=>a.name==='DBW');
 assert(d.contactY>w.ground+7*sz,'DBW stands in front of table');
}
// The exact same hat moves continuously from head to head, with a toss
// and catch between solos, including the rescue and the return to Santa.
for(const W of [360,800,1800]){
 const w=createChristmas(W,700,645);
 assert.equal(christmasHatState(w,18.99),null);
 assert.equal(christmasHatState(w,27).holder,5);
 for(const p of HAT_PASSES){
   const before=christmasHatState(w,p.start-1e-5),begin=christmasHatState(w,p.start),middle=christmasHatState(w,(p.start+p.end)/2),end=christmasHatState(w,p.end-1e-5),after=christmasHatState(w,p.end);
   assert.equal(before.holder,p.from);assert.equal(begin.holder,null);assert.equal(middle.holder,null);assert.equal(after.holder,p.to);
   assert(Math.hypot(begin.x-before.x,begin.y-before.y)<.02);
   assert(Math.hypot(end.x-after.x,end.y-after.y)<.02);
   assert(middle.y<(begin.y+after.y)/2-30);
   assert.equal(christmasActors(w,p.start)[p.from].pose,'catch');
   assert.equal(christmasActors(w,p.end)[p.to].pose,'catch');
 }
 for(const s of CHRISTMAS_SOLOS)assert.equal(christmasHatState(w,s.start+.1).holder,s.i);
 const bad=christmasActors(w,HONZA_START+3);
 assert(bad.filter(a=>a.i!==1).every(a=>a.distressed&&a.pose==='ears'));
 assert(!bad[1].distressed);
 assert(christmasActors(w,HONZA_START+.2)[1].speaking);
 assert(christmasActors(w,SAD_START+.2)[1].sad);
 assert(christmasActors(w,48.2)[3].speaking);
 assert.equal(christmasActors(w,48.2)[3].pose,'guitar');
}
const badNotes=events.filter(e=>e.kind==='bad-voice');
assert.equal(badNotes.length,HONZA_TUNE.length);
assert(badNotes.every((e,i)=>e.note!==HONZA_TUNE[i]&&e.time>=HONZA_START&&e.time+e.duration<SAD_START));
assert(new Set(badNotes.map(e=>e.duration)).size>=8);
assert(events.filter(e=>e.time>=HONZA_START&&e.time<SAD_START).every(e=>e.kind==='bad-voice'));
assert(christmasVocalActive(HONZA_START+.2,'bad-voice'));
assert(!christmasVocalActive(SAD_START,'bad-voice'));
const peter=CHRISTMAS_SOLOS[1],lead=events.filter(e=>e.kind==='guitar'&&e.time>=peter.start&&e.time<peter.end);
const peterVoice=events.filter(e=>e.kind==='peter-voice');
assert.equal(lead.length,peterVoice.length);
assert(lead.every((e,i)=>e.note===peterVoice[i].note+12&&e.time===peterVoice[i].time));
assert(events.filter(e=>e.kind==='guitar-strum').length>40);
assert(christmasGuitarState(48+.1).stroke>.9);
assert(new Set(Array.from({length:100},(_,i)=>christmasGuitarState(48+i*.1).fret)).size>=3);
// The family arrives and leaves continuously, each member sings his/her
// own part; the machine plays pitched beeps and makes precisely one
// espresso on each new arrival on the tonic (not every repeated C).
const sofia=CHRISTMAS_SOLOS[2],melody=events.filter(e=>e.kind==='cello'),coffees=christmasCoffeeCues();
const returns=melody.filter((e,i)=>e.note%12===sofia.tonic%12&&(i===0||melody[i-1].note%12!==e.note%12));
assert.deepEqual(coffees.map(e=>e.time),returns.map(e=>e.time));
assert.equal(coffees.length,2);
assert.deepEqual(events.filter(e=>e.kind==='espresso-pour').map(e=>[e.time,e.note,e.duration]),coffees.map(e=>[e.time,e.note,e.duration]));
for(const kind of ['sofia-mum','sofia-dad','sofia-chris']){
 const part=events.filter(e=>e.kind===kind);
 assert.equal(part.length,melody.length);
 assert(part.every((e,i)=>e.time===melody[i].time&&e.duration===melody[i].duration&&e.note>=41&&e.note<=84));
}
for(const beep of events.filter(e=>e.kind==='espresso-beep')){
 const current=melody.findLast(e=>e.time<=beep.time);
 assert.equal(beep.note%12,current.note%12);
 assert(beep.time>=sofia.start&&beep.time+beep.duration<sofia.end);
}
for(const W of [360,800,1800]){
 const w=createChristmas(W,700,645);
 assert.equal(christmasFamilyState(w,FAMILY_ARRIVAL-.01),null);
 assert.equal(christmasFamilyState(w,FAMILY_EXIT),null);
 const entrance=christmasFamilyState(w,FAMILY_ARRIVAL),onstage=christmasFamilyState(w,sofia.start+.1);
 assert(entrance.singers.every(a=>a.x<0)&&onstage.singers.every(a=>a.x>0&&a.x<W&&a.speaking));
 assert(onstage.machine.visible&&onstage.machine.x>0&&onstage.machine.x<W);
 assert.equal(onstage.machine.cups.length,0);
 for(let i=0;i<coffees.length;i++){
   const cue=coffees[i];
   const before=christmasFamilyState(w,cue.time-.001).machine,begin=christmasFamilyState(w,cue.time).machine,mid=christmasFamilyState(w,cue.time+cue.duration/2).machine,after=christmasFamilyState(w,cue.time+cue.duration+.01).machine;
   assert.equal(before.cups.length,i);assert.equal(begin.cups.length,i+1);assert(begin.beeping&&begin.brewing);
   assert.equal(begin.cups[i].fill,0);assert(mid.cups[i].fill>0&&mid.cups[i].fill<1);
   assert.equal(after.brewing,null);assert(after.cups.every(c=>c.fill===1));
 }
 let prev=entrance;
 for(let t=FAMILY_ARRIVAL+.02;t<FAMILY_EXIT;t+=.02){
   const next=christmasFamilyState(w,t);
   assert(next.singers.every((a,i)=>Math.abs(a.x-prev.singers[i].x)<W*.025+2));
   assert(Math.abs(next.machine.x-prev.machine.x)<W*.025+2);
   prev=next;
 }
 assert(prev.singers.every(a=>a.x<0));
}
assert(CAROL_LINES.every((line,i)=>christmasLyricAt(SONG_START+i*4+.1)===line));
const first=createChristmas(360,700,645,1);const before=JSON.stringify(first.gifts);first.step(SONG_END+1);assert.equal(JSON.stringify(first.gifts),before);

console.log('Christmas secret keyboard trigger, dense drifting precipitation with physical landings, all musical scenes, gift recipients and complete choreography verified.');
