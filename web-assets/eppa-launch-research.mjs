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
// Fictional banana interludes. Keep timing deterministic across frame rates;
// reserve the entire scene, including the return to ordinary work.
export const BANANA_REACTIONS=[
 "Ingenious! But how on earth?",
 "The proof fell into place.",
 "A beautiful application of gravity.",
 "We forgot to assume friction.",
 "I see the QED. Where is the proof?",
 "The floor is a powerful lemma.",
 "So THAT is a sharp bound!",
 "Can we cite the banana?",
 "The diagram commutes. He didn't.",
 "I understood the landing, not the proof.",
 "This is not in the referee's report.",
 "A breakthrough in both senses.",
 "Apparently it follows by descent.",
 "Even the counterexample is impressed.",
 "Add a footnote. Possibly a headnote.",
 "Proof by induction? No, by impact."
];
export const BANANA_THEOREMS=[
 {id:"banana-eppa",title:"Finite graph EPPA",lines:["∀ G finite ∃ H finite: G ≤ᵢ H", "∀ p ∈ PAut(G) ∃ g ∈ Aut(H)", "g ↾ dom(p) = p"]},
 {id:"banana-ramsey",title:"Finite Ramsey theorem",lines:["∀ r,k ≥ 1 ∃ N", "∀ χ:[N]² → [r] ∃ X ∈ [N]ᵏ", "χ ↾ [X]² is constant"]},
 {id:"banana-coherent",title:"Coherent extension",lines:["∀ G finite ∃ H finite: G ≤ᵢ H", "p ↦ p̂ ⊇ p, p̂ ∈ Aut(H)", "q̂ ∘ p̂ = (q ∘ p)̂  (coh.)"]}
];
const lerp=(a,b,f)=>a+(b-a)*clamp(f);
export function bananaSceneAt(plan,age){
 const e=plan.banana;
 if(!e||age<e.begin||age>=e.end)return null;
 return {...e,s:age-e.begin,blend:smooth((age-e.begin)/3)*smooth((e.end-age)/4)};
}
export function bananaStage(plan,age,W){
 const e=bananaSceneAt(plan,age);
 if(!e)return null;
 const s=e.s, row=[.31,.45,.59,.73,.89].map(q=>q*W);
 if(e.kind==="butterflies"){
   const enter=smooth(s/5),leave=smooth((s-12)/7);
   const x=lerp(W+42,W*.78,enter*(1-leave));
   const butterflies=[];
   for(let i=0;i<5;i++){
     const birth=6+i*.60,life=s-birth;
     if(life<0||s>=30)continue;
     const f=smooth(life/3.5),exit=smooth((s-23-i*.35)/5.5);
     const angle=i*2*Math.PI/5+life*.35;
     const px=lerp(W*.78-16,W*.52+W*.23*Math.cos(angle)+W*.025*Math.sin(life*2+i),f);
     const py=lerp(.94,.42+.14*Math.sin(angle)+.035*Math.sin(life*3+i),f);
     butterflies.push({i,x:lerp(px,i%2?W+34:-34,exit),height:lerp(py,.18,exit),flap:Math.cos(life*14+i),exit});
   }
   const pairs=[];
   for(let i=0;i<butterflies.length;i++)for(let j=i+1;j<butterflies.length;j++){
     const a=butterflies[i],b=butterflies[j];if(a.exit>.85||b.exit>.85)continue;
     const dx=(a.x-b.x)/W,dy=a.height-b.height,d=Math.hypot(dx,dy);
     // Symmetric proximity R; directed following S is deliberately not symmetric.
     if(d<.31&&s>=9)pairs.push({a:a.i,b:b.i,relation:"R"});
     if(s>=14&&s<23&&(b.i-a.i===1||a.i===0&&b.i===4)){
       const reverse=Math.floor((s-14)/3)%2===1;
       pairs.push({a:reverse?b.i:a.i,b:reverse?a.i:b.i,relation:"S"});
     }
   }
   return {...e,host:{x,walking:s<5||s>=12&&s<19,pose:s>=5&&s<12?"cheer":"stand",facing:s>=12?1:-1},butterflies,pairs};
 }
 const size=Math.max(.73,Math.min(1.03,W/600)),offset=Math.min(20,W*.042);
 const meals=[3,2,1,0].map((person,k)=>{
   const give=4+2*k,throwAt=give+2.35,peelX=person===e.source?(row[e.victim]+row[person])/2:row[person]-offset*.9;
   return {person,give,throwAt,peelX,hasFruit:s>=give&&s<throwAt,throwing:s>=throwAt&&s<throwAt+.75,landed:s>=throwAt+.75&&s<31};
 });
 const target=meals.find(m=>m.person===e.source).peelX;
 const handX=k=>row[3-k]+offset;
 let hostX=W+43,walking=true;
 if(s<4)hostX=lerp(W+43,handX(0),smooth(s/4));
 else if(s<12){const k=Math.min(3,Math.floor((s-4)/2)),f=(s-4-2*k)/2;hostX=lerp(handX(k),handX(Math.min(k+1,3)),smooth((f-.28)/.72));walking=k<3&&f>.28;}
 else hostX=lerp(handX(3),-48,smooth((s-12)/4));
 const actors=row.map((x,i)=>{
   let walking=false,pose="stand",facing=i===e.victim?(target<x?-1:1):-1,tilt=0,lift=0,impact=false;
   const meal=meals.find(m=>m.person===i);
   if(meal?.hasFruit){pose=s<meal.give+.38?"lecture":"eat";facing=1;}
   if(meal?.throwing){pose="lecture";facing=meal.peelX<x?-1:1;}
   if(i===e.victim){
     const dir=target<x?-1:1;
     const toBoard=W*.18+Math.min(114,W*.23)*.55;
     if(s>=14&&s<16){x=lerp(x,target,smooth((s-14)/2));walking=true;pose="run";facing=dir;}
     else if(s>=16&&s<18.3){
       const f=clamp((s-16)/1.15),rise=smooth((s-17.35)/.95);
       x=target+dir*13*size*f;tilt=-dir*Math.PI/2*smooth(f)*(1-rise);lift=12*size*Math.sin(Math.PI*f);
       pose=rise>.5?"run":"cheer";facing=dir;impact=s>=17.12&&s<17.75;
     }else if(s>=18.3){
       x=lerp(target+dir*13*size,toBoard,smooth((s-18.3)/2));facing=-1;
       walking=s<20.3;pose=s<20.3?"run":s<25.5?"work":"cheer";
     }
   }else if(s>=17.1){pose=s<20.3?"avoid":s<25.5?"think":"cheer";facing=-1;}
   return {x,walking,pose,facing,tilt,lift,impact};
 });
 return {...e,host:{x:hostX,walking:s<16&&walking,pose:"stand",facing:-1},meals,actors,target};
}

// Eva's architectural visit is a one-off story within a research cycle.
export const EVA_SPAN=36,EVA_SLIDE_SPAN=38;
export function scheduleEva(plan,style="classical",kind="architecture"){
 const begin=Math.max(plan.start+4,plan.banana?plan.banana.end+2:0);
 const end=begin+(kind==="slide"?EVA_SLIDE_SPAN:EVA_SPAN);
 if(end>plan.end-5)throw new RangeError("No room for Eva's architectural visit");
 plan.eva={begin,end,style,kind};
 // Keep this guest's construction separate from the other campus theatre.
 // Other papers keep their usual shuffled cameos and deliveries.
 const overlaps=e=>e.begin<end+1&&e.end>begin-1;
 plan.antics=plan.antics.filter(e=>!overlaps(e));
 if(plan.visitor.name&&overlaps(plan.visitor)){
   const span=plan.visitor.end-plan.visitor.begin;
   let b=end+2;
   for(const e of plan.antics)if(b<e.end+1&&b+span>e.begin-1)b=e.end+2;
   plan.visitor=b+span<=plan.end-1?{...plan.visitor,begin:b,end:b+span}:{...plan.visitor,name:null};
 }
 // Serve the same refreshments afterwards, with their original recipients.
 const from=end+1,space=(plan.end-from-6.5)/Math.max(1,plan.deliveries.length-1);
 plan.deliveries.forEach((d,i)=>Object.assign(d,{begin:from+i*space,arrival:from+i*space+2.4,end:from+i*space+6.5}));
 return plan.eva;
}
// The snow falls continuously before the first snowball is possible. The
// whole comic interlude is reserved as one guest scene, just like Eva.
export const SNOW_SPAN=38;
export function scheduleSnow(plan){
 const begin=Math.max(plan.start+5,plan.banana?plan.banana.end+2:0),end=begin+SNOW_SPAN;
 if(end>plan.end-8)return false;
 plan.snow={begin,end};
 const overlaps=e=>e.begin<end+1&&e.end>begin-1;
 plan.antics=plan.antics.filter(e=>!overlaps(e));
 if(plan.visitor.name&&overlaps(plan.visitor)){
   const span=plan.visitor.end-plan.visitor.begin;let b=end+2;
   for(const e of plan.antics)if(b<e.end+1&&b+span>e.begin-1)b=e.end+2;
   plan.visitor=b+span<=plan.end-1?{...plan.visitor,begin:b,end:b+span}:{...plan.visitor,name:null};
 }
 const from=end+1,space=(plan.end-from-6.5)/Math.max(1,plan.deliveries.length-1);
 plan.deliveries.forEach((d,i)=>Object.assign(d,{begin:from+i*space,arrival:from+i*space+2.4,end:from+i*space+6.5}));
 return true;
}
export function snowSceneAt(plan,age,W,ground=645){
 const e=plan.snow;if(!e||age<e.begin||age>=e.end)return null;
 const s=age-e.begin,blend=smooth(s/2)*smooth((e.end-age)/2);
 const settled=smooth((s-4)/8)*(1-smooth((s-34)/4));
 const stage=s<4?"delight":s<7?"settling":s<22?"battle":s<27?"officer":s<31?"arrest":s<36?"escort":"return";
 const message={delight:"Sofia: Snow! SNOW!",settling:"The first snow settles. Sofia is already making a snowball.",battle:"Sofia starts an epic snowball battle!",officer:"Uh-oh. The campus snowball police are coming!",arrest:"Officer: You’re under arrest for excessive winter enthusiasm!",escort:"Sofia is escorted away. The snowball battle is adjourned!",return:"A fictional winter comedy. Back to mathematics."}[stage];
 const base=ground-12,positions=[.19,.52,.67,.80,.93];
 const actors=positions.map((q,i)=>{
   let x=W*q,pose="stand",walk=0,facing=i===0?1:-1,happy=true,jump=0;
   if(s<7){pose=i===0?"cheer":"stars";jump=i===0?Math.abs(Math.sin(s*8))*8:0;}
   else if(s<22){const f=(s-7)*1.25+i*.91;x+=Math.sin(f*.75)*Math.min(18,W*.04);pose=Math.cos(f*2)>.15?"snowthrow":"avoid";walk=.8;jump=pose==="avoid"?3:0;}
   else if(i===0){pose=s<27?"avoid":s<31?"stand":s<36?"run":"stand";happy=s<27;walk=s>=31&&s<36?1.3:0;if(s>=31){x=lerp(W*positions[0],-35,smooth((s-31)/5));facing=-1;}}
   else pose=s<27?"think":"stand";
   return {x,y:base-jump,pose,walk,facing,happy};
 });
 // The officer enters from the opposite pavement, holds up a badge,
 // then walks beside Sofia. No real police incident is depicted.
 let officer=null;
 if(s>=22&&s<36){
   const target=W*positions[0]+Math.min(39,W*.115),x=s<27?lerp(W+38,target,smooth((s-22)/5)):s<31?target:lerp(target,-35+Math.min(37,W*.10),smooth((s-31)/5));
   officer={x,y:base,pose:s<27||s>=31?"run":"lecture",walk:s<27||s>=31?1.5:0,facing:-1};
 }
 // Each projectile has a start, destination and an actual parabolic path.
 // Multiple mathematicians throw back; snowballs disappear in a powder puff.
 const balls=[];
 for(let k=0;k<23;k++){
   const at=7.1+k*.62,u=(s-at)/.68;if(u<0||u>1.24)continue;
   const from=k%3===0?0:1+k%4,to=from===0?1+k%4:0;
   const ax=W*positions[from],bx=W*positions[to],x=lerp(ax,bx,Math.min(1,u));
   const y=base-34-4*58*Math.min(1,u)*(1-Math.min(1,u));
   balls.push({x,y,u,from,to});
 }
 return {...e,s,blend,settled,stage,message,actors,officer,balls};
}
export function evaRenovationProgress(plan,age){
 return plan.eva&&plan.eva.kind!=="slide"?smooth((age-plan.eva.begin-15)/12):0;
}
// A second, independently scheduled architectural visit builds a permanent
// playground without obstructing the rocket bay or changing launch physics.
export function evaSlideProgress(plan,age){
 return plan.eva?.kind==="slide"?smooth((age-plan.eva.begin-7)/8):0;
}
export function evaSlideLayout(W,ground){
 const x=W*.56,span=Math.min(300,W*.41),top=ground-Math.min(133,Math.max(92,W*.275)),bottom=ground-10;
 const point=u=>({x:x-span*u,y:top+(bottom-top)*(.5-.5*Math.cos(Math.PI*u))});
 return {x,span,top,bottom,point,ladder:x+Math.min(23,W*.055)};
}
export function evaSlideActor(scene,i,W,ground){
 if(scene?.kind!=="slide"||scene.s<13)return null;
 const l=evaSlideLayout(W,ground),t=scene.s-15-i*3.4,base=ground-12;
 const wait=W*(.57+i*.067),done=W*(.065+i*.09),q=smooth((scene.s-13)/2);
 if(scene.s<15)return {x:lerp(W*[.07,.15,.23,.31,.39][i],wait,q),y:base,pose:"run",walk:1.6,facing:1};
 if(t<0)return {x:wait,y:base,pose:"cheer",walk:0,facing:-1};
 if(t<.85){
   const f=t/.85,climb=lerp(wait,l.ladder,smooth(f/.28));
   return {x:lerp(climb,l.x,smooth((f-.78)/.22)),y:lerp(base,l.top+3,smooth((f-.23)/.55)),pose:"run",walk:1.8,facing:-1};
 }
 if(t<2.8){
   // Accelerate gently down the S-shaped track. Feet are forward and the
   // same path is used by the painted slide and the moving toboggan.
   const f=clamp((t-.85)/1.95),u=f*f*(3-2*f),p=l.point(u);
   return {x:p.x,y:p.y,pose:"toboggan",riding:true,walk:0,facing:-1,u};
 }
 if(t<3.4){const f=smooth((t-2.8)/.6);return {x:lerp(l.point(1).x,done,f),y:base,pose:"run",walk:1.6,facing:done<l.point(1).x?-1:1};}
 return {x:done,y:base,pose:"cheer",walk:0,facing:1};
}
export function evaSceneAt(plan,age,W){
 const e=plan.eva;
 if(!e||age<e.begin||age>=e.end)return null;
 const s=age-e.begin,shop=W*.76,shopW=Math.min(146,W*.29);
 if(e.kind==="slide"){
   const stage=s<4?"arrival":s<7?"design":s<15?"construction":s<33?"rides":"departure";
   const l=evaSlideLayout(W,0),stop=W*.925,edge=W+46;
   const workX=l.ladder+Math.min(25,W*.064),x=stage==="construction"?lerp(stop,workX,smooth((s-7)/2)*smooth((15-s)/2)):lerp(edge,stop,smooth(s/4)*smooth((38-s)/5));
   const rider=stage==="rides"?Math.min(4,Math.floor((s-15)/3.4)):null;
   const message=stage==="arrival"?"Eva returns with another architectural idea.":stage==="design"?"Eva: Every mathematics institute needs a toboggan!":stage==="construction"?"Eva builds a curving slide with a beautiful geometric support structure.":stage==="rides"?(s>=32?"Everyone has had a turn. Mathematics has never been this much fun!":NAMES[rider]+" takes a joyful ride down Eva’s toboggan!"):"The toboggan stays at the mathematical rocket campus.";
   return {...e,s,stage,x,rider,walking:stage==="arrival"||stage==="departure"||stage==="construction",pose:stage==="design"?"lecture":stage==="construction"?"work":stage==="rides"?"cheer":"stand",facing:-1,progress:evaSlideProgress(plan,age),message,blend:smooth(s/4)*smooth((38-s)/4)};
 }

 const stop=shop-shopW*.5-Math.min(33,W*.075),edge=W+46;
 const build=s>=15&&s<27,arrival=smooth(s/5),departure=smooth((s-32)/4);
 const workX=stop+Math.min(20,W*.047)*Math.sin((s-15)*1.3)*smooth((s-15)/2)*smooth((27-s)/2);
 const x=lerp(edge,build?workX:stop,arrival*(1-departure));
 const stage=s<5?"arrival":s<10?"inspection":s<15?"design":s<27?"construction":s<32?"reveal":"departure";
 const modern=e.style==="modern";
 const message=stage==="arrival"?"Eva arrives to inspect the rocket workshop."
   :stage==="inspection"?"Eva: Excellent mathematics. But this workshop needs architectural improvement!"
   :stage==="design"?(modern?"Eva: Glass, exposed structure and a roof inspired by geometry!":"Eva: A mathematical rocket palace — with symmetry, light and space!")
   :stage==="construction"?(modern?"Eva assembles the new glass and steel rocket institute.":"Eva rebuilds the workshop, one beautiful geometric detail at a time.")
   :stage==="reveal"?(modern?"Eva: Modern architecture, open mathematics. Ready for liftoff!":"Eva: Now THAT is a mathematics rocket palace!")
   :(modern?"The modern institute stays. The rockets keep flying.":"The palace stays. The rockets keep flying.");
 return {...e,s,stage,x,walking:s<5||s>=32||build,pose:stage==="inspection"?"think":stage==="design"?"lecture":build?"work":stage==="reveal"?"cheer":"stand",
   facing:s<5?-1:1,progress:evaRenovationProgress(plan,age),message,blend:smooth(s/4)*smooth((36-s)/4)};
}
// Seven life-sized mathematical penguins, six boxes. The shared timeline is
// used in the normal campus and in the Christmas finale.
export const PENGUIN_SPAN=40;
export const PENGUIN_NAMES=Object.freeze(["Ramsey","Halpern","Läuchli","Milliken","Hales","Jewett","Hindman"]);
// Every possible unordered pair has its own mathematical material, in both
// enthusiastic and indignant versions. These are fictional penguin jokes.
const PENGUIN_JOKES={
 "0:1":[["A homogeneous pair in a product of trees!","Two colours? Let's agree on one scarf."],["No! My monochromatic clique needs elbow room!","A product of trees is NOT a double bedroom!"]],
 "0:2":[["Let's choose one colour and a common branch!","A Ramsey pair on your favourite strong subtree!"],["Colour the other holes, not mine!","I asked for a monochromatic set, not a bunkmate!"]],
 "0:3":[["We can find a homogeneous subtree together!","Our two-penguin subtree is already monochromatic!"],["My subtree must be strong, not overcrowded!","No! One branch per penguin!"]],
 "0:4":[["A monochromatic line of two penguins!","We'll colour the wildcard to match our scarves."],["No wildcard may substitute for my personal space!","A Ramsey number is not a room number!"]],
 "0:5":[["Let's put a monochromatic word on our door!","We'll make a line with only one colour."],["Don't substitute yourself into my variable word!","My homogeneous set has strictly one occupant!"]],
 "0:6":[["Our finite sums are beautifully monochromatic!","One plus one: the smallest happy finite-sums set!"],["Finite sums are fine; summing roommates is not!","My clique is full at one! No more summands!"]],
 "1:2":[["Of course! Halpern–Läuchli share a theorem AND a box!","Our product of trees finally has a shared root!"],["We share a theorem, not a wardrobe!","Our theorem has two trees, not one tiny bed!"]],
 "1:3":[["Let's take a strong subtree and split the rent!","A level product with two little penguins!"],["No! You cannot fuse away my personal space!","The level is already full! Find another subtree!"]],
 "1:4":[["A line in a tree product! Come on in!","You bring the wildcard, I'll bring the branches."],["No substitutions at THIS level of my tree!","My branches aren't variables in your word!"]],
 "1:5":[["Your variable word can live on my tree!","Let's choose a monochromatic level together!"],["Please stop substituting penguins for tree nodes!","A tree product is not a combinatorial dormitory!"]],
 "1:6":[["A level product AND a finite sum? Splendid!","Add one more penguin to this homogeneous level."],["No sums across levels in MY box!","Your IP-set can be infinite somewhere else!"]],
 "2:3":[["Two strong-subtree fans: an excellent match!","Let's fuse our little trees into one cozy box."],["No fusion! My subtree is private!","Strong subtrees must preserve my pillow!"]],
 "2:4":[["A wildcard on a branch! That's our new theorem!","Join me for a monochromatic tree-word!"],["Your wildcard can't replace the door lock!","Please find a different branch for your line!"]],
 "2:5":[["Bring your variable word up my tree!","Our theorem needs equal levels AND warm toes."],["My strong subtree is not a substitution alphabet!","No variable penguin on my chosen branch!"]],
 "2:6":[["Add our two trees and call it a finite-sums forest!","A common level for your sums? Come in!"],["No infinite IP-set of roommates, thank you!","Finite sums do NOT commute with my branches!"]],
 "3:4":[["A monochromatic line through my strong subtree!","Let's code our box as a variable word."],["Your line is cutting through my strong subtree!","My levels are fixed. No wildcards in my bedroom!"]],
 "3:5":[["I'll supply the tree, you supply the word!","A tree of variable words sounds cozy!"],["No substitution without preserving my levels!","Your variable word is too long for my tree!"]],
 "3:6":[["We can share a strong subtree of finite sums!","Two penguins, one elegant block sequence!"],["My subtree cannot absorb your entire IP-set!","No! You are not an allowable block extension!"]],
 "4:5":[["Hales–Jewett: one theorem, one box, two authors!","Let's leave the wildcard free for both of us!"],["We already share a theorem! Must we share a pillow?","Our word has two names but only ONE variable slot!"]],
 "4:6":[["A line made of finite sums! A perfect flatmate!","Come in! We'll add words instead of rent."],["Do NOT sum all the wildcards in my word!","Your IP-set of suitcases will never fit!"]],
 "5:6":[["Let's concatenate words and add numbers!","A finite sum of two penguins makes a lovely line!"],["An IP-set of roommates? Absolutely not!","No finite-sums theorem for my cupboard, please!"]]
};
export function createPenguinDebate(seed=0){
 // Avalanche nearby seeds before drawing permutations.
 let state=(seed^0x9e3779b9)>>>0;
 state=Math.imul(state^(state>>>16),0x21f0aaad);
 state=Math.imul(state^(state>>>15),0x735a2d97);
 state=(state^(state>>>15))>>>0||1;
 const rand=()=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)/4294967296;};
 const pick=pool=>pool[Math.floor(rand()*pool.length)];
 const order=PENGUIN_NAMES.map((_,i)=>i);
 for(let i=order.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]];}
 const remaining=order[6],candidates=order.slice(0,6);
 for(let i=candidates.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[candidates[i],candidates[j]]=[candidates[j],candidates[i]];}
 const [first,roommate,object1,object2]=candidates;
 const volunteers=[first,roommate],objectors=[object1,object2];
 const joke=(speaker,stance)=>{
   const key=[speaker,remaining].sort((a,b)=>a-b).join(":");
   return {speaker,target:remaining,stance,text:pick(PENGUIN_JOKES[key][stance==="welcome"?0:1])};
 };
 const turns=[joke(first,"welcome"),joke(object1,"object"),joke(object2,"object"),joke(roommate,"welcome")];
 if(rand()<.5)[turns[1],turns[2]]=[turns[2],turns[1]];
 return {order,remaining,roommate,volunteers,objectors,turns};
}
const DEFAULT_PENGUIN_CAST=createPenguinDebate(0);
export function penguinStage(s,cast=DEFAULT_PENGUIN_CAST){
 const name=i=>PENGUIN_NAMES[i];
 if(s<7)return {stage:"arrival",message:"Jakub arrives with seven mathematical penguins!"};
 if(s<10)return {stage:"count",message:"Jakub: Seven penguins, only six boxes. Can everyone have their own?"};
 if(s<17)return {stage:"choose",message:"One penguin per box… until every box is occupied."};
 if(s<29){
   const turn=cast.turns[Math.min(3,Math.floor((s-17)/3))];
   return {stage:"debate",turn,message:name(turn.speaker)+" to "+name(turn.target)+": "+turn.text};
 }
 if(s<32)return {stage:"squeeze",message:name(cast.remaining)+": Thank you, "+name(cast.roommate)+"! We have a proof!"};
 if(s<35)return {stage:"proof",message:"7 > 6: "+name(cast.remaining)+" and "+name(cast.roommate)+" share a box. Q.E.D.!"};
 return {stage:"departure",message:"Jakub and his mathematical penguins waddle away. Q.E.D.!"};
}
export function penguinSceneAt(plan,age){
 const e=plan.penguins;
 if(!e||age<e.begin||age>=e.end)return null;
 const s=age-e.begin;
 return {...e,s,...penguinStage(s,e.cast),blend:smooth(s/3)*smooth((e.end-age)/3)};
}
// A deliberately fictional performance, not a proof or a claim that AI
// can never solve the conjecture. The mathematical obstruction is uniformity.
export const BALKO_SPAN=40;
export const BALKO_TITLE="Balko, Erdős & Szekeres · The unhappy Happy Ending";
export const BALKO_ACT=[
 {at:0,stage:"arrival",speaker:"Martin Balko",heading:"Three guests, one very stubborn conjecture",lines:["Martin: I brought Erdős, Szekeres and Becherovka.","Řehoř: I suppose you want another theorem?"]},
 {at:5,stage:"conjecture",speaker:"Paul Erdős",heading:"Erdős · The exact exponential target",lines:["Every 2^(k−2)+1 points in general position","should contain k points in convex position."]},
 {at:11,stage:"geometry",speaker:"George Szekeres",heading:"Szekeres · Not just a set of k points",lines:["Choose the vertices of a convex k-gon.","The geometry matters: no chosen point inside the hull."]},
 {at:17,stage:"lower",speaker:"Martin Balko",heading:"Balko · The lower bound is sharp if the conjecture holds",lines:["There are 2^(k−2) points with no convex k-gon.","A proof must close the gap at exactly one more point."]},
 {at:23,stage:"objection",speaker:"Řehoř",heading:"Řehoř · The computational solution",lines:["I checked small k! Shall I write Q.E.D.?","Erdős: What about every remaining k?"]},
 {at:28,stage:"trap",speaker:"Martin Balko",heading:"Balko & Szekeres · Beware the tempting shortcut",lines:["Even the stronger ordered-hypergraph analogue fails.","Finite checks and plausible analogies are not a proof."]},
 {at:34,stage:"finale",speaker:"trio",heading:"Trio · All k! Exact bound! Real geometry!",lines:["The three bow. The conjecture is still open.","Řehoř: This is NOT a happy ending."]}
];
export function balkoSceneAt(plan,age){
 const e=plan.balko;
 if(!e||age<e.begin||age>=e.end)return null;
 const s=age-e.begin;
 let part=0;while(part+1<BALKO_ACT.length&&s>=BALKO_ACT[part+1].at)part++;
 return {...e,...BALKO_ACT[part],s,part,blend:smooth(s/1.5)*smooth((e.end-age)/1.5),title:BALKO_TITLE};
}
export function scheduleBalko(plan){
 if(plan.eva||plan.snow||plan.penguins||plan.visitor.opera)return false;
 const begin=Math.max(plan.start+4,plan.banana?plan.banana.end+2:0),end=begin+BALKO_SPAN;
 if(end>plan.end-18)return false;
 plan.balko={begin,end};
 const overlaps=e=>e.begin<end+1&&e.end>begin-1;
 // Keep the normal sketches if a quiet slot is available; never overlap.
 const displaced=plan.antics.filter(overlaps);
 plan.antics=plan.antics.filter(e=>!overlaps(e));
 let cursor=end+2;
 for(const e of displaced){
   const span=e.end-e.begin;
   while(plan.antics.some(q=>cursor<q.end+1&&cursor+span>q.begin-1))
     cursor=Math.max(...plan.antics.filter(q=>cursor<q.end+1&&cursor+span>q.begin-1).map(q=>q.end+2));
   if(cursor+span<=plan.end-1){plan.antics.push({...e,begin:cursor,end:cursor+span});cursor+=span+2;}
 }
 plan.antics.sort((a,b)=>a.begin-b.begin);
 if(plan.visitor.name&&(overlaps(plan.visitor)||plan.antics.some(q=>plan.visitor.begin<q.end+1&&plan.visitor.end>q.begin-1))){
   const span=plan.visitor.end-plan.visitor.begin;let b=end+2;
   for(const e of plan.antics)if(b<e.end+1&&b+span>e.begin-1)b=e.end+2;
   plan.visitor=b+span<=plan.end-1?{...plan.visitor,begin:b,end:b+span}:{...plan.visitor,name:null};
 }
 // All existing refreshments remain, after the guests' performance.
 const from=end+1,space=(plan.end-from-6.5)/Math.max(1,plan.deliveries.length-1);
 plan.deliveries.forEach((d,i)=>Object.assign(d,{begin:from+i*space,arrival:from+i*space+2.4,end:from+i*space+6.5}));
 return true;
}
export function schedulePenguins(plan){
 if(plan.eva||plan.snow)return false;
 const begin=Math.max(plan.start+5,plan.banana?plan.banana.end+2:0),end=begin+PENGUIN_SPAN;
 if(end>plan.end-8)return false;
 plan.penguins={begin,end,cast:createPenguinDebate(plan.guestSeed)};
 const overlaps=e=>e.begin<end+1&&e.end>begin-1;
 plan.antics=plan.antics.filter(e=>!overlaps(e));
 if(plan.visitor.name&&overlaps(plan.visitor)){
   const span=plan.visitor.end-plan.visitor.begin;let b=end+2;
   for(const e of plan.antics)if(b<e.end+1&&b+span>e.begin-1)b=e.end+2;
   plan.visitor=b+span<=plan.end-1?{...plan.visitor,begin:b,end:b+span}:{...plan.visitor,name:null};
 }
 // Keep all original deliveries, but serve them after the show.
 const from=end+1,space=(plan.end-from-6.5)/Math.max(1,plan.deliveries.length-1);
 plan.deliveries.forEach((d,i)=>Object.assign(d,{begin:from+i*space,arrival:from+i*space+2.4,end:from+i*space+6.5}));
 return true;
}
export function penguinLayout(W,ground,z,s,cast=DEFAULT_PENGUIN_CAST){
 const step=Math.min(W*.117,48*z),left=W/2-step*3.5,floor=ground+36;
 const boxX=i=>left+step*(i+1);
 const slots=Array.from({length:6},(_,i)=>({i,x:boxX(i),y:floor-13*z,width:step*.91,occupants:[]}));
 const hostSlot=cast.order.indexOf(cast.roommate),stage=penguinStage(s,cast);
 const penguins=cast.order.map((i,position)=>{
   const name=PENGUIN_NAMES[i],lineX=left+(position+1)*step,edge=W+(position+1)*step+24*z;
   const arrival=smooth((s-position*.20)/5.5),leave=smooth((s-35-position*.09)/4.3);
   const enter=position<6?10+position*.95:29,settled=enter+(position===6?2.45:1.75);
   const f=smooth((s-enter)/(settled-enter));
   const target=slots[position===6?hostSlot:position];
   const squeeze=smooth((s-29)/2.45);
   const sharedSide=i===cast.roommate?-1:i===cast.remaining?1:0;
   const dx=sharedSide*10.2*z*(position===6?1:squeeze);
   const dy=sharedSide===-1?-9*z*squeeze:sharedSide===1?5*z:0;
   let x=lerp(lerp(edge,lineX,arrival),target.x+dx,f);
   let y=lerp(floor,target.y+dy,f)+(position===6?11*z*Math.sin(Math.PI*f):0);
   if(s>=settled&&s<35)target.occupants.push(i);
   x=lerp(x,edge,leave);y=lerp(y,floor,leave);
   const walking=(arrival>0&&arrival<1)||(f>0&&f<1)||(leave>0&&leave<1)||(i===cast.roommate&&squeeze>0&&squeeze<1);
   const speaking=stage.turn?.speaker===i;
   const reaction=stage.stage==="debate"?(cast.volunteers.includes(i)?"welcome":cast.objectors.includes(i)?"object":i===cast.remaining?"worried":"watch"):null;
   return {i,name,x,y,walking,sharedSide,sharing:squeeze,speaking,reaction,facing:s>=35?1:s<7?-1:target.x+dx<lineX?-1:1,cheer:s>=32&&s<35,settled:s>=settled&&s<35};
 });
 const hostEnter=smooth(s/4.5),hostLeave=smooth((s-35)/4.8);
 const host={x:lerp(lerp(W+42*z,left,hostEnter),W+42*z,hostLeave),y:floor,walking:s<4.5||s>=35,facing:s<4.5?-1:1};
 return {z,slots,penguins,host,unfold:smooth((s-7)/2)*(1-smooth((s-35)/2)),...stage,cast};
}

// A single-act fictional opera. No mathematical claim or certificate is made.
// The director reserves the whole event as one ordinary Pinsker visitor slot.
export const OPERA_SPAN=32;
export const OPERA_TITLE="The Lament of the Infinite Reducts";
const OPERA_ACT=[
 {at:0,stage:"arrival",heading:"The maestro arrives",lines:["Make way for Michael Pinsker","and the robotic orchestra!"]},
 {at:4,stage:"overture",heading:"Overture · Andante",lines:["The conjecture dreamed of finite order,","a world of reducts neatly in accord."]},
 {at:9,stage:"aria",heading:"Aria · The counterexample",lines:["But lo! A new reduct, and another!","Will their distinctions ever end?"]},
 {at:15,stage:"crisis",heading:"Recitative · The fatal question",lines:["Are they truly not interdefinable?","Bring forth a proof, not merely a song!"]},
 {at:21,stage:"lament",heading:"Lament · Adagio",lines:["Ah, Thomas! All the reducts we mourn…","In this imagined tragedy, the conjecture falls."]},
 {at:27,stage:"bows",heading:"Finale · Curtain call",lines:["Bravo! Bravo! The proof is still owed.","A fictional opera, not a mathematical result."]}
];
export function schedulePinskerOpera(plan){
 if(plan.eva||plan.snow||plan.penguins||plan.balko||plan.visitor.name!=="Michael Pinsker"||(plan.guestSeed>>>14)%3!==0)return false;
 const earliest=Math.max(plan.start+3,plan.banana?plan.banana.end+2:0,plan.volume===3?60.5:0);
 // Leave a full refreshment interval after the curtain, and do not cut
 // another already-booked sketch or the banana theorem.
 const last=plan.end-17-OPERA_SPAN;
 const starts=[];
 for(let b=earliest;b<=last;b+=.5){
   if(plan.antics.every(e=>b+OPERA_SPAN+1<=e.begin||b>=e.end+1))starts.push(b);
 }
 if(!starts.length)return false;
 const begin=starts[(plan.guestSeed>>>20)%starts.length],end=begin+OPERA_SPAN;
 plan.visitor={...plan.visitor,begin,end,opera:true};
 const from=end+1,space=(plan.end-from-6.5)/Math.max(1,plan.deliveries.length-1);
 plan.deliveries.forEach((d,i)=>Object.assign(d,{begin:from+i*space,arrival:from+i*space+2.4,end:from+i*space+6.5}));
 return true;
}
export function pinskerOperaAt(plan,age){
 const v=plan.visitor;
 if(!v?.opera||v.name!=="Michael Pinsker"||age<v.begin||age>=v.end)return null;
 const s=age-v.begin;
 let part=0;while(part+1<OPERA_ACT.length&&s>=OPERA_ACT[part+1].at)part++;
 return {...OPERA_ACT[part],part,s,begin:v.begin,end:v.end,blend:smooth(s/2)*smooth((v.end-age)/2),title:OPERA_TITLE};
}
// Both the renderer and research simulation use this exact visitor timeline.
export function adamSceneAt(plan,age,W){
 const e=plan.adam;
 if(!e||age<e.begin||age>=e.end)return null;
 const f=clamp((age-e.begin)/(e.end-e.begin));
 const size=Math.max(.73,Math.min(1.03,W/600));
 if(e.kind==="solo"){
   const center=W*.47,edge=e.side<0?-50:W+50;
   const arrival=smooth(f/.24),departure=smooth((f-.80)/.20);
   return {...e,f,center,blend:smooth(f/.28)*(1-smooth((f-.76)/.24)),
     excel:f>=.28&&f<.80,rejoice:f>=.51&&f<.80,
     adam:{x:lerp(edge,center,arrival*(1-departure)),walking:f<.24||f>=.80,facing:f>=.80?e.side:-e.side},
     partners:[center-35*size,center+35*size]};
 }
 if(e.kind==="sport"){
   // An oval around the campus. The two runners have distinct lanes and
   // remain side by side even at the turns; no teleporting at the edges.
   const laps=W<=650?2:1,lapProgress=clamp((f-.28)/.54);
   const theta=2*Math.PI*laps*lapProgress,side=e.side;
   const gap=34*size,rx=Math.max(40,W*.5-Math.max(30,W*.055)-gap*.5);
   const cx=W*.5+side*rx*Math.cos(theta);
   const lane=8*Math.sin(theta)*size;
   const running=f>=.28&&f<.82,joining=f<.22,finishing=f>=.82&&f<.90;
   const arrive=smooth(f/.22),leave=smooth((f-.90)/.10);
   const facing=running?(-side*Math.sign(Math.sin(theta+.001))||-side):f>=.90?side:-side;
   const athleteX=cx+side*gap*.5,sofiaX=cx-side*gap*.5;
   const edge=side<0?-50:W+50;
   return {...e,f,laps,lap:Math.min(laps,1+Math.floor(lapProgress*laps)),lapProgress,running,joining,finishing,
     blend:smooth(f/.22)*(1-smooth((f-.90)/.10)),center:cx,rx,gap,
     adam:{x:lerp(edge,athleteX,arrive*(1-leave)),lane:running?lane:0,walking:joining||running||f>=.90,pose:joining||running||f>=.90?"run":"cheer",facing:joining?-side:facing},
     sofia:{x:sofiaX,lane:running?lane+11:11,pose:running||joining||f>=.90?"run":"cheer",facing:running?facing:side}};
 }
 const target=W*.18+Math.min(114,W*.23)*.55,meet=Math.min(W*.48,target+58*size);
 const step=smooth((f-.39)/.14),arrive=smooth(f/.20),depart=smooth((f-.84)/.16);
 const beat=(age-e.begin)*9.4,dance=f>=.49&&f<.84;
 const orbit=dance?7*size*Math.sin(beat/2)*smooth((f-.49)/.05)*smooth((.84-f)/.05):0;
 const mx=lerp(target,meet-29*size,step)-orbit;
 const ax=lerp(target+48*size,meet+29*size,step)+orbit;
 return {...e,f,center:meet,dance,beat,blend:arrive*(1-depart),fireworks:f>=.39&&f<.91,
   max:{x:lerp(-50,mx,arrive*(1-depart)),walking:f<.20||f>=.84||f>=.39&&f<.49,pose:dance?"kazachok":f<.20||f>=.84?"run":f<.30?"lecture":f<.49?"work":"cheer",facing:f>=.84?-1:1},
   adam:{x:lerp(W+50,ax,arrive*(1-depart)),walking:f<.20||f>=.84||f>=.39&&f<.49,pose:dance?"kazachok":f<.20||f>=.84?"run":f<.49?"lecture":"cheer",facing:f>=.84?1:-1}};
}
// A rare background visit, with a choice fixed once per mission.
export const STEINER_CHALK={id:"steiner-closure",title:"Steiner EPPA",lines:["X(x) = {i : x ∉ C_i}","X(y) ⊆ X(a) ∪ X(b)","iff y ∈ cl({a,b})"]};
export function pirateSceneAt(plan,age,W){
 const e=plan.pirates;
 if(!e||age<e.begin||age>=e.end)return null;
 const f=clamp((age-e.begin)/(e.end-e.begin)),solve=e.outcome==="solve";
 const ask=f>=.17&&f<.31,refuse=!solve&&f>=.31&&f<.55;
 const wait=solve&&f>=.31&&f<.41,proof=solve&&f>=.40&&f<.68;
 const discovery=solve&&f>=.60,cheer=solve&&f>=.60&&f<.72;
 const battle=solve&&f>=.68&&f<.89,sink=solve?smooth((f-.84)/.16):0;
 const arrival=smooth(f/.18),leave=solve?0:smooth((f-.59)/.41);
 const blend=smooth((f-.23)/.17)*(1-smooth((f-(solve?.73:.51))/(solve?.18:.10)));
 const center=W*.47,gap=Math.min(43,W*.12);
 return {...e,f,solve,ask,refuse,wait,proof,discovery,cheer,battle,sink,arrival,leave,blend,
    partners:[center-gap/2,center+gap/2],proofWrite:clamp((f-.40)/.15)};
}
export function createResearchDirector(seed,W,counts){
 const rng=rngOf((seed^0xA88F53C9)>>>0);
 const pirateRng=rngOf((seed^0x4FCE56D1)>>>0);
 const pirateBag=[];
 const nextPirate=()=>{if(!pirateBag.length){pirateBag.push("solve","decline",null,null);for(let i=3;i>0;i--){const j=Math.floor(pirateRng()*(i+1));[pirateBag[i],pirateBag[j]]=[pirateBag[j],pirateBag[i]];}}return pirateBag.pop();};
 const range=(a,b)=>a+(b-a)*rng();
 const pick=a=>a[Math.floor(rng()*a.length)];
 function shuffle(a){
   a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(rng()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;
 }
 // Separate shuffle bags guarantee variety without a fixed repeating sequence.
 // Refill independently, and avoid immediately repeating a cameo at a bag boundary.
 const bags={};
 function fromBag(key,choices,avoid=undefined){
   const bag=bags[key]??(bags[key]={remaining:[],last:undefined});
   if(!bag.remaining.length)bag.remaining=shuffle(choices);
   let i=bag.remaining.findIndex(x=>x!==bag.last&&x!==avoid);
   if(i<0)i=bag.remaining.findIndex(x=>x!==avoid);
   if(i<0){ // Defer this visitor until the next paper, rather than duplicate a guest.
     return null;
   }
   const [choice]=bag.remaining.splice(i,1);bag.last=choice;return choice;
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
   // Two special visits in each shuffled four-paper bag. Their order and
   // exact arrival are independent of paper numbering and the other cameos.
   const special=duration>=85?fromBag("banana",["bananas","butterflies",null,null]):null;
   const victim=special==="bananas"?fromBag("victim",[0,1,2,3]):0;
   // Adjacent peel avoids crossing several other actors during the fall.
   const source=pick([0,1,2,3].filter(i=>Math.abs(i-victim)===1));
   const bananaBegin=start+range(1.5,4.5);
   const banana=special?{kind:special,begin:bananaBegin,end:bananaBegin+34,victim,source,
     theorem:fromBag("theorem",BANANA_THEOREMS),
     reaction:Math.floor(rng()*4294967296)}:null;
   const order=shuffle([take("math"),take("math"),take("joke"),take("joke"),take("joke")]);
   if(previousOrder&&order[0].kind===previousOrder[4].kind&&order[0].index===previousOrder[4].index)[order[0],order[1]]=[order[1],order[0]];
   previousOrder=order;
   const safe=shuffle([.16,.30,.42,.63,.86]);
   const routes=safe.map(x=>[{q:0,x:x*W}]);
   const windows=[[.08,.24],[.34,.50],[.62,.78]].map(([a,b])=>{const jitter=range(-.025,.035);return [a+jitter,b+jitter+range(-.015,.025)];});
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
   const honzaBeer=fromBag("honzaBeer",["plzen","unetice"]);
   const requests=shuffle([
     {person:0,drink:"cappuccino"},{person:0,drink:beer()},
     {person:1,drink:honzaBeer},{person:2,drink:pick(["cappuccino","plzen","unetice"])},
     {person:3,drink:pick(["cappuccino","plzen","unetice"])}
   ]);
   const deliveries=requests.map((r,i)=>{
     const from=banana?banana.end+1:start+2;
     const begin=from+i*(end-from-7)/5+range(0,.65);
     return {...r,begin,arrival:begin+2.4,end:Math.min(end,begin+6.5),
       mode:r.drink==="cappuccino"?"stepan":pick(["parachute","graph-cart","toy-train","spring"]),
       side:rng()<.5?-1:1,reaction:drinkReaction(r.person,r.drink),served:false};
   });
   // Seed once per paper: two little campus sketches, with a quiet gap
   // for the visiting mathematician. These do not change the proof corpus.
   const antics=shuffle(["proofreading","counterexample"]).map((kind,k)=>{
     const begin=start+duration*(k===0?range(.08,.14):range(.64,.73));
     return {kind,begin,end:begin+Math.min(9,duration*.17),
       direction:rng()<.5?-1:1,graph:pick(["C₅","Petersen","Cube","K₃,₃","Wagner"]),
       task:pick(["More theorems!","Proofread every lemma!","Check those citations!"])};
   });
   if(banana)antics.shift(); // replace only the first antic, not the second
   // Visiting mathematicians share a shuffled slot rather than a fixed
   // procession. Manuel's butterflies count as his visit on those papers.
   const visitorName=fromBag("visitor",["David","Manuel Bodirsky","Michael Pinsker"],special==="butterflies"?"Manuel Bodirsky":undefined);
   const visitSpan=Math.min(9,duration*.19);
   // Select any sufficiently large gap, not just the middle of research.
   // Preserve the original delayed first entrance and never interrupt a sketch.
   const earliest=Math.max(volume===3?60.5:0,banana?banana.end+1:0,start+1);
   const latest=end-1-visitSpan;
   const gaps=[];
   let cursor=earliest;
   for(const e of antics){
     if(e.begin-1-visitSpan>=cursor)gaps.push([cursor,Math.min(latest,e.begin-1-visitSpan)]);
     cursor=Math.max(cursor,e.end+1);
   }
   if(cursor<=latest)gaps.push([cursor,latest]);
   const available=gaps.filter(([a,b])=>b>=a);
   const gap=available.length?pick(available):null;
   const visitBegin=gap?range(...gap):latest;
   const remarks={
     "David":["Nothing interesting","The proof seems suspiciously short.","Call me when it gets difficult."],
     "Manuel Bodirsky":["Have you tried adding another relation?","The butterflies have a model-theoretic explanation.","That structure looks remarkably homogeneous."],
     "Michael Pinsker":["Have you checked the polymorphisms?","An excellent proof. Now remove all the unnecessary assumptions.","Surely there is a clone for that."]
   };
   const visitor={name:gap?visitorName:null,begin:visitBegin,end:visitBegin+visitSpan,side:rng()<.5?-1:1,remark:visitorName?pick(remarks[visitorName]):""};
   // Independently shuffled Adam cameos, instead of a fixed party/run/Excel cycle.
   const adamPreference=duration>=85?fromBag("adam",["party","sport","solo",null,null]):null;
   const boardChoices={authors:shuffle([0,1,2,3]),designs:shuffle(["C₅","Cube","Petersen","K₃,₃","Triangular T(5)","Schläfli"]),times:[range(.02,.13),range(.23,.41),range(.54,.70)]};
   const idle=Array.from({length:5},()=>Array.from({length:6},()=>pick(["think","read","work","stand"])));
   const breakthroughs=shuffle([0,1,2,3]);
   const entranceOrder=shuffle([0,1,2,3,4]);
   const piratePreference=duration>=85&&!adamPreference?nextPirate():null;
   const plan={adamPreference,adam:null,piratePreference,pirates:null,guestSeed:Math.floor(rng()*4294967296),boardChoices,idle,breakthroughs,entranceOrder,volume,start,end,duration,safe,routes,meetings,deliveries,order,antics,visitor,banana,points:0,bonusRate:0,activePairs:[],
     activeGroups:[],lastTick:start,nextThreshold:20,lastBreakthrough:-Infinity,lastJoint:false,lastAuthor:breakthroughs[0],discoveries:[],
     effects:[],lastMeetingKey:"",meetingCount:0,drinks:0,refused:0,collabSeconds:0};
   plan.anticAt=age=>{
     const e=plan.antics.find(e=>age>=e.begin&&age<e.end);
     if(!e)return null;
     const f=clamp((age-e.begin)/(e.end-e.begin));
     return {...e,f,blend:smooth(f/.16)*smooth((1-f)/.16),
       chase:e.kind==="proofreading"&&f<.72,
       tame:e.kind==="counterexample"?smooth((f-.50)/.27):0};
   };
   plan.visitorAt=age=>{
     const visitor=plan.visitor;
     if(!visitor.name||age<visitor.begin||age>=visitor.end)return null;
     const f=clamp((age-visitor.begin)/(visitor.end-visitor.begin));
     const edge=visitor.side<0?-32:W+32;
     const stop=visitor.side<0?Math.min(85,W*.19):W-Math.min(85,W*.19);
     const arrival=smooth(f/.29),departure=smooth((f-.70)/.30);
     return {name:visitor.name,remark:visitor.remark,x:edge+(stop-edge)*arrival*(1-departure),
       facing:f<.70?-visitor.side:visitor.side,walking:f<.29||f>.70,
       speak:f>=.49&&f<.70,stare:f>=.29&&f<.49};
   };
   plan.deliveryAt=age=>plan.deliveries.find(e=>age>=e.begin&&age<=e.end)||null;
   plan.reactionAt=(i,age)=>plan.deliveries.find(e=>e.person===i&&age>=e.arrival&&age<Math.min(end,e.arrival+(e.reaction==="refuse"?3.6:e.reaction==="lecture"?7:8)))||null;
   plan.position=(i,age)=>{
     const q=clamp((age-start)/duration),nodes=routes[i];
     let j=0;while(j<nodes.length-2&&q>nodes[j+1].q)j++;
     const a=nodes[j],b=nodes[j+1],u=clamp((q-a.q)/(b.q-a.q));
     const v=smooth(u),moving=Math.abs(a.x-b.x)>1&&u>.02&&u<.98;
     let x=a.x+(b.x-a.x)*v;
     const special=plan.banana?.kind==="bananas"?bananaStage(plan,age,W):null;
     if(special?.kind==="bananas"){
       const a=special.actors[i];return {x:lerp(x,a.x,special.blend),walking:a.walking||special.blend<.99,facing:a.facing};
     }
     const penguins=penguinSceneAt(plan,age);
     if(penguins){
       const target=bound(W*[.10,.30,.50,.70,.90][i]);
       return {x:lerp(x,target,penguins.blend),walking:penguins.blend<.99,facing:target<W*.5?1:-1};
     }
     const opera=pinskerOperaAt(plan,age);
     if(opera){
       const target=bound(W*[.10,.23,.36,.49,.62][i]);
       return {x:lerp(x,target,opera.blend),walking:opera.blend<.99,facing:1};
     }
     const eva=evaSceneAt(plan,age,W);
     if(eva){
       const target=bound(W*[.07,.15,.23,.31,.39][i]);
       return {x:lerp(x,target,eva.blend),walking:eva.blend<.99,facing:1};
     }
     const visit=adamSceneAt(plan,age,W);
     if(visit?.kind==="sport"&&i===0){
       return {x:bound(lerp(x,visit.sofia.x,visit.blend)),walking:visit.sofia.pose==="run",facing:visit.sofia.facing};
     }
     if(visit?.kind==="solo"&&i<2){
       const target=visit.partners[i];
       return {x:bound(lerp(x,target,visit.blend)),walking:visit.blend<.99,facing:i===0?1:-1};
     }
     if(visit&&visit.kind!=="sport"){
       // Leave a clear foreground for the guest performance.
       const station=visit.kind==="party"?[.055,.15,.65,.79,.92][i]:[0,0,.12,.76,.90][i];
       x=lerp(x,bound(station*W),visit.blend);
     }
     const pirate=pirateSceneAt(plan,age,W);
     if(pirate&&i<2&&pirate.blend>0){
       return {x:bound(lerp(x,pirate.partners[i],pirate.blend)),walking:pirate.blend<.99,facing:pirate.solve?(i===0?1:-1):(i===0?-1:1)};
     }
     if(pirate&&i>=2&&pirate.blend>0){
       const target=[.12,.76,.91][i-2]*W;
       x=lerp(x,bound(target),pirate.blend);
     }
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
   const visit=adamSceneAt(plan,age,W);
   const guestJoint=visit?.kind==="party"?visit.f>=.24&&visit.f<.84:!!visit?.excel;
   plan.bonusRate=Math.min(1.65,.34*humanPairs+.17*robotPairs)+(guestJoint?.48:0);
   const key=pairs.map(p=>p.join("-")).join(",");
   if(key&&key!==plan.lastMeetingKey&&age-(plan.lastMeetingAt??-Infinity)>2){
     plan.meetingCount++;out.meetings=1;plan.lastMeetingAt=age;
   }
   plan.lastMeetingKey=key;
   if(guestJoint&&!plan.adam.met){plan.adam.met=true;plan.meetingCount++;out.meetings++;}
   if(pairs.length||guestJoint){plan.collabSeconds+=dt;out.collabSeconds=dt;}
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
   const pirate=pirateSceneAt(plan,age,W);
   if(pirate?.discovery&&!plan.pirates.discovered){
     plan.pirates.discovered=true;plan.points+=8;out.points+=8;
     plan.nextThreshold=Math.max(plan.nextThreshold,plan.points+12);
     plan.lastBreakthrough=age;plan.lastJoint=true;plan.lastAuthor=0;
     plan.discoveries.push(age);out.breakthrough=true;out.joint=true;
   }else if(plan.points>=plan.nextThreshold&&age-plan.lastBreakthrough>=7&&age<plan.end-3){

     plan.nextThreshold+=24;plan.lastBreakthrough=age;plan.lastJoint=pairs.length>0||guestJoint;
     plan.lastAuthor=plan.breakthroughs[plan.discoveries.length%plan.breakthroughs.length];
     plan.discoveries.push(age);out.breakthrough=true;out.joint=plan.lastJoint;
   }
   return out;
 }
 return {next,advance};
}



