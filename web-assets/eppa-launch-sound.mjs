import {christmasScoreBetween} from "./eppa-launch-christmas.mjs";
// Original silent-film accompaniment and fictional opera, synthesised locally.
// No recordings, external requests or AudioContext before the Sound button.
// The tenor is an invented, wordless operatic instrument, not a voice clone.
import { pinskerOperaAt, evaSceneAt, pirateSceneAt, bananaSceneAt, adamSceneAt } from "./eppa-launch-research.mjs";

const hz=n=>440*2**((n-69)/12);
const mod=(n,m)=>((n%m)+m)%m;
const floor=Math.floor;
const chord=(root,minor=false)=>[root,root+(minor?3:4),root+7];

// One continuous 4/4 score at 120 BPM. Calm scenes hear a half-time,
// gently rolled accompaniment; animated scenes add offbeats and a brighter
// voicing. A sixteen-bar original theme supplies a shared harmonic language.
// Changing scenes never restarts the phrase or changes the beat grid.
export const SCORE_BEAT=.5;
const TICK=SCORE_BEAT/2;
const PROGRESSION=[
 [48,52,55,59], [47,50,55,59], [45,48,52,55], [40,47,52,55],
 [41,48,52,57], [40,48,55,60], [50,53,57,60], [43,50,53,59],
 [48,52,55,60], [40,47,56,62], [45,48,52,57], [41,48,53,57],
 [50,53,57,60], [43,50,53,59], [48,52,55,60], [43,50,53,59]
];
// [pitch, dotted/sustained duration in eighth-notes], null is a musical rest.
// Phrases answer one another, with passing notes and gentle cadences.
const THEME=[
 [[76,2],null,[79,1],[81,1],[79,2],null,[74,2],null],
 [[74,2],null,[71,1],[74,1],[79,3],null,null,[76,1]],
 [[72,2],null,[76,1],[79,1],[81,2],null,[79,1],[76,1]],
 [[79,2],null,[76,2],null,[74,1],[71,1],[76,2],null],
 [[77,2],null,[81,1],[84,1],[81,2],null,[79,1],[77,1]],
 [[76,2],null,[79,1],[81,1],[79,2],null,[72,2],null],
 [[74,2],null,[77,2],null,[81,1],[79,1],[77,2],null],
 [[74,2],null,[71,1],[74,1],[79,3],null,null,[74,1]],
 [[76,2],null,[79,1],[81,1],[84,2],null,[79,2],null],
 [[80,2],null,[76,1],[74,1],[71,2],null,[76,2],null],
 [[81,2],null,[76,1],[79,1],[84,2],null,[81,2],null],
 [[81,2],null,[77,2],null,[76,1],[74,1],[72,2],null],
 [[74,2],null,[77,1],[81,1],[84,2],null,[81,1],[77,1]],
 [[79,2],null,[74,1],[71,1],[77,2],null,[74,2],null],
 [[76,2],null,[79,1],[84,1],[79,1],[76,1],[72,2],null],
 [[74,2],null,[71,1],[74,1],[79,2],null,[74,1],[71,1]]
];
// Performance parameters, not eight unrelated tunes; interpolate all of
// these as the film changes mood. 0 = relaxed, 1 = animated.
const MOODS={
 night:{energy:.15,lilt:.32,tension:.05},
 campus:{energy:.38,lilt:.62,tension:.06},
 waltz:{energy:.48,lilt:.78,tension:.04},
 landing:{energy:.22,lilt:.28,tension:.45},
 suspense:{energy:.71,lilt:.18,tension:.85},
 march:{energy:.75,lilt:.38,tension:.24},
 rag:{energy:.89,lilt:.93,tension:.08},
 pushout:{energy:.96,lilt:.12,tension:.12},
 triumph:{energy:1,lilt:.45,tension:.15},
 opera:{energy:.28,lilt:.22,tension:.5}
};
const clamp=(v,lo=0,hi=1)=>Math.max(lo,Math.min(hi,v));
const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
export function scoreMood(reel){return {...(MOODS[reel]||MOODS.campus)};}
export function blendScoreMood(current,reel,dt){
 const target=scoreMood(reel),f=1-Math.exp(-Math.max(0,dt)/1.15);
 return Object.fromEntries(Object.keys(target).map(k=>[k,current[k]+(target[k]-current[k])*f]));
}
export function scoreCrossfade(position){
 if(position===null)return {piano:1,opera:0};
 // Equal-power bridge at the curtain opening and at the final cadence.
 const weight=smooth((position-2.7)/3.3)*(1-smooth((position-27.5)/4.5));
 return {piano:Math.cos(weight*Math.PI/2),opera:Math.sin(weight*Math.PI/2)};
}
export function pianoScoreAt(scene,seconds,mood=scoreMood(scene)){
 if(!MOODS[scene]||!Number.isFinite(seconds)||seconds<0)return null;
 const id=floor(seconds/TICK+1e-7),bar=floor(id/8),tick=id%8;
 const phraseBar=mod(bar,PROGRESSION.length),iteration=floor(bar/PROGRESSION.length);
 const h=PROGRESSION[phraseBar],phrase=THEME[phraseBar];
 const {energy:e,lilt:l,tension:s}=mood,notes=[],swing=tick%2?(.018+.037*l):0;
 const add=(midi,amp,beats,offset=0,kind="piano")=>{
   if(amp>.035)notes.push({midi,amp,offset:offset+swing,duration:TICK*beats,kind});
 };
 // Left hand: a round bass on the downbeat, alternating with offbeat
 // chords. The gentle four-beat underpinning continues through every scene.
 if(tick===0||tick===4)add(h[0]-12,.54+.20*e,3.8,0);
 if(tick===2||tick===6){
   add(h[2]-12,.23+.24*e,1.8,0);
   add(h[1]+12,.14+.18*e,1.55,.015);
   add(h[2]+12,.12+.17*e,1.55,.031);
 }
 if(tick===0||tick===4){
   add(h[1],.17+.12*e,3.5,.018);
   add(h[3],.15+.09*e,3.6,.035);
 }
 // Syncopated stride and anticipations fade in continuously; quieter
 // scenes keep a transparent broken chord rather than percussive stabs.
 if(tick===1||tick===3||tick===5||tick===7){
   add(h[(tick+1)/2%h.length]+12,.06+.19*e*l,1.45,.004);
   add(h[1]+12,.22*e*e,1.1,.019);
 }
 const dance=[76,79,81,79,76,74,72,74];
 const n=scene==="pushout"?[dance[tick]+(phraseBar%4===2?2:0),1]:phrase[tick];
 if(n){
   // Alternating returns of the same sixteen-bar theme vary register
   // and inner voices. A lifted phrase gives the next reel a fresh colour.
   const lifted=iteration%4===2&&phraseBar>=8&&n[0]<=77;
   add(n[0]+(lifted?12:0),.48+.38*e,n[1]*.99,0);
   if(iteration%2===1&&tick%4===0&&e>.35)add(h[3]+12,.15*e,1.8,.028);
   if(tick===0||tick===4)add(n[0]-12,.20*e*e,1.85,.012);
 }
 // A restrained, low string pedal heightens suspense. It lies underneath
 // the piano instead of competing with the motif.
 if(tick===0&&s>.04)add(h[0]-12,.06*s,7.8,0,"cello");
 return {id,time:id*TICK,unit:TICK,beat:floor(tick/2),bar,tick,notes};
}

// Wordless dramatic tenor phrases with an overture, aria, recitative,
// descending lament and orchestral coda. Surtitles retain the exact libretto.
// [time, duration, pitch, vowel, dynamic] in seconds / MIDI / relative gain.
const TENOR=[
 [9,1,62,"oh",.72],[10, .72,65,"ah",.8],[10.75,1.35,69,"ah",.98],[12.15,.85,67,"eh",.78],[13,1.85,65,"oh",.84],
 [15,.66,64,"eh",.65],[15.7,.78,65,"ah",.75],[16.5,1.43,70,"ah",1],[18,.7,69,"oh",.9],[18.75,.65,67,"eh",.72],[19.45,1.38,61,"oh",.77],
 [21,1.6,69,"ah",.99],[22.65,.9,67,"oh",.86],[23.6,.68,65,"eh",.71],[24.35,2.38,62,"ah",.87]
];
export function tenorScoreAt(seconds){
 const i=TENOR.findIndex(([s,d])=>seconds>=s&&seconds<s+d);
 if(i===-1)return null;
 const [start,duration,note,vowel,dynamic]=TENOR[i];
 return {id:i,start,duration,note,vowel,dynamic};
}
const OPERA_ROOTS=[50,46,48,45,50,46,48,45,50,43,46,45,50,50];
const OPERA_MOTIF=[69,65,64,62,65,70,69,65,67,64,62,60,61,64,69,67,65,62,69,67,70,69,65,64,62,65,67,65,69,72,70,69,67,65,64,61,62,65,69,67,65,64,62,61,62,57,50,57,62,65,69,62,50,50];
export function orchestraScoreAt(s){
 if(s<3.99||s>=31)return null;
 const tick=floor((s-4)*2+1e-7);
 if(tick<0)return null;
 const root=OPERA_ROOTS[Math.min(OPERA_ROOTS.length-1,floor(tick/4))];
 const major=[46,48,45].includes(root);
 const melody=OPERA_MOTIF[Math.min(tick,OPERA_MOTIF.length-1)];
 return {id:tick,root,chord:chord(root,!major),melody,accent:tick%4===0,coda:s>=27};
}

// Each aerial bloom lands as a resonant, pitched bass note. Its little
// answering note falls on the score's next eighth-note; even a randomly
// timed firework follows the harmony rather than introducing a new key.
export function fireworkBassAt(seconds,burst,operaPosition=null){
 if(!Number.isFinite(seconds)||seconds<0||!Number.isInteger(burst)||burst<0)return null;
 const opera=operaPosition!==null&&scoreCrossfade(operaPosition).opera>.72;
 const harmonyAt=offset=>{
   const orch=opera?orchestraScoreAt(operaPosition+offset):null;
   return orch?.chord||PROGRESSION[mod(floor((seconds+offset)/(8*TICK)),PROGRESSION.length)];
 };
 // Stay in a register that has a deep fundamental and remains audible
 // on small speakers through its octave and higher harmonics.
 const low=n=>36+mod(n-36,12);
 const h=harmonyAt(0),mode=mod(burst-1,4);
 const note=low(h[[0,2,1,0][mode]])+(mode===3?12:0);
 const grid=opera?operaPosition-4:seconds;
 const delay=(Math.ceil((grid+.115)/TICK)*TICK-grid);
 const next=harmonyAt(delay),answer=low(next[mode===1?0:2])+12;
 return {note,answer,delay,accent:mode===0};
}

export function soundSceneAt(w){
 const p=w.research,age=w.age,phase=w.phase;
 if(w.snow)return {key:"snow:"+w.snow.begin,reel:w.snow.stage==="battle"?"rag":w.snow.officer?"march":"waltz",position:w.snow.s,snow:w.snow};
 const op=phase==="research"?pinskerOperaAt(p,age):null;
 if(op)return {key:"opera:"+op.begin,reel:"opera",position:op.s,opera:op};
 const eva=phase==="research"?evaSceneAt(p,age,w.W):null;
 if(eva)return {key:"eva:"+eva.begin,reel:eva.kind==="slide"?"rag":eva.style==="modern"?"campus":"waltz",position:eva.s,eva};
 const pirate=phase==="research"?pirateSceneAt(p,age,w.W):null;
 if(pirate)return {key:"pirate:"+pirate.begin,reel:pirate.battle?"suspense":"march",position:age-pirate.begin,pirate};
 const banana=phase==="research"?bananaSceneAt(p,age):null;
 const adam=phase==="research"?adamSceneAt(p,age,w.W):null;
 if(banana||adam){const e=banana||adam;return {key:"visitor:"+e.begin,reel:adam?.dance?"pushout":banana?.kind==="butterflies"?"waltz":"rag",position:age-e.begin,banana,adam};}
 const reel={night:"night",gather:"march",rollout:"march",countdown:"suspense",celebration:"triumph",research:"campus",delivery:"suspense",report:"night",party:"waltz",landing:"landing",recovery:"landing",revision:"campus",assembly:"march",ready:"triumph"}[phase]||"campus";
 return {key:"phase:"+reel,reel,position:age};
}

// All time is derived from the animation; no independent intervals, audio
// look-ahead loops or playback backlog. Discrete effects use crossed cues.
function crossed(a,b,x){return a<x&&b>=x;}
export function effectCues(previous,w,scene,sameScene){
 if(!previous||w.t<previous.t||w.t-previous.t>.4||w.age<previous.age)return [];
 const out=[],old=previous.stats,next=w.stats;
 const inc=(k)=>next[k]>old[k];
 if(inc("launches"))out.push("launch");
 if(inc("bursts"))out.push("firework");
 if(inc("vertexPops"))out.push("vertex-firework");
 if(inc("rocket")||inc("fireworks"))out.push("impact");
 if(inc("returns"))out.push("touchdown");
 if(inc("rescued"))out.push("rescue");
 if(inc("breakthroughs"))out.push("idea");
 if(inc("accepted")||inc("applause"))out.push("applause");
 if(inc("campusResets"))out.push("impact");
 if(inc("boardClicks"))out.push("sparkle");
 if(inc("manualRides"))out.push("slide");
 if(inc("revisions"))out.push("revision");
 if(inc("drinks"))out.push("clink");
 if(w.phase==="countdown"&&(previous.phase!=="countdown"||Math.ceil(w.ignition-w.age)!==Math.ceil(previous.ignition-previous.age)))out.push("countdown");
 if(w.phase==="delivery"&&previous.phase!=="delivery")out.push("doorbell");
 if(w.phase==="landing"&&previous.phase!=="landing")out.push("reentry");
 if(sameScene){
   const a=previous.position,b=scene.position;
   if(scene.snow){if(crossed(a,b,22))out.push("snow-whistle");for(let j=0;j<23;j++)if(crossed(a,b,7.78+j*.62))out.push("snow-puff");}
   if(scene.eva){
     const e=scene.eva;
     if(e.stage==="construction"&&floor(a*1.65)!==floor(b*1.65))out.push("hammer");
     if(e.kind==="slide"){
       for(let i=0;i<5;i++){
         if(crossed(a,b,15+i*3.4+.85))out.push("slide");
         if(crossed(a,b,15+i*3.4+2.8))out.push("clink");
       }
     }else if(crossed(a,b,27))out.push("idea");
   }
   if(scene.pirate?.solve)for(let j=0;j<12;j++){
     const fire=(.675+j*.0135)*(scene.pirate.end-scene.pirate.begin);
     if(crossed(a,b,fire))out.push("cannon");
   }
   if(scene.banana?.kind==="bananas"&&crossed(a,b,14))out.push("slip");
   if(scene.banana?.kind==="butterflies"&&crossed(a,b,6))out.push("sparkle");
   if(scene.opera&&crossed(a,b,27))out.push("applause");
 }
 return [...new Set(out)];
}

// Web Audio instruments. All voices have finite envelopes and all created
// sources are tracked, disconnected and stopped on pause/mute/exit.
export function createLaunchSound(AudioContext){
 let ctx=null,master=null,bus=null,pianoBus=null,operaBus=null,roomWet=null,limiter=null,noise=null,enabled=false,disposed=false,epoch=0;
 let christmasLast=null,christmasIntro=false;
 let prev=null,sceneKey="",lastPiano=-1,lastOrch=-1,lastTenor=-1,lastFx=new Map(),quiet=false,mood=null,mixPiano=1,mixOpera=0;
 const active=new Set(), waves=new Map();
 const MIN=.0001;
 function reset(){christmasLast=null;christmasIntro=false;prev=null;sceneKey="";lastPiano=-1;lastOrch=-1;lastTenor=-1;lastFx.clear();mood=null;mixPiano=1;mixOpera=0;}
 function stopNodes(){
   for(const voice of [...active])voice.stop();
   active.clear();if(roomWet){roomWet.gain.cancelScheduledValues(ctx.currentTime);roomWet.gain.setValueAtTime(0,ctx.currentTime);}reset();
 }
 function create(){
   ctx=new AudioContext();
   master=ctx.createGain();master.gain.value=0;
   bus=ctx.createGain();bus.gain.value=.68;
   pianoBus=ctx.createGain();operaBus=ctx.createGain();pianoBus.gain.value=1;operaBus.gain.value=0;
   pianoBus.connect(bus);operaBus.connect(bus);
   // A small synthetic room response warms the dry upright and strings;
   // there are no fetched samples. All sound, wet or dry, shares master mute.
   if(ctx.createConvolver){
     const n=Math.floor(ctx.sampleRate*.78),impulse=ctx.createBuffer(2,n,ctx.sampleRate);
     let seed=2137;
     for(let c=0;c<2;c++){
       const a=impulse.getChannelData(c);
       for(let i=0;i<n;i++){
         seed=(Math.imul(seed,1664525)+1013904223)>>>0;
         const t=i/ctx.sampleRate;
         a[i]=(seed/2147483648-1)*Math.pow(1-i/n,3.8)*Math.min(1,t/.028);
       }
     }
     const room=ctx.createConvolver(),wet=ctx.createGain();
     room.buffer=impulse;wet.gain.value=0;roomWet=wet;
     pianoBus.connect(room);operaBus.connect(room);room.connect(wet);wet.connect(bus);
   }
   limiter=ctx.createDynamicsCompressor();limiter.threshold.value=-16;limiter.knee.value=12;limiter.ratio.value=5;limiter.attack.value=.008;limiter.release.value=.24;
   bus.connect(limiter);limiter.connect(master);master.connect(ctx.destination);
 }
 function gainNow(value,fade=.025){
   if(!ctx||!master)return;
   const t=ctx.currentTime,g=master.gain;g.cancelScheduledValues(t);g.setValueAtTime(g.value,t);g.linearRampToValueAtTime(value,t+fade);
 }
 async function enable(){
   if(disposed||!AudioContext)return false;
   const token=++epoch;
   try{if(!ctx)create();enabled=true;await ctx.resume();
     if(disposed||token!==epoch||!enabled)return false;
     stopNodes();gainNow(quiet?.54:.85);return true;
   }catch{if(token===epoch){enabled=false;stopNodes();gainNow(0,0);}return false;}
 }
 function disable(){++epoch;enabled=false;gainNow(0,0);stopNodes();}
 function pause(){stopNodes();}
 function close(){
   if(disposed)return;disable();disposed=true;
   if(ctx)try{const p=ctx.close();p?.catch(()=>{});}catch{}
 }
 function voiceGroup(sources,nodes,end){
   if(active.size>=48){for(const node of sources)try{node.stop();}catch{};for(const node of nodes)node.disconnect();return;}
   let ended=false;
   const finish=()=>{if(ended)return;ended=true;active.delete(group);for(const n of [...sources,...nodes])try{n.disconnect();}catch{}};
   const group={stop(){for(const src of sources)try{src.stop();}catch{}finish();}};
   active.add(group);
   if(sources.length){sources[0].onended=finish;for(const source of sources)source.stop(end);}
 }
 function envelope(g,t,a,d,peak,tail=.06){
   g.gain.setValueAtTime(MIN,t);
   g.gain.exponentialRampToValueAtTime(Math.max(MIN,peak),t+a);
   g.gain.exponentialRampToValueAtTime(Math.max(MIN,peak*.54),t+Math.max(a+.01,d-tail));
   g.gain.exponentialRampToValueAtTime(MIN,t+d);
 }
 function oscillator(type,f){
   const o=ctx.createOscillator();o.type=type;o.frequency.value=f;return o;
 }
 function tone(note,kind,amp,duration,offset=0){
   const t=ctx.currentTime+.008+offset,o=oscillator(kind,hz(note)),g=ctx.createGain(),d=Math.max(.08,duration);
   envelope(g,t,.018,d,amp);o.connect(g);g.connect(bus);o.start(t);voiceGroup([o],[g],t+d+.01);
 }
 function piano(n,amp,d,offset=0,destination=pianoBus){
   const t=ctx.currentTime+.008+offset,osc=[],nodes=[],f=hz(n);
   // Stretched partials, short hammer attack, faster high partial decay,
   // lightly detuned unison. A mellow felt-upright colour.
   const amplitudes=[1,.56,.27,.15,.077,.035];
   for(let i=0;i<amplitudes.length;i++){
     const k=i+1;if(f*k>9500)break;
     const o=oscillator("sine",f*k*Math.sqrt(1+.00021*k*k)),g=ctx.createGain(),length=Math.min(d+.55,(d+.55)/(1+i*.43));
     g.gain.setValueAtTime(MIN,t);g.gain.exponentialRampToValueAtTime(.058*amp*amplitudes[i],t+.009);
     g.gain.exponentialRampToValueAtTime(Math.max(MIN,.029*amp*amplitudes[i]),t+.07);
     g.gain.exponentialRampToValueAtTime(MIN,t+Math.max(.11,length));
     o.connect(g);g.connect(destination);o.start(t);osc.push(o);nodes.push(g);
   }
   if(n>=60){
     const o=oscillator("sine",f*1.00145),g=ctx.createGain();
     g.gain.setValueAtTime(MIN,t);
     g.gain.exponentialRampToValueAtTime(Math.max(MIN,.009*amp),t+.013);
     g.gain.exponentialRampToValueAtTime(MIN,t+d+.47);
     o.connect(g);g.connect(destination);o.start(t);osc.push(o);nodes.push(g);
   }
   voiceGroup(osc,nodes,t+d+.57);
 }
 function harp(n,amp,d,offset=0,destination=operaBus){
   const t=ctx.currentTime+.008+offset,f=hz(n),osc=[],nodes=[];
   // A plucked string: quick attack, long fundamental and shorter
   // octaves. Offset the upper partials to soften the leading transient.
   for(const [k,v] of [[1,1],[2,.29],[3,.17],[4,.07]]){
     const o=oscillator("sine",f*k),g=ctx.createGain(),len=d*(1+.3/k);
     envelope(g,t,.009,len,amp*v,.12);o.connect(g);g.connect(destination);o.start(t);osc.push(o);nodes.push(g);
   }
   voiceGroup(osc,nodes,t+d*1.3+.02);
 }
 function bowed(n,amp,d,offset=0,cello=false,destination=operaBus){
   const t=ctx.currentTime+.008+offset,o=oscillator("sawtooth",hz(n)),f=ctx.createBiquadFilter(),g=ctx.createGain(),v=oscillator("sine",5.5),vg=ctx.createGain();
   f.type="lowpass";f.frequency.value=cello?950:1900;f.Q.value=.4;vg.gain.value=cello?6:9;v.connect(vg);vg.connect(o.detune);
   envelope(g,t,.075,d,amp,.14);o.connect(f);f.connect(g);g.connect(destination);o.start(t);v.start(t);voiceGroup([o,v],[f,g,vg],t+d+.02);
 }
 // Additive spectral envelope: a glottal source with vowel formants and
 // singer's formant (2.7–3.2 kHz). Vibrato blooms after the onset.
 const vowels={ah:[760,1180,2520],oh:[470,870,2550],eh:[510,1850,2600],ih:[340,2120,2850],oo:[290,730,2300],er:[490,1370,1800]};
 function vowelWave(note,vowel){
   const key=note+":"+vowel;if(waves.has(key))return waves.get(key);
   const f=hz(note),F=vowels[vowel],num=Math.max(2,Math.min(48,floor(8500/f)));
   const real=new Float32Array(num+1),imag=new Float32Array(num+1);
   const bell=(x,c,w)=>Math.exp(-.5*((x-c)/w)**2);
   for(let k=1;k<=num;k++){
     const x=k*f;
     // Keep a fundamental and lower harmonics for lyric-tenor body.
     const form=.28+1.5*bell(x,F[0],185)+.76*bell(x,F[1],240)+.4*bell(x,F[2],390)+.95*bell(x,2950,350);
     imag[k]=form/(k**.79)*(k%2?1:-1);
   }
   const wave=ctx.createPeriodicWave(real,imag);waves.set(key,wave);return wave;
 }
 function tenor(n,vowel,d,amp,elapsed=0,offset=0,destination=operaBus,offKey=false){
   const t=ctx.currentTime+.008+offset,len=Math.max(.12,d-elapsed),o=oscillator("sine",hz(n)),g=ctx.createGain(),v=oscillator("sine",5.65),vg=ctx.createGain(),soft=ctx.createBiquadFilter(),body=ctx.createBiquadFilter();
   o.setPeriodicWave(vowelWave(n,vowel));soft.type="lowpass";soft.frequency.value=5600;body.type="peaking";body.frequency.value=3100;body.Q.value=1.2;body.gain.value=2;
   o.detune.setValueAtTime(offKey?-90:-23,t);o.detune.linearRampToValueAtTime(offKey?48:2,t+Math.min(.085,len*.3));vg.gain.setValueAtTime(offKey?25:4,t);vg.gain.linearRampToValueAtTime(offKey?80:29,t+Math.min(.36,len*.6));
   if(offKey)o.detune.linearRampToValueAtTime(-60,t+len*.85);
   v.connect(vg);vg.connect(o.detune);o.connect(soft);soft.connect(body);body.connect(g);g.connect(destination);
   const peak=.145*amp,attack=Math.min(.11,len*.23),release=Math.min(.20,len*.30);
   g.gain.setValueAtTime(MIN,t);g.gain.exponentialRampToValueAtTime(peak,t+attack);
   g.gain.linearRampToValueAtTime(peak*.81,t+len-release);g.gain.exponentialRampToValueAtTime(MIN,t+len);
   o.start(t);v.start(t);voiceGroup([o,v],[g,vg,soft,body],t+len+.01);
 }
 function noiseBuffer(){
   if(noise)return noise;
   const n=Math.ceil(ctx.sampleRate*5),b=ctx.createBuffer(1,n,ctx.sampleRate),data=b.getChannelData(0);
   let seed=1271;
   for(let i=0;i<n;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;data[i]=seed/2147483648-1;}
   noise=b;return b;
 }
 function soundNoise(duration,amp,{startHz=300,endHz=startHz,type="lowpass",q=.5,attack=.02,offset=0}={}){
   const t=ctx.currentTime+.008+offset,o=ctx.createBufferSource(),f=ctx.createBiquadFilter(),g=ctx.createGain();
   o.buffer=noiseBuffer();o.loop=true;f.type=type;f.Q.value=q;
   f.frequency.setValueAtTime(startHz,t);f.frequency.exponentialRampToValueAtTime(endHz,t+duration);
   envelope(g,t,Math.min(attack,duration*.3),duration,amp,Math.min(.24,duration*.3));
   o.connect(f);f.connect(g);g.connect(bus);o.start(t);voiceGroup([o],[f,g],t+duration+.01);
 }
 function sweep(a,b,kind,amp,d,offset=0,destination=bus){
   const t=ctx.currentTime+.008+offset,o=oscillator(kind,a),g=ctx.createGain();
   o.frequency.setValueAtTime(a,t);o.frequency.exponentialRampToValueAtTime(b,t+d);
   envelope(g,t,.018,d,amp);o.connect(g);g.connect(destination);o.start(t);voiceGroup([o],[g],t+d+.01);
 }
 // Rounded attack and a long fundamental decay, with independently
 // decaying harmonics like a plucked upright bass. No pitch sweeps or
 // subsonic boom. The upper partials keep the notes audible on phones.
 function fireworkBass(note,amp,duration,offset=0){
   const t=ctx.currentTime+.008+offset,f=hz(note),osc=[],nodes=[];
   for(const [k,strength,decay] of [[1,1,1],[2,.56,.77],[3,.22,.52],[4,.105,.36]]){
     const o=oscillator("sine",f*k),g=ctx.createGain(),d=duration*decay;
     g.gain.setValueAtTime(MIN,t);
     g.gain.exponentialRampToValueAtTime(Math.max(MIN,amp*strength),t+.016);
     g.gain.exponentialRampToValueAtTime(Math.max(MIN,amp*strength*.43),t+.11);
     g.gain.exponentialRampToValueAtTime(MIN,t+Math.max(.15,d));
     o.connect(g);g.connect(bus);o.start(t);osc.push(o);nodes.push(g);
   }
   voiceGroup(osc,nodes,t+duration+.01);
 }
 function effect(name,w,scene){
   const time=ctx.currentTime,wait={firework:.20,"vertex-firework":.18,impact:.22,hammer:.32,cannon:.17,clink:.15,idea:1,launch:2}[name]||.12;
   if(time-(lastFx.get(name)??-Infinity)<wait)return;
   lastFx.set(name,time);
   switch(name){
    case "launch":
      soundNoise(4.5,.30,{startHz:130,endHz:450,attack:.55});
      soundNoise(3.4,.11,{startHz:700,endHz:160,type:"bandpass",attack:.4});
      sweep(43,78,"triangle",.09,3.8);break;
    case "reentry":soundNoise(2.6,.17,{startHz:1300,endHz:140,type:"bandpass",attack:.3});sweep(110,43,"triangle",.06,2.2);break;
    case "firework":{
      const b=fireworkBassAt(w.t,w.stats.bursts,scene.opera?scene.position:null);
      if(!b)break;
      fireworkBass(b.note,b.accent?.135:.108,.88);
      fireworkBass(b.answer,.047,.46,b.delay);
      soundNoise(.24,.027,{startHz:2300,endHz:690,attack:.011});
      soundNoise(.16,.012,{startHz:5200,endHz:1800,offset:.07});
      break;
    }
    case "vertex-firework":{
      // A graph's little starbursts answer in a quiet, higher register;
      // coalesce dense clusters using the rate limit above.
      if(time-(lastFx.get("firework")??-Infinity)<.16)break;
      const b=fireworkBassAt(w.t,w.stats.vertexPops,scene.opera?scene.position:null);
      if(b)fireworkBass(b.answer,.025,.42);
      break;
    }
    case "impact":case "cannon":soundNoise(.65,.23,{startHz:580,endHz:70});sweep(83,34,"sine",.11,.45);break;
    case "touchdown":soundNoise(.9,.19,{startHz:330,endHz:75,attack:.035});sweep(75,38,"triangle",.095,.7);break;
    case "countdown":tone(84,"sine",.042,.12);break;
    case "hammer":soundNoise(.13,.095,{startHz:2600,endHz:1250,type:"bandpass",q:1.5});tone(70,"triangle",.035,.10);break;
    case "slide":soundNoise(1.7,.10,{startHz:340,endHz:2400,type:"bandpass",attack:.17});sweep(600,180,"sine",.032,1.55);break;
    case "snow-whistle":sweep(1100,1550,"sine",.055,.24);sweep(1450,900,"sine",.05,.36,.33);break;
    case "snow-puff":soundNoise(.13,.07,{startHz:1600,endHz:450,attack:.01});break;
    case "slip":sweep(660,95,"triangle",.076,.65);soundNoise(.18,.1,{startHz:460,endHz:190,offset:.57});break;
    case "doorbell":tone(76,"triangle",.06,.35);tone(72,"triangle",.045,.4,.18);break;
    case "clink":tone(87,"sine",.045,.19);tone(94,"sine",.025,.15,.035);break;
    case "rescue":case "sparkle":case "idea":
      [72,76,79,84].forEach((n,i)=>piano(n,.55,.5,i*.075,bus));break;
    case "revision":[69,65,61].forEach((n,i)=>piano(n,.55,.4,i*.14,bus));break;
    case "applause":
      for(let i=0;i<9;i++)soundNoise(.12,.085,{startHz:1850+i*83,endHz:900,type:"bandpass",q:.7,offset:i*.123+(i%3)*.035});break;
   }
 }
 // The shared grid follows elapsed show time, not each scene's age.
 // A small lookahead compensates for rendering jitter without building a
 // queue of future notes. The animation owns the clock and pause/resume.
 function update(w){
   if(christmasLast!==null&&enabled&&ctx)stopNodes();
   if(!enabled||disposed||!ctx||ctx.state!=="running")return;
   const scene=soundSceneAt(w),key=w.volume+":"+w.version+":"+scene.key;
   // Seeking or replacing an entire preview is different from a mood change.
   if(prev&&(w.t<prev.t||w.t-prev.t>.4))stopNodes();
   if(!prev&&roomWet)roomWet.gain.setTargetAtTime(.075,ctx.currentTime,.25);
   const same=key===sceneKey,dt=prev?Math.max(0,w.t-prev.t):0;
   const cues=effectCues(prev,w,scene,same);
   if(!same){sceneKey=key;lastOrch=-1;lastTenor=-1;}
   mood=mood?blendScoreMood(mood,scene.reel,dt):scoreMood(scene.reel);
   const target=scoreCrossfade(scene.reel==="opera"?scene.position:null);
   const mixStep=prev?1-Math.exp(-dt/.22):1;
   mixPiano+=(target.piano-mixPiano)*mixStep;
   mixOpera+=(target.opera-mixOpera)*mixStep;
   pianoBus.gain.setTargetAtTime(mixPiano,ctx.currentTime,.075);
   operaBus.gain.setTargetAtTime(mixOpera,ctx.currentTime,.075);
   // Preserve the rhythmic grid AND the harmonic phrase across all calm,
   // dramatic and celebratory transitions. Never disconnect prior notes.
   const lookahead=.045,score=pianoScoreAt(scene.reel,w.t+lookahead,mood);
   if(score&&score.id!==lastPiano){
     lastPiano=score.id;
     const offset=Math.max(0,score.time-w.t);
     if(mixPiano>.015)for(const n of score.notes){
       if(n.kind==="cello")bowed(n.midi,n.amp*.30,n.duration,n.offset+offset,true,pianoBus);
       else piano(n.midi,n.amp,n.duration,n.offset+offset);
     }
   }
   if(scene.reel==="opera"){
     const orch=orchestraScoreAt(scene.position);
     if(orch&&orch.id!==lastOrch){
       lastOrch=orch.id;
       // Lyrical bowed phrases, harp arpeggios, warm sustained cello.
       // The slower vocal swell is distinct from the ordinary piano motif.
       bowed(orch.melody,.039,.60,0,false);
       if(orch.accent){
         bowed(orch.root-12,.065,1.94,0,true);
         sweep(hz(orch.root-12),hz(orch.root-13),"sine",.042,.50,0,operaBus);
       }
       if(orch.id%2===0)orch.chord.forEach((n,i)=>harp(n+12,.030,.74,i*.080));
       else harp(orch.root+19,.024,.62);
     }
     const v=tenorScoreAt(scene.position);
     if(v&&v.id!==lastTenor){
       lastTenor=v.id;const elapsed=scene.position-v.start;
       if(v.duration-elapsed>.12)tenor(v.note,v.vowel,v.duration,v.dynamic,elapsed);
     }
   }
   for(const name of cues)effect(name,w,scene);
   prev={t:w.t,age:w.age,phase:w.phase,ignition:w.ignition,position:scene.position,stats:{...w.stats}};
 }
 // The same muted/paused master handles the fictional Christmas special.
 function updateChristmas(t){
   if(!enabled||disposed||!ctx||ctx.state!=="running")return;
   // The soundtrack stops scheduling the old theme, but its sounding
   // notes remain alive. Resolve the common C-major harmony with a short
   // measured cadence, then let its natural decay lead into festive bells.
   if(christmasLast===null){
     if(t<.35){
       christmasIntro=true;
       operaBus.gain.setTargetAtTime(0,ctx.currentTime,.25);
       pianoBus.gain.setTargetAtTime(.86,ctx.currentTime,.12);
       // G7 -> C, a small rallentando at the end of the launch cue.
       for(const [j,n] of [43,55,59,65].entries())piano(n,.32,.55,.18+j*.035);
       for(const [j,n] of [48,55,60,64,67,72].entries())piano(n,.40,.95,.98+j*.04);
     }else{
       stopNodes();
       operaBus.gain.setTargetAtTime(.95,ctx.currentTime,.04);
       pianoBus.gain.setTargetAtTime(.82,ctx.currentTime,.04);
       if(roomWet)roomWet.gain.setTargetAtTime(.22,ctx.currentTime,.12);
     }
     christmasLast=Math.max(-.01,t-.08);
   }
   if(christmasIntro&&t>=2.8){
     // The final cadence has had time to decay. Make absolutely sure the
     // old show (including effects) cannot bleed into a later solo.
     const previous=christmasLast;stopNodes();christmasLast=previous;
     operaBus.gain.setTargetAtTime(.95,ctx.currentTime,.08);
     pianoBus.gain.setTargetAtTime(.82,ctx.currentTime,.08);
     if(roomWet)roomWet.gain.setTargetAtTime(.22,ctx.currentTime,.12);
   }
   const until=t+.045;
   for(const e of christmasScoreBetween(christmasLast,until)){
     const offset=Math.max(0,e.time-t);
     if(e.kind==='voice')tenor(e.note,e.v,e.duration,.88*e.amp,0,offset);
     else if(e.kind==='peter-voice')tenor(e.note,e.v,e.duration,e.amp*.88,0,offset);
     else if(e.kind==='sofia-mum'||e.kind==='sofia-dad'||e.kind==='sofia-chris')tenor(e.note,e.v,e.duration,e.amp*.63,0,offset);
     else if(e.kind==='espresso-beep'){
       tone(e.note,'sine',.043*e.amp,e.duration,offset);
       tone(e.note+12,'sine',.007*e.amp,e.duration,offset);
     }else if(e.kind==='espresso-pour'){
       soundNoise(e.duration,.011*e.amp,{startHz:1600,endHz:430,attack:.035,offset});
     }
     else if(e.kind==='bad-voice')tenor(e.note,e.v,e.duration,e.amp*.62,0,offset,operaBus,true);
     else if(e.kind==='guitar-strum')harp(e.note,.067*e.amp,e.duration,offset,pianoBus);
     else if(e.kind==='ai-voice')tenor(e.note,e.v,e.duration,e.amp*1.15,0,offset);
     else if(e.kind==='choir')tenor(e.note,e.v,e.duration,e.amp*.36,0,offset);
     else if(e.kind==='guitar')harp(e.note,.12*e.amp,e.duration,offset,pianoBus);
     else if(e.kind==='cello')bowed(e.note,.105*e.amp,e.duration,offset,true,pianoBus);
     else if(e.kind==='clarinet'){
       for(const [k,a] of [[1,.068],[3,.016],[5,.004]])tone(e.note+12*Math.log2(k),'sine',a*e.amp,e.duration,offset);
     }else if(e.kind==='star'){const a=.5+.5*clamp((e.time-3)/4);harp(e.note,.075*a,e.duration+.5,offset,pianoBus);piano(e.note+12,.53*a,e.duration,offset);}
     else if(e.kind==='bell'){harp(e.note+12,.035*e.amp,e.duration,offset,pianoBus);}
     else if(e.kind==='bass'){bowed(e.note,.048*e.amp,e.duration,offset,true,pianoBus);}
     else if(e.kind==='solo-bed'){bowed(e.note,.012*e.amp,e.duration,offset,true,pianoBus);}
     else if(e.kind==='hymn-bass'){bowed(e.note,.042*e.amp,e.duration,offset,true,pianoBus);}
     else if(e.kind==='hymn-pad'){bowed(e.note,.022*e.amp,e.duration,offset,false,pianoBus);}
     else if(e.kind==='festive-firework'){
       fireworkBass(e.note,.095*e.amp,e.duration,offset);
       soundNoise(.23,.021*e.amp,{startHz:2500,endHz:740,attack:.01,offset});
     }
   }
   christmasLast=until;
 }
 return {get enabled(){return enabled;},get supported(){return !!AudioContext;},enable,disable,pause,close,update,updateChristmas,
   setDucked(value){if(quiet===value)return;quiet=value;if(enabled)gainNow(value?.54:.85,.08);}};
}
