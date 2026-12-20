// Original silent-film accompaniment and fictional opera, synthesised locally.
// No recordings, external requests or AudioContext before the Sound button.
// The tenor is an invented, wordless operatic instrument, not a voice clone.
import { pinskerOperaAt, evaSceneAt, pirateSceneAt, bananaSceneAt, adamSceneAt } from "./eppa-launch-research.mjs";

const hz=n=>440*2**((n-69)/12);
const mod=(n,m)=>((n%m)+m)%m;
const floor=Math.floor;
const chord=(root,minor=false)=>[root,root+(minor?3:4),root+7];

// Each reel has its own metre, harmony and melody. Notes are original.
const REELS={
 night:{bpm:72,metre:3,h:[chord(48),chord(43),chord(45,true),chord(41),chord(48),chord(50,true),chord(43),chord(48)],m:[76,79,72,74,71,67,72,76,69,69,65,72,76,74,72,74,77,69,71,74,67,72,67,72]},
 march:{bpm:120,metre:4,h:[chord(48),chord(53),chord(43),chord(48),chord(45,true),chord(50,true),chord(43),chord(48)],m:[72,76,79,76,77,81,84,81,79,74,71,74,72,76,79,84,81,76,72,76,74,77,81,77,79,74,71,74,72,76,79,84]},
 suspense:{bpm:96,metre:4,h:[chord(45,true),chord(41),chord(50,true),chord(40),chord(45,true),chord(43),chord(50,true),chord(40)],m:[69,72,76,72,69,65,72,65,74,77,81,77,80,76,71,76,69,72,76,81,79,74,71,74,77,74,69,74,76,80,83,80]},
 triumph:{bpm:132,metre:4,h:[chord(48),chord(55),chord(45,true),chord(53),chord(48),chord(50,true),chord(43),chord(48)],m:[72,76,79,84,83,79,74,79,81,76,72,76,77,81,84,81,79,76,72,76,74,77,81,86,83,79,74,79,84,79,76,84]},
 campus:{bpm:100,metre:4,h:[chord(48),chord(45,true),chord(50,true),chord(43),chord(52,true),chord(45,true),chord(50,true),chord(43)],m:[76,74,72,67,69,72,76,72,74,77,74,69,71,74,79,74,76,79,83,79,81,76,72,76,77,74,69,74,71,74,67,72]},
 waltz:{bpm:138,metre:3,h:[chord(53),chord(48),chord(50,true),chord(46),chord(53),chord(43,true),chord(48),chord(53)],m:[77,81,84,79,76,72,77,81,74,74,70,77,81,84,81,79,74,70,76,79,72,77,72,77]},
 rag:{bpm:148,metre:4,h:[chord(53),chord(50,true),chord(43),chord(48),chord(53),chord(46),chord(48),chord(53)],m:[77,81,84,81,77,74,69,74,79,83,86,83,84,79,76,79,77,81,84,89,86,82,77,82,84,79,76,79,77,81,84,77]},
 landing:{bpm:84,metre:3,h:[chord(50,true),chord(45,true),chord(46),chord(41),chord(50,true),chord(43,true),chord(45),chord(50,true)],m:[74,77,69,72,69,64,70,74,65,69,65,60,74,77,81,79,74,70,76,73,69,74,69,74]}
};
export function pianoScoreAt(scene,seconds){
 const p=REELS[scene];
 if(!p||!Number.isFinite(seconds)||seconds<0)return null;
 const unit=60/p.bpm,b=floor(seconds/unit+1e-7),bar=floor(b/p.metre),beat=b%p.metre;
 const h=p.h[mod(bar,p.h.length)],n=p.m[mod(b,p.m.length)];
 return {id:b,unit,beat,notes:[
  {midi:h[0]-(beat===0?12:5),amp:beat===0?.68:.37,offset:0,duration:unit*.92},
  ...(beat===0||p.metre===3||beat===2?h.slice(1).map((m,i)=>({midi:m+12,amp:.26,offset:.019*(i+1),duration:unit*.8})):[]),
  {midi:n,amp:beat===0?.71:.55,offset:.014,duration:unit*(beat===p.metre-1?.93:1.04)},
  ...((p===REELS.rag||p===REELS.triumph||p===REELS.march)&&beat%2===1?[{midi:n+(beat===1?2:-2),amp:.29,offset:unit*.55,duration:unit*.42}]:[])
 ]};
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

export function soundSceneAt(w){
 const p=w.research,age=w.age,phase=w.phase;
 const op=phase==="research"?pinskerOperaAt(p,age):null;
 if(op)return {key:"opera:"+op.begin,reel:"opera",position:op.s,opera:op};
 const eva=phase==="research"?evaSceneAt(p,age,w.W):null;
 if(eva)return {key:"eva:"+eva.begin,reel:eva.kind==="slide"?"rag":eva.style==="modern"?"campus":"waltz",position:eva.s,eva};
 const pirate=phase==="research"?pirateSceneAt(p,age,w.W):null;
 if(pirate)return {key:"pirate:"+pirate.begin,reel:pirate.battle?"suspense":"march",position:age-pirate.begin,pirate};
 const banana=phase==="research"?bananaSceneAt(p,age):null;
 const adam=phase==="research"?adamSceneAt(p,age,w.W):null;
 if(banana||adam){const e=banana||adam;return {key:"visitor:"+e.begin,reel:banana?.kind==="butterflies"?"waltz":"rag",position:age-e.begin,banana,adam};}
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
 if(inc("rocket")||inc("fireworks"))out.push("impact");
 if(inc("returns"))out.push("touchdown");
 if(inc("rescued"))out.push("rescue");
 if(inc("breakthroughs"))out.push("idea");
 if(inc("accepted"))out.push("applause");
 if(inc("revisions"))out.push("revision");
 if(inc("drinks"))out.push("clink");
 if(w.phase==="countdown"&&(previous.phase!=="countdown"||Math.ceil(w.ignition-w.age)!==Math.ceil(previous.ignition-previous.age)))out.push("countdown");
 if(w.phase==="delivery"&&previous.phase!=="delivery")out.push("doorbell");
 if(w.phase==="landing"&&previous.phase!=="landing")out.push("reentry");
 if(sameScene){
   const a=previous.position,b=scene.position;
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
 let ctx=null,master=null,bus=null,limiter=null,noise=null,enabled=false,disposed=false,epoch=0;
 let prev=null,sceneKey="",lastPiano=-1,lastOrch=-1,lastTenor=-1,lastFx=new Map(),quiet=false;
 const active=new Set(), waves=new Map();
 const MIN=.0001;
 function reset(){prev=null;sceneKey="";lastPiano=-1;lastOrch=-1;lastTenor=-1;lastFx.clear();}
 function stopNodes(){
   for(const voice of [...active])voice.stop();
   active.clear();reset();
 }
 function create(){
   ctx=new AudioContext();
   master=ctx.createGain();master.gain.value=0;
   bus=ctx.createGain();bus.gain.value=.65;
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
 function piano(n,amp,d,offset=0){
   const t=ctx.currentTime+.008+offset,osc=[],nodes=[],f=hz(n);
   // Stretched partials, short hammer attack, faster high partial decay,
   // lightly detuned unison. A mellow felt-upright colour.
   const amplitudes=[1,.51,.28,.13,.075,.035];
   for(let i=0;i<amplitudes.length;i++){
     const k=i+1;if(f*k>9500)break;
     const o=oscillator("sine",f*k*Math.sqrt(1+.00021*k*k)),g=ctx.createGain(),length=Math.min(d+.34,(d+.34)/(1+i*.36));
     g.gain.setValueAtTime(MIN,t);g.gain.exponentialRampToValueAtTime(.046*amp*amplitudes[i],t+.006);
     g.gain.exponentialRampToValueAtTime(Math.max(MIN,.015*amp*amplitudes[i]),t+.045);
     g.gain.exponentialRampToValueAtTime(MIN,t+Math.max(.09,length));
     o.connect(g);g.connect(bus);o.start(t);osc.push(o);nodes.push(g);
   }
   voiceGroup(osc,nodes,t+d+.36);
 }
 function harp(n,amp,d,offset=0){
   const t=ctx.currentTime+.008+offset,f=hz(n),osc=[],nodes=[];
   // A plucked string: quick attack, long fundamental and shorter
   // octaves. Offset the upper partials to soften the leading transient.
   for(const [k,v] of [[1,1],[2,.29],[3,.17],[4,.07]]){
     const o=oscillator("sine",f*k),g=ctx.createGain(),len=d*(1+.3/k);
     envelope(g,t,.009,len,amp*v,.12);o.connect(g);g.connect(bus);o.start(t);osc.push(o);nodes.push(g);
   }
   voiceGroup(osc,nodes,t+d*1.3+.02);
 }
 function bowed(n,amp,d,offset=0,cello=false){
   const t=ctx.currentTime+.008+offset,o=oscillator("sawtooth",hz(n)),f=ctx.createBiquadFilter(),g=ctx.createGain(),v=oscillator("sine",5.5),vg=ctx.createGain();
   f.type="lowpass";f.frequency.value=cello?950:1900;f.Q.value=.4;vg.gain.value=cello?6:9;v.connect(vg);vg.connect(o.detune);
   envelope(g,t,.075,d,amp,.14);o.connect(f);f.connect(g);g.connect(bus);o.start(t);v.start(t);voiceGroup([o,v],[f,g,vg],t+d+.02);
 }
 // Additive spectral envelope: a glottal source with vowel formants and
 // singer's formant (2.7–3.2 kHz). Vibrato blooms after the onset.
 const vowels={ah:[760,1180,2520],oh:[470,870,2550],eh:[510,1850,2600]};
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
 function tenor(n,vowel,d,amp,elapsed=0){
   const t=ctx.currentTime+.008,len=Math.max(.12,d-elapsed),o=oscillator("sine",hz(n)),g=ctx.createGain(),v=oscillator("sine",5.65),vg=ctx.createGain(),soft=ctx.createBiquadFilter(),body=ctx.createBiquadFilter();
   o.setPeriodicWave(vowelWave(n,vowel));soft.type="lowpass";soft.frequency.value=5600;body.type="peaking";body.frequency.value=3100;body.Q.value=1.2;body.gain.value=2;
   o.detune.setValueAtTime(-23,t);o.detune.linearRampToValueAtTime(2,t+.085);vg.gain.setValueAtTime(4,t);vg.gain.linearRampToValueAtTime(29,t+Math.min(.36,len*.6));
   v.connect(vg);vg.connect(o.detune);o.connect(soft);soft.connect(body);body.connect(g);g.connect(bus);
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
 function sweep(a,b,kind,amp,d,offset=0){
   const t=ctx.currentTime+.008+offset,o=oscillator(kind,a),g=ctx.createGain();
   o.frequency.setValueAtTime(a,t);o.frequency.exponentialRampToValueAtTime(b,t+d);
   envelope(g,t,.018,d,amp);o.connect(g);g.connect(bus);o.start(t);voiceGroup([o],[g],t+d+.01);
 }
 function effect(name){
   const time=ctx.currentTime,wait={firework:.25,impact:.22,hammer:.32,cannon:.17,clink:.15,idea:1,launch:2}[name]||.12;
   if(time-(lastFx.get(name)??-Infinity)<wait)return;
   lastFx.set(name,time);
   switch(name){
    case "launch":
      soundNoise(4.5,.30,{startHz:130,endHz:450,attack:.55});
      soundNoise(3.4,.11,{startHz:700,endHz:160,type:"bandpass",attack:.4});
      sweep(43,78,"triangle",.09,3.8);break;
    case "reentry":soundNoise(2.6,.17,{startHz:1300,endHz:140,type:"bandpass",attack:.3});sweep(110,43,"triangle",.06,2.2);break;
    case "firework":soundNoise(.48,.15,{startHz:2400,endHz:320});soundNoise(.19,.035,{startHz:5800,endHz:900,offset:.09});break;
    case "impact":case "cannon":soundNoise(.65,.23,{startHz:580,endHz:70});sweep(83,34,"sine",.11,.45);break;
    case "touchdown":soundNoise(.9,.19,{startHz:330,endHz:75,attack:.035});sweep(75,38,"triangle",.095,.7);break;
    case "countdown":tone(84,"sine",.042,.12);break;
    case "hammer":soundNoise(.13,.095,{startHz:2600,endHz:1250,type:"bandpass",q:1.5});tone(70,"triangle",.035,.10);break;
    case "slide":soundNoise(1.7,.10,{startHz:340,endHz:2400,type:"bandpass",attack:.17});sweep(600,180,"sine",.032,1.55);break;
    case "slip":sweep(660,95,"triangle",.076,.65);soundNoise(.18,.1,{startHz:460,endHz:190,offset:.57});break;
    case "doorbell":tone(76,"triangle",.06,.35);tone(72,"triangle",.045,.4,.18);break;
    case "clink":tone(87,"sine",.045,.19);tone(94,"sine",.025,.15,.035);break;
    case "rescue":case "sparkle":case "idea":
      [72,76,79,84].forEach((n,i)=>piano(n,.55,.5,i*.075));break;
    case "revision":[69,65,61].forEach((n,i)=>piano(n,.55,.4,i*.14));break;
    case "applause":
      for(let i=0;i<9;i++)soundNoise(.12,.085,{startHz:1850+i*83,endHz:900,type:"bandpass",q:.7,offset:i*.123+(i%3)*.035});break;
   }
 }
 function update(w){
   if(!enabled||disposed||!ctx||ctx.state!=="running")return;
   const scene=soundSceneAt(w),key=w.volume+":"+w.version+":"+scene.key;
   const same=key===sceneKey;
   const cues=effectCues(prev,w,scene,same);
   if(!same){ // Cut the previous score, especially piano → opera and back.
     stopNodes();sceneKey=key;
   }
   if(scene.reel==="opera"){
     const orch=orchestraScoreAt(scene.position);
     if(orch&&orch.id!==lastOrch){
       lastOrch=orch.id;
       // Robotic violin + cello, a picked harp and resonant timpani.
       bowed(orch.melody,.031, .46,0,false);
       if(orch.accent){bowed(orch.root-12,.056,.97,0,true);sweep(hz(orch.root-12),hz(orch.root-13),"sine",.063,.45);}
       if(orch.id%2===0)orch.chord.forEach((n,i)=>harp(n+12,.029,.55,i*.065));
       else harp(orch.root+19,.021,.52);
     }
     const v=tenorScoreAt(scene.position);
     if(v&&v.id!==lastTenor){
       lastTenor=v.id;const elapsed=scene.position-v.start;
       if(v.duration-elapsed>.12)tenor(v.note,v.vowel,v.duration,v.dynamic,elapsed);
     }
   }else{
     const score=pianoScoreAt(scene.reel,scene.position);
     if(score&&score.id!==lastPiano){
       lastPiano=score.id;
       score.notes.forEach(n=>piano(n.midi,n.amp,n.duration,n.offset));
     }
   }
   for(const name of cues)effect(name);
   prev={t:w.t,age:w.age,phase:w.phase,ignition:w.ignition,position:scene.position,stats:{...w.stats}};
 }
 return {get enabled(){return enabled;},get supported(){return !!AudioContext;},enable,disable,pause,close,update,
   setDucked(value){if(quiet===value)return;quiet=value;if(enabled)gainNow(value?.54:.85,.08);}};
}
