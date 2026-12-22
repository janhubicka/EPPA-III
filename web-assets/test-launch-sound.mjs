import assert from "node:assert/strict";
import {createLaunchSound,pianoScoreAt,scoreMood,blendScoreMood,scoreCrossfade,fireworkBassAt,SCORE_BEAT,tenorScoreAt,orchestraScoreAt,effectCues,soundSceneAt} from "./eppa-launch-sound.mjs";
import {HONZA_START,SONG_START,christmasCoffeeCues} from "./eppa-launch-christmas.mjs";
import {simulation} from "./eppa-launch.mjs";

// A real-time simulation must remain deterministically silent unless enabled.
for(const reel of ["night","march","suspense","triumph","campus","waltz","rag","landing"]){
 for(let t=0;t<45;t+=.037){
  const x=pianoScoreAt(reel,t);
  assert(x.notes.length>=1&&x.notes.every(n=>Number.isFinite(n.midi)&&n.midi>=24&&n.midi<=100&&n.amp>0&&n.duration>0));
 }
}
assert.equal(tenorScoreAt(8.99),null);
assert.equal(tenorScoreAt(27),null);
assert.equal(orchestraScoreAt(2),null);
assert.equal(orchestraScoreAt(31),null);
assert(tenorScoreAt(10.9).note>tenorScoreAt(9.1).note);
assert(orchestraScoreAt(27).coda);
const scenes=["launch","eva-palace","eva-modern","eva-slide","pirate-solve","bananas","butterflies","pinsker-opera","accept","revise","coffee","adam-party","sofia-snow"];
for(const name of scenes){
 const w=simulation(800,700,17,name);let prev=null,lastSceneKey="",heard=new Set(),reels=new Set(),tenor=new Set();
 while(w.age<w.previewUntil){
  const scene=soundSceneAt(w);reels.add(scene.reel);
  if(scene.opera){
   const note=tenorScoreAt(scene.position);
   if(note)tenor.add(note.id);
  }
  for(const cue of effectCues(prev,w,scene,lastSceneKey===scene.key))heard.add(cue);
  prev={t:w.t,age:w.age,phase:w.phase,position:scene.position,stats:{...w.stats},ignition:w.ignition};lastSceneKey=scene.key;w.step(1/30);
 }
 const expected={launch:["countdown","launch","firework"],"eva-palace":["hammer","idea"],"eva-modern":["hammer","idea"],"eva-slide":["hammer","slide","clink"],"pirate-solve":["cannon"],bananas:["slip"],butterflies:["sparkle"],"sofia-snow":["snow-puff","snow-whistle"],"pinsker-opera":["applause"],accept:["applause"],revise:["revision","reentry","touchdown"]}[name]||[];
 for(const cue of expected)assert(heard.has(cue),name+" lacks "+cue);
 if(name==="adam-party")assert(reels.has("pushout"));
 if(name==="pinsker-opera"){assert(reels.has("opera")&&tenor.size===15);}
}
const w=simulation(800,700,2);
let constructed=0,started=0,stopped=0,closed=0,waves=0;
let recentContext=null;const oscillatorEvents=[];
const audioParam=()=>({value:0,setValueAtTime(v,t){assert(Number.isFinite(v)&&Number.isFinite(t));this.value=v;},exponentialRampToValueAtTime(v,t){assert(Number.isFinite(v)&&v>0&&Number.isFinite(t));this.value=v;},linearRampToValueAtTime(v,t){assert(Number.isFinite(v)&&Number.isFinite(t));this.value=v;},cancelScheduledValues(){},setTargetAtTime(v,t,k){assert(Number.isFinite(v)&&Number.isFinite(t)&&k>0);this.value=v;}});
const node=()=>({gain:audioParam(),frequency:audioParam(),Q:audioParam(),detune:audioParam(),threshold:audioParam(),knee:audioParam(),ratio:audioParam(),attack:audioParam(),release:audioParam(),connect(){},disconnect(){},setPeriodicWave(){waves++;},start(){started++;},stop(t){if(t===undefined)stopped++;}});
class FakeAudio{
 constructor(){constructed++;recentContext=this;this.currentTime=0;this.state="suspended";this.destination=node();this.sampleRate=8000;}
 createGain(){return node();} createDynamicsCompressor(){return node();} createOscillator(){const o=node(),start=o.start;o.start=function(t){oscillatorEvents.push({frequency:o.frequency.value,time:t,type:o.type});start.call(o,t);};return o;} createBufferSource(){return node();}createBiquadFilter(){return node();}
 createBuffer(c,n){return {getChannelData(){return new Float32Array(n);}};}createPeriodicWave(r,i){assert(r.length===i.length&&i.some(x=>x!==0));return {};}
 async resume(){this.state="running";}async close(){closed++;this.state="closed";}
}
const snd=createLaunchSound(FakeAudio);
snd.update(w);assert.equal(constructed,0);assert.equal(started,0);
assert(await snd.enable());snd.update(w);assert(started>0);const first=started;snd.update(w);assert.equal(started,first);
snd.pause();assert(stopped>0);snd.update(w);assert(started>first);
const op=simulation(800,700,2,"pinsker-opera");op.step(11);
snd.update(op);assert(waves>0,"tenor should have audible harmonic formants");
snd.disable();const disabled=started;snd.update(op);assert.equal(started,disabled);
assert(await snd.enable());snd.update(op);assert(started>disabled);
snd.close();assert.equal(closed,1);const after=started;snd.update(w);assert.equal(started,after);assert.equal(await snd.enable(),false);
assert.equal(await createLaunchSound(undefined).enable(),false);
// Every mood shares identical bar identifiers and beat positions.
const reels=["night","march","suspense","triumph","campus","waltz","rag","landing","opera"];
for(let t=0;t<42;t+=.071){
 const x=pianoScoreAt("night",t);
 for(const reel of reels){
  const y=pianoScoreAt(reel,t);
  assert.equal(x.id,y.id);assert.equal(x.bar,y.bar);assert.equal(x.beat,y.beat);assert.equal(y.unit,SCORE_BEAT/2);
 }
}
let m=scoreMood("night"),initial=m.energy;
for(let i=0;i<240;i++){
 const n=blendScoreMood(m,"triumph",1/120);
 assert(n.energy>=m.energy&&n.energy-m.energy<.02,"no abrupt dynamics");
 m=n;
}
assert(m.energy>initial+.55&&m.energy<1);
let old=scoreCrossfade(0);
for(let s=.01;s<=32;s+=.01){
 const x=scoreCrossfade(s);
 assert(Math.abs(x.opera-old.opera)<.02&&Math.abs(x.piano-old.piano)<.02);
 assert(Math.abs(x.piano*x.piano+x.opera*x.opera-1)<1e-8);
 old=x;
}
assert.equal(scoreCrossfade(12).opera,1);assert.equal(scoreCrossfade(32).piano,1);
// Change phase and version without resetting the audio engine. Verify
// active musical notes and launch effects are NOT abruptly stopped.
const continuous=createLaunchSound(FakeAudio);
assert(await continuous.enable());
const example={...Object.fromEntries(["W","research","stats","ignition","volume","version"].map(k=>[k,w[k]])),t:0,age:0,phase:"night"};
continuous.update(example);
const before=stopped;
for(let i=1;i<=120;i++){
 const phase=i<30?"night":i<60?"gather":i<90?"countdown":"celebration";
 continuous.update({...example,t:i/120,age:i/120,phase,version:i<90?1:2});
}
assert.equal(stopped,before,"scene transitions must not terminate ringing notes");
continuous.close();
console.log("Continuous original soundtrack: common beat grid, recurring harmonic phrase, interpolated mood dynamics, equal-power opera transitions, timed tenor and effects, silent-by-default and lifecycle verified.");

// Fireworks follow the underlying chords, with a timed musical response.
assert.equal(fireworkBassAt(-1,1),null);
assert.equal(fireworkBassAt(1,1.5),null);
assert.deepEqual([1,2,3,4].map(n=>fireworkBassAt(.1,n).note),[36,43,40,48]);
const expectedChords=[[0,4,7,11],[11,2,7,11],[9,0,4,7],[4,11,4,7],[5,0,4,9],[4,0,7,0],[2,5,9,0],[7,2,5,11],[0,4,7,0],[4,11,8,2],[9,0,4,9],[5,0,5,9],[2,5,9,0],[7,2,5,11],[0,4,7,0],[7,2,5,11]];
for(let t=0;t<66;t+=.037)for(let i=1;i<=4;i++){
 const hit=fireworkBassAt(t,i);
 assert(hit.note>=36&&hit.note<=59&&hit.answer>=48&&hit.answer<=59);
 assert(expectedChords[Math.floor(t/2)%16].includes(hit.note%12));
 assert(expectedChords[Math.floor((t+hit.delay+1e-8)/2)%16].includes(hit.answer%12));
 assert(hit.delay>=.115-1e-8&&hit.delay<=.365+1e-8);
 assert(Math.abs((t+hit.delay)/(SCORE_BEAT/2)-Math.round((t+hit.delay)/(SCORE_BEAT/2)))<1e-8);
}
for(let t=6;t<=27;t+=.031){
 const hit=fireworkBassAt(t+100,1,t);
 assert(orchestraScoreAt(t).chord.some(n=>n%12===hit.note%12));
 assert(orchestraScoreAt(t+hit.delay).chord.some(n=>n%12===hit.answer%12));
}
// Check the actual instruments, not only the score: sustained pitched
// fundamental and harmonics, then a different note on the next eighth.
const bass=createLaunchSound(FakeAudio);
const burstWorld={...example,stats:{...example.stats,bursts:0,vertexPops:0}};
assert(await bass.enable());bass.update(burstWorld);
const eventStart=oscillatorEvents.length;recentContext.currentTime=.1;
bass.update({...burstWorld,t:.1,age:.1,stats:{...burstWorld.stats,bursts:1}});
const events=oscillatorEvents.slice(eventStart);
const f=n=>440*2**((n-69)/12),cue=fireworkBassAt(.1,1);
for(const [note,offset] of [[cue.note,0],[cue.answer,cue.delay]])for(let k=1;k<=4;k++){
 assert(events.some(o=>o.type==="sine"&&Math.abs(o.frequency-f(note)*k)<1e-8&&Math.abs(o.time-(.108+offset))<1e-8));
}
const vertexStart=oscillatorEvents.length;recentContext.currentTime=.35;
bass.update({...burstWorld,t:.35,age:.35,stats:{...burstWorld.stats,bursts:1,vertexPops:1}});
const vertex=fireworkBassAt(.35,1).answer;
assert(oscillatorEvents.slice(vertexStart).some(o=>o.type==="sine"&&Math.abs(o.frequency-f(vertex))<1e-8&&Math.abs(o.time-.358)<1e-8));
bass.disable();const mutedEvents=oscillatorEvents.length;
bass.update({...burstWorld,t:.5,age:.5,stats:{...burstWorld.stats,bursts:2,vertexPops:2}});
assert.equal(oscillatorEvents.length,mutedEvents);bass.close();
console.log("Firework bass: chord tones, rhythmic answers, actual low harmonics, vertex accents and mute verified.");
for(const [time,kind] of [[27,'voice'],[48,'guitar'],[65,'cello'],[83,'clarinet'],[HONZA_START,'bad-voice'],[SONG_START,'ai-voice']]){
 const festive=createLaunchSound(FakeAudio);const before=started;
 festive.updateChristmas(time);assert.equal(started,before);
 assert(await festive.enable());recentContext.currentTime=time;festive.updateChristmas(time);assert(started>before,kind);
 if(kind==='guitar'||kind==='bad-voice'||kind==='cello')assert(waves>0,'voice formants');
 const active=started;festive.updateChristmas(time);assert.equal(started,active,'duplicate note '+kind);
 festive.pause();assert(stopped>0);
 festive.disable();festive.updateChristmas(time+1);assert.equal(started,active);
 festive.close();
}
// A real scheduler dispatches three voices at Sofia’s opening, and the
// pitched espresso beeps at each tonic return, with no duplicate cue.
const cafe=createLaunchSound(FakeAudio);assert(await cafe.enable());
let priorOsc=oscillatorEvents.length;recentContext.currentTime=65;cafe.updateChristmas(65);
assert(oscillatorEvents.slice(priorOsc).some(o=>Math.abs(o.frequency-f(67))<1e-8));
assert(oscillatorEvents.slice(priorOsc).some(o=>Math.abs(o.frequency-f(48))<1e-8));
assert(oscillatorEvents.slice(priorOsc).some(o=>Math.abs(o.frequency-f(64))<1e-8));
for(const cue of christmasCoffeeCues()){
 priorOsc=oscillatorEvents.length;
 recentContext.currentTime=cue.time;cafe.updateChristmas(cue.time);
 assert(oscillatorEvents.slice(priorOsc).some(o=>o.type==='sine'&&Math.abs(o.frequency-f(cue.note+24))<1e-8));
 const count=started;cafe.updateChristmas(cue.time);assert.equal(started,count);
}
cafe.close();
console.log("Christmas vocal synthesis, guitar, cello, family choir, pitched espresso, clarinet, finale, no duplicate notes and mute/close verified.");

// An explicit transition stops the ordinary soundtrack and then starts the
// solo. The original AI carol uses actual synthesized singing formants.
const christmas=createLaunchSound(FakeAudio);
assert(await christmas.enable());christmas.update(w);
const priorStops=stopped, priorWaves=waves;
christmas.updateChristmas(SONG_START);
assert(stopped>priorStops);assert(waves>priorWaves);
christmas.close();

// During the real opening, the old notes are allowed to finish, the
// resolving piano chord sounds, and only then do the festive bells enter.
const handoff=createLaunchSound(FakeAudio);
assert(await handoff.enable());handoff.update(w);
const ringing=stopped,original=started;handoff.updateChristmas(0);
assert.equal(stopped,ringing);assert(started>original,'cadence scheduled');
const cadence=started;recentContext.currentTime=1.5;handoff.updateChristmas(1.5);
assert.equal(started,cadence);assert.equal(stopped,ringing);
recentContext.currentTime=2.8;handoff.updateChristmas(2.8);
assert(stopped>ringing);
recentContext.currentTime=3;handoff.updateChristmas(3);
assert(started>cadence,'festive bells after cadence');
handoff.close();
