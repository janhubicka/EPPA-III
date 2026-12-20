import assert from "node:assert/strict";
import {createLaunchSound,pianoScoreAt,tenorScoreAt,orchestraScoreAt,effectCues,soundSceneAt} from "./eppa-launch-sound.mjs";
import {simulation} from "./eppa-launch.mjs";

// A real-time simulation must remain deterministically silent unless enabled.
for(const reel of ["night","march","suspense","triumph","campus","waltz","rag","landing"]){
 for(let t=0;t<45;t+=.037){
  const x=pianoScoreAt(reel,t);
  assert(x.notes.length>=2&&x.notes.every(n=>Number.isFinite(n.midi)&&n.midi>=24&&n.midi<=100&&n.amp>0&&n.duration>0));
 }
}
assert.equal(tenorScoreAt(8.99),null);
assert.equal(tenorScoreAt(27),null);
assert.equal(orchestraScoreAt(2),null);
assert.equal(orchestraScoreAt(31),null);
assert(tenorScoreAt(10.9).note>tenorScoreAt(9.1).note);
assert(orchestraScoreAt(27).coda);
const scenes=["launch","eva-palace","eva-modern","eva-slide","pirate-solve","bananas","butterflies","pinsker-opera","accept","revise","coffee","adam-party"];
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
 const expected={launch:["countdown","launch","firework"],"eva-palace":["hammer","idea"],"eva-modern":["hammer","idea"],"eva-slide":["hammer","slide","clink"],"pirate-solve":["cannon"],bananas:["slip"],butterflies:["sparkle"],"pinsker-opera":["applause"],accept:["applause"],revise:["revision","reentry","touchdown"]}[name]||[];
 for(const cue of expected)assert(heard.has(cue),name+" lacks "+cue);
 if(name==="pinsker-opera"){assert(reels.has("opera")&&tenor.size===15);}
}
const w=simulation(800,700,2);
let constructed=0,started=0,stopped=0,closed=0,waves=0;
const audioParam=()=>({value:0,setValueAtTime(v,t){assert(Number.isFinite(v)&&Number.isFinite(t));this.value=v;},exponentialRampToValueAtTime(v,t){assert(Number.isFinite(v)&&v>0&&Number.isFinite(t));this.value=v;},linearRampToValueAtTime(v,t){assert(Number.isFinite(v)&&Number.isFinite(t));this.value=v;},cancelScheduledValues(){}});
const node=()=>({gain:audioParam(),frequency:audioParam(),Q:audioParam(),detune:audioParam(),threshold:audioParam(),knee:audioParam(),ratio:audioParam(),attack:audioParam(),release:audioParam(),connect(){},disconnect(){},setPeriodicWave(){waves++;},start(){started++;},stop(t){if(t===undefined)stopped++;}});
class FakeAudio{
 constructor(){constructed++;this.currentTime=0;this.state="suspended";this.destination=node();this.sampleRate=8000;}
 createGain(){return node();} createDynamicsCompressor(){return node();} createOscillator(){return node();} createBufferSource(){return node();}createBiquadFilter(){return node();}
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
console.log("Original soundtrack: eight piano reels, timed tenor/orchestra, synchronized scenes, silent-by-default, mute, pause, re-enable and cleanup verified.");
