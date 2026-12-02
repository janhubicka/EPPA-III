// An original four-chord, 32-beat chiptune. WebAudio only, no media downloads.
const melody=[
  76,79,81,79,76,72,74,76, 77,81,84,81,79,77,74,72,
  74,77,81,84,81,77,76,74, 71,74,79,83,81,79,74,71,
  76,79,84,88,84,81,79,76, 77,81,84,86,84,81,77,74,
  74,77,81,86,81,77,74,72, 71,74,79,83,79,74,71,74
];
const chords=[[48,55,60,64],[53,60,65,69],[50,57,62,65],[43,55,59,62]];
// Original miniature in A minor, with a classical broken-chord accompaniment.
// It is not a recording or a quotation from an existing composition.
export const PIANO_PHRASE=[
  [69,72,76,81,76,72,71,72],[65,69,72,77,76,72,69,72],
  [67,71,74,79,77,74,71,74],[64,68,71,76,74,71,68,71],
  [69,72,76,84,81,76,72,76],[65,69,72,81,77,72,69,72],
  [62,65,69,77,76,74,71,68],[69,72,76,81,76,72,69,57]
];
const pianoBass=[[45,52,57],[41,48,53],[43,50,55],[40,47,52],[45,52,57],[41,48,53],[38,45,50],[45,52,57]];
const hz=m=>440*Math.pow(2,(m-69)/12);
export class ArcadeMusic{
  constructor(){this.ctx=null;this.master=null;this.music=null;this.effects=null;this.noise=null;this.muted=true;this.active=false;this.next=0;this.tickIndex=0;this.wave=1;this.recital=false;this.pianoIndex=0;}
  async enable(){
    try{
      if(!this.ctx){
        const AC=globalThis.AudioContext||globalThis.webkitAudioContext;if(!AC)return false;
        this.ctx=new AC();this.master=this.ctx.createGain();this.music=this.ctx.createGain();this.effects=this.ctx.createGain();
        this.music.gain.value=.48;this.effects.gain.value=.65;this.master.gain.value=0;
        this.music.connect(this.master);this.effects.connect(this.master);this.master.connect(this.ctx.destination);
        const length=Math.floor(this.ctx.sampleRate*.2);this.noise=this.ctx.createBuffer(1,length,this.ctx.sampleRate);
        let seed=1234567;const out=this.noise.getChannelData(0);for(let i=0;i<length;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;out[i]=seed/2147483648-1;}
      }
      if(this.ctx.state==='suspended')await this.ctx.resume();
      this.muted=false;this.level();this.next=this.ctx.currentTime+.06;return true;
    }catch{return false;}
  }
  level(){if(!this.ctx)return;const t=this.ctx.currentTime;this.master.gain.cancelScheduledValues(t);this.master.gain.setTargetAtTime(this.muted||!this.active?0:.18,t,.025);}
  mute(on){this.muted=!!on;this.level();if(this.ctx&&!on)this.next=this.ctx.currentTime+.04;}
  play(on){this.active=!!on;this.level();if(on&&this.ctx)this.next=this.ctx.currentTime+.04;}
  setWave(n){this.wave=n||1;}
  setRecital(on){on=!!on;if(on===this.recital)return;this.recital=on;if(on)this.pianoIndex=0;if(this.ctx)this.next=this.ctx.currentTime+.06;}
  tone(m,t,d=.10,type='square',volume=.1,bus=this.music,end=null){
    if(!this.ctx)return;const o=this.ctx.createOscillator(),g=this.ctx.createGain();
    o.type=type;o.frequency.setValueAtTime(hz(m),t);if(end!==null)o.frequency.exponentialRampToValueAtTime(hz(end),t+d*.8);
    g.gain.setValueAtTime(.0001,t);g.gain.linearRampToValueAtTime(volume,t+.008);g.gain.exponentialRampToValueAtTime(.0001,t+d);
    o.connect(g);g.connect(bus);o.start(t);o.stop(t+d+.02);
  }
  hiss(t,d=.045,volume=.07,bus=this.music,frequency=4200){
    if(!this.ctx||!this.noise)return;const o=this.ctx.createBufferSource(),g=this.ctx.createGain(),f=this.ctx.createBiquadFilter();o.buffer=this.noise;f.type='highpass';f.frequency.value=frequency;
    g.gain.setValueAtTime(volume,t);g.gain.exponentialRampToValueAtTime(.0001,t+d);o.connect(f);f.connect(g);g.connect(bus);o.start(t);o.stop(t+d);
  }
  // Additive piano-like timbre: a percussive attack, decaying fundamental,
  // and progressively shorter higher partials. Distinct from square waves.
  piano(m,t,d=.85,volume=.2){
    if(!this.ctx)return;
    for(const [ratio,strength,decay] of [[1,1,1],[2,.27,.54],[3,.12,.34],[4.006,.045,.22]]){
      const o=this.ctx.createOscillator(),g=this.ctx.createGain(),end=t+Math.max(.09,d*decay);
      o.type='sine';o.frequency.setValueAtTime(hz(m)*ratio,t);g.gain.setValueAtTime(.0001,t);
      g.gain.linearRampToValueAtTime(volume*strength,t+.009);
      g.gain.exponentialRampToValueAtTime(.0001,end);
      o.connect(g);g.connect(this.music);o.start(t);o.stop(end+.02);
    }
  }
  pianoTick(t){
    const i=this.pianoIndex++%64,bar=Math.floor(i/8),beat=i%8;
    this.piano(PIANO_PHRASE[bar][beat],t,beat===7?1.15:.72,.23);
    if(beat%2===0)this.piano(pianoBass[bar][Math.floor(beat/2)%3],t,1.05,.17);
  }
  tick(){
    if(!this.ctx||this.muted||!this.active||this.ctx.state!=='running')return;
    const now=this.ctx.currentTime;if(this.next<now-.2)this.next=now+.04;
    const d=this.recital?60/112/2:60/Math.min(184,132+this.wave*4)/2;
    let limit=8;
    while(this.next<now+.17&&limit-->0){
      if(this.recital){this.pianoTick(this.next);this.next+=d;continue;}
      const i=this.tickIndex++%melody.length,t=this.next,ch=chords[Math.floor(i/8)%4];
      this.tone(melody[i],t,d*.72,'square',.095);
      if(i%2===0)this.tone(ch[(i/2)%2|0],t,d*1.65,'triangle',.24);
      this.tone(ch[2+(i%2)],t+.018,d*.35,'square',.028);
      if(i%4===0)this.tone(31,t,.08,'sine',.28,this.music,22);
      if(i%4===2)this.hiss(t,.075,.11,this.music,1100);else this.hiss(t,.027,.035);
      this.next+=d;
    }
  }
  sfx(e){
    if(!this.ctx||this.muted||!this.active||this.ctx.state!=='running')return;
    // Preserve the character of Chris's piano concert.
    if(this.recital&&['swing','hit','kill','dash','wake','idea'].includes(e.type))return;
    const t=this.ctx.currentTime;
    const note=(m,d=.10,end=null,delay=0,v=.14)=>this.tone(m,t+delay,d,'square',v,this.effects,end);
    switch(e.type){
      case 'swing':this.hiss(t,.045,.095,this.effects,2000);note(64,.055,45);break;
      case 'kill':note(76,.06,84);note(88,.09,null,.052);break;
      case 'hit':note(43,.07,36);break;
      case 'dash':note(57,.11,81);break;
      case 'hurt':note(45,.17,30);this.hiss(t,.11,.11,this.effects,500);break;
      case 'split':note(71,.09,64);note(65,.10,56,.08);break;
      case 'pair':note(40,.18,29);note(47,.15,null,.09);break;
      case 'wake':case 'pickup': [60,64,67,72].forEach((m,i)=>note(m,.09,null,i*.055,.13));break;
      case 'idea':[72,79,84,91].forEach((m,i)=>note(m,.18,null,i*.07,.10));break;
      case 'beerStop':[67,72,76].forEach((m,i)=>note(m,.09,null,i*.045,.1));break;
      case 'beerSpawn':note(55,.15,67);break;
      case 'overtime':note(48,.15,72);note(76,.12,null,.12);break;
      case 'hangover':note(57,.23,33);break;
      case 'recital':case 'recitalEnd':break;
      case 'bonk':note(46,.13,28);note(38,.14,24,.09);break;
      case 'clear':[72,76,79,84,88].forEach((m,i)=>note(m,.15,null,i*.085,.15));break;
      case 'gameover':[67,65,62,60,55].forEach((m,i)=>note(m,.21,null,i*.16,.10));break;
    }
  }
}
