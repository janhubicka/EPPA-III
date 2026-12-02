// Deterministic game simulation. No DOM, audio, network or catalogue access.
// The graph constructors are mathematical; the invasion is entirely fictional.
export const WIDTH=480,HEIGHT=300,MAX_ENEMIES=32;
export const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
const TAU=Math.PI*2;
const ring=(n,r=1,phase=-Math.PI/2)=>Array.from({length:n},(_,i)=>[r*Math.cos(phase+TAU*i/n),r*Math.sin(phase+TAU*i/n)]);
const grid=(a,b)=>Array.from({length:a*b},(_,i)=>[(i%b-(b-1)/2)*2/Math.max(1,b-1),(Math.floor(i/b)-(a-1)/2)*2/Math.max(1,a-1)]);
const pop=x=>{let n=0;while(x){n+=x&1;x>>>=1;}return n;};
function graph(name,n,adj,points=ring(n)){
  const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adj(i,j))edges.push([i,j]);
  const neighbours=Array.from({length:n},()=>[]);for(const [u,v] of edges){neighbours[u].push(v);neighbours[v].push(u);}
  return {name,n,edges,neighbours,points};
}
const choose=(n,k)=>{const a=[];function go(s,i){if(s.length===k){a.push(s);return;}for(let j=i;j<n;j++)go([...s,j],j+1);}go([],0);return a;};
const intersect=(a,b)=>a.filter(x=>b.includes(x)).length;
const binaryEven=Array.from({length:32},(_,i)=>i).filter(i=>pop(i)%2===0);
const eLines=[...Array.from({length:6},(_,i)=>['E',i]),...Array.from({length:6},(_,i)=>['Q',i]),...choose(6,2).map(p=>['L',...p])];
function schlafliAdjacent(a,b){
  if(a[0]===b[0]&&a[0]!=='L')return true;
  if(a[0]!=='L'&&b[0]!=='L')return a[1]===b[1];
  if(a[0]==='L'&&b[0]==='L')return intersect(a.slice(1),b.slice(1))===1;
  return a[0]==='L'?!a.slice(1).includes(b[1]):!b.slice(1).includes(a[1]);
}
export function cliqueCover(s,t,matching=true,layers=2){
  return graph((layers===3?'Triple':'Clique')+' cover '+s+'×'+t,layers*s*t,(u,v)=>{
    const l=Math.floor(u/(s*t)),L=Math.floor(v/(s*t)),i=Math.floor(u/t)%s,j=Math.floor(v/t)%s,a=u%t,b=v%t;
    return l===L?i===j:i!==j||(matching?a===b:a!==b);
  },Array.from({length:layers*s*t},(_,u)=>{
    const l=Math.floor(u/(s*t)),i=Math.floor(u/t)%s,a=u%t;
    return [((i+.5)/s*2-1)+(a-(t-1)/2)*.22,(l/(layers-1)*2-1)*.86];
  }));
}
const subsets=choose(5,2);
const j63=choose(6,3);
export const GRAPHS={
  wagner:graph('Wagner',8,(a,b)=>[1,4,7].includes(b-a)),
  prism:graph('Pentagonal prism',10,(a,b)=>Math.floor(a/5)===Math.floor(b/5)?[1,4].includes(b-a):b-a===5,[...ring(5),...ring(5,.49)]),
  clebsch:graph('Clebsch',16,(a,b)=>pop(binaryEven[a]^binaryEven[b])===4,[...ring(8),...ring(8,.48)]),
  schlafli:graph('Schläfli',27,(a,b)=>schlafliAdjacent(eLines[a],eLines[b]),[...ring(6),...ring(6,.71,0),...ring(15,.39)]),
  rook:graph('Rook R₄',16,(a,b)=>a%4===b%4||Math.floor(a/4)===Math.floor(b/4),grid(4,4)),
  johnson:graph('Johnson J(6,3)',20,(a,b)=>intersect(j63[a],j63[b])===2,[...ring(10),...ring(10,.52)]),
  cover:cliqueCover(2,3,true),
  anticover:cliqueCover(2,3,false),
  triple:cliqueCover(2,2,true,3),
  petersen:graph('Petersen',10,(a,b)=>intersect(subsets[a],subsets[b])===0),
  rook3:graph('Rook R₃',9,(a,b)=>a%3===b%3||Math.floor(a/3)===Math.floor(b/3),grid(3,3)),
  paley:graph('Paley P₉',9,(a,b)=>{
    // The Paley graph of order 9 is isomorphic to the 3×3 rook graph.
    return a%3===b%3||Math.floor(a/3)===Math.floor(b/3);
  },grid(3,3))
};
export function inducedGraph(g,vertices,name){
  const vs=[...vertices].sort((a,b)=>a-b);
  return graph(name,vs.length,(i,j)=>g.neighbours[vs[i]].includes(vs[j]),ring(vs.length));
}
export function subconstituents(g,pivot=0){
  const N=g.neighbours[pivot],D=Array.from({length:g.n},(_,i)=>i).filter(i=>i!==pivot&&!N.includes(i));
  return [inducedGraph(g,N,'1st subconstituent'),inducedGraph(g,D,'2nd subconstituent')].filter(g=>g.n>0);
}
// Genuine graph operations. They illustrate Peter's fictional breakthroughs,
// not the assertion that these operations preserve EPPA occupancy.
export function complementGraph(g){
  return graph('Complement of '+g.name,g.n,(a,b)=>!g.neighbours[a].includes(b),g.points);
}
export function switchAtVertex(g,pivot=0){
  const N=new Set(g.neighbours[pivot]);
  return graph('Switched '+g.name,g.n,(a,b)=>g.neighbours[a].includes(b)!==(N.has(a)!==N.has(b)),g.points);
}
export const IDEAS=[
  {id:'switch',name:'Seidel switching',line:'PETER: SWITCH THE POINT OF VIEW!',description:'Switch at a vertex. The graph changes, and its evolution freezes.'},
  {id:'complement',name:'Look at the complement',line:'PETER: WHAT ABOUT THE COMPLEMENT?',description:'Turn edges into nonedges. Weaker graphs and a longer axe reach.'},
  {id:'local',name:'A beautiful local structure',line:'PETER: LOOK AT THE SUBCONSTITUENTS!',description:'Focus on an actual induced subconstituent; dissolve SRG partnerships.'}
];
// Mathematical references checked against the manuscript's classification,
// Definition 1.6, switching classes and subconstituent argument.
// The punchlines are fictional, and do not assert new EPPA theorems.
const CASE_QUIPS={
  wagner:{ref:'Theorem 1.2 (4a)',href:'classification.html#case-4a',lines:['Two disjoint edges made the cut. The cube did not.','The exceptional 2×2 matrix has met its exceptional axe.']},
  prism:{ref:'Theorem 1.2 (4b)',href:'classification.html#case-4b',lines:['Two pentagons and a perfect matching. Imperfect survival.','The C₅ extends. Its prism has been extended into the floor.']},
  rook:{ref:'Theorem 1.2 (4h)',href:'classification.html#case-4h',lines:['R₃ plus an isolated vertex? The rook has resigned.','K₂ plus a two-edge path: an objection from the chess department.']},
  clebsch:{ref:'Theorem 1.2 (4i)',href:'classification.html#case-4i',lines:['Sixteen vertices, the O₅ obstruction. Sofia has a simpler certificate.','Five neighbours per vertex. Zero excuses per axe.']},
  johnson:{ref:'Theorem 1.2 (4j)',href:'classification.html#case-4j',lines:['A switching-equivalent Petersen! Try switching the axe off.','Twenty triples. Ten selected vertices. One decisive referee.']},
  schlafli:{ref:'Theorem 1.2 (4k)',href:'classification.html#case-4k',lines:['Twenty-seven lines, two obstructions, one axe.','The Schläfli graph has 27 vertices. Referee 2 requests fewer.']},
  cover:{ref:'Definition 1.6 · Case 3(b)',href:'classification.html#case-3b',lines:['X = M, Y = 1. The connection matrix requests a coffee break.','The matching is perfect. The alibi is not.']},
  anticover:{ref:'Definition 1.6 · Case 3(b)',href:'classification.html#case-3b',lines:['Antimatching on the diagonal. Anti-counterexample everywhere.','The diagonal blocks have been complemented. Their review has not.']},
  triple:{ref:'One-third census · three-layer covers',href:'classification.html#beyond-half',lines:['Three layers, one third. The induction is multiplying again!','The third layer was a radical idea. So is the axe.']}
};
const OTHER_QUIPS={
  sub:{ref:'Subconstituent induction · Section 6.1',href:'classification.html#beyond-half',lines:['κ(H) ≤ 1 + κ(H₁) + κ(H₂). There goes the smaller term.','Minimal counterexample? Sofia has made it smaller.','Neighbourhood or non-neighbourhood? Both are now under review.']},
  paired:{ref:'Rank-three subconstituent analysis · Sections 6–7',href:'classification.html#beyond-half',lines:['The (v,k,λ,μ) parameters matched. The axe did not.','Table of possible SRGs: one less row.','Strongly regular. Weakly resistant.']},
  switch:{ref:'Switching classes · Section 2.4',href:'classification.html#case-3a',lines:['Peter switched the graph. Sofia switched off the argument.']},
  complement:{ref:'Complementation · Theorem 1.2',href:'classification.html',lines:['Up to complement. Down to zero counterexamples.']},
  local:{ref:'Subconstituent induction · Section 6.1',href:'classification.html#beyond-half',lines:['Without loss of generality, consider the smaller graph. Much smaller.']},
  general:{ref:'EPPA · partial automorphisms',href:'eppa.html',lines:['Every partial automorphism extends. Except the deadline.','The extension was not coherent with Sofia’s schedule.']}
};
export function proofQuip(e,serial){
  const q=(e.kind==='paired'||e.kind==='sub')?OTHER_QUIPS[e.kind]:
    (e.insight&&OTHER_QUIPS[e.insight])||CASE_QUIPS[e.family]||OTHER_QUIPS.general;
  return {ref:q.ref,href:q.href,text:q.lines[Math.abs(serial)%q.lines.length]};
}
export const POS={dbw:{x:52,y:53},honza:{x:428,y:53},reh:{x:165,y:36},little:{x:315,y:36},peter:{x:240,y:61},chris:{x:60,y:238}};
export const UPGRADES=[
  {id:'axe',name:'Axiom of choice',description:'Wider axe sweep, +10% reach.'},
  {id:'power',name:'Stronger induction',description:'+1 axe damage (up to 3).'},
  {id:'coffee',name:'Double espresso',description:'DBW stays awake 6 seconds longer.'},
  {id:'nap',name:'Coffee break',description:'Honza’s bonk buys 3 more seconds.'},
  {id:'boots',name:'Fast-track referee',description:'+12% movement speed.'},
  {id:'heal',name:'Revised proof',description:'Restore 2 proof hearts.'}
];
const distance=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
const rand=(s)=>{s.seed=(Math.imul(s.seed,1664525)+1013904223)>>>0;return s.seed/4294967296;};
function event(s,type,extra={}){s.events.push({type,...extra});if(s.events.length>80)s.events.shift();}
function say(s,text,x,y,color='#ffe197'){event(s,'text',{text,x,y,color});}
function award(s,amount){s.score+=Math.round(amount);}
function nextId(s){return ++s.serial;}
function chooseUpgradeOptions(s){
  const a=UPGRADES.filter(u=>u.id!=='power'||s.player.damage<3);
  for(let i=a.length-1;i>0;i--){const j=Math.floor(rand(s)*(i+1));[a[i],a[j]]=[a[j],a[i]];}
  return a.slice(0,3).map(u=>u.id);
}
export function createGame(seed=1,{practice=false}={}){
  return {seed:seed>>>0,practice:!!practice,phase:'ready',wave:0,time:0,waveTime:0,score:0,cleared:0,serial:0,
    integrity:5,maxIntegrity:5,combo:0,bestCombo:0,comboTime:0,dbwAwake:0,dbwAssist:0,nap:0,bonkCooldown:0,
    hangover:0,overtime:0,beers:[],beerCountdown:4.7,beerSerial:0,beerStopped:0,beerDelivered:0,splits:0,pairings:0,
    idea:null,ideaTime:0,ideaIndex:0,peterCooldown:0,ideasFound:0,recital:0,recitalCountdown:12,recitals:0,
    spawnTimer:0,remaining:0,producer:0,enemies:[],pickups:[],events:[],upgradeOptions:[],
    player:{x:WIDTH/2,y:HEIGHT-54,vx:0,vy:-1,facingX:0,facingY:-1,attackCooldown:0,attackFlash:0,dashCooldown:0,dashTime:0,invulnerable:0,
      speed:112,reach:43,arc:1.55,damage:1,coffee:16,napLength:8}};
}
export function startGame(s){
  if(s.phase!=='ready')return false;
  beginWave(s);return true;
}
function beginWave(s){
  s.wave++;s.waveTime=0;s.phase='playing';s.remaining=4+2*s.wave;s.spawnTimer=.8;s.enemies=[];s.pickups=[];s.comboTime=0;s.combo=0;
  s.integrity=Math.min(s.maxIntegrity,s.integrity+(s.wave>1?1:0));
  s.player.x=WIDTH/2;s.player.y=HEIGHT-54;s.player.invulnerable=1.5;s.player.dashTime=0;
  s.nap=0;s.bonkCooldown=0;s.overtime=0;s.dbwAssist=1;
  // Peter's cooldown and Chris's recital clock persist across waves.
  s.idea=null;s.ideaTime=0;
  const first=Math.min(2+s.wave,5);
  for(let i=0;i<first;i++){const x=105+rand(s)*(WIDTH-210),y=112+rand(s)*43;
    if(s.wave%5===0&&i===0){
      const hp=Math.min(8,3+Math.floor(s.wave/5));
      newEnemy(s,GRAPHS.schlafli,'primary',x,y,{family:'schlafli',boss:true,hp,maxHp:hp,radius:25,speed:30+Math.min(14,s.wave),splitAfter:9});
      say(s,'REFEREE 2 HAS ARRIVED',WIDTH/2,104,'#ffd092');
    }else spawnPrimary(s,x,y);
    s.remaining--;
  }
  event(s,'wave',{wave:s.wave});say(s,s.wave===1?'THE SEMINAR HAS BEGUN':'WAVE '+s.wave,WIDTH/2,120,'#ffe197');
}
function newEnemy(s,g,kind,x,y,extra={}){
  if(s.enemies.length>=MAX_ENEMIES)return null;
  const hp=kind==='paired'?3:kind==='sub'?1:g.n>=20?2:1;
  const e={id:nextId(s),graph:g,kind,x:clamp(x,22,WIDTH-22),y:clamp(y,25,HEIGHT-22),
    age:0,hp,maxHp:hp,flash:0,spin:rand(s)*TAU,knockX:0,knockY:0,
    radius:kind==='paired'?23:kind==='sub'?12:g.n>=20?20:17,
    speed:(kind==='paired'?28:kind==='sub'?42:22)+Math.min(16,s.wave*1.6),
    splitAfter:(kind==='primary'?Math.max(2.5,5.5-s.wave*.32):kind==='sub'?Math.max(2.7,5.0-s.wave*.24):Infinity)+(rand(s)-.5)*.8,
    ...extra};
  s.enemies.push(e);return e;
}
function spawnPrimary(s,x,y){
  const keys=['wagner','prism','cover','anticover'];
  if(s.wave>=2)keys.push('clebsch','rook','triple');
  if(s.wave>=3)keys.push('johnson','schlafli');
  const family=keys[Math.floor(rand(s)*keys.length)],g=GRAPHS[family];
  return newEnemy(s,g,'primary',x,y,{family});
}
function supply(s,x,y,type){if(s.pickups.length<12)s.pickups.push({id:nextId(s),x,y,type,age:0});}
function kill(s,e,assist=false){
  const i=s.enemies.findIndex(x=>x.id===e.id);if(i<0)return;
  s.enemies.splice(i,1);s.cleared++;
  s.combo=s.comboTime>0?s.combo+1:1;s.comboTime=2.8;s.bestCombo=Math.max(s.bestCombo,s.combo);
  const base=e.boss?650:e.kind==='paired'?250:e.kind==='sub'?45:100;
  const points=Math.round(base*(1+Math.min(s.combo-1,12)*.12)*(assist?.75:1));
  award(s,points);event(s,'kill',{x:e.x,y:e.y,kind:e.kind,graph:e.graph.name,...proofQuip(e,s.cleared)});
  say(s,'+'+points+(s.combo>=3?' · ×'+s.combo:''),e.x,e.y-16,'#a9ffbb');
  if(rand(s)<.14)supply(s,e.x,e.y,s.integrity<=2?'heart':rand(s)<.45?'coffee':'page');
}
function hit(s,e,damage,assist=false){
  e.hp-=damage;e.flash=.14;
  const dx=e.x-s.player.x,dy=e.y-s.player.y,d=Math.hypot(dx,dy)||1;
  e.knockX=dx/d*84;e.knockY=dy/d*84;
  if(e.hp<=0)kill(s,e,assist);else event(s,'hit',{x:e.x,y:e.y});
}
export function wakeDBW(s,{music=false}={}){
  if(s.phase!=='playing'||(!music&&distance(s.player,POS.dbw)>38))return false;
  if(!music&&s.hangover>0){say(s,'DBW: NOT BEFORE COFFEE…',POS.dbw.x,POS.dbw.y+26,'#c7c0e8');return false;}
  if(!music&&s.dbwAwake>3){say(s,'I AM awake!',POS.dbw.x,POS.dbw.y+26);return false;}
  if(music)s.hangover=0;
  s.dbwAwake=music?Math.max(s.dbwAwake,s.player.coffee+12):s.player.coffee;s.dbwAssist=.4;
  if(!music)award(s,75);
  event(s,'wake',{x:POS.dbw.x,y:POS.dbw.y,music});say(s,music?'DBW: BEAUTIFUL!':'DBW: trivial!',POS.dbw.x,POS.dbw.y+26,'#a9ffbb');return true;
}
export function wakePeter(s,{music=false}={}){
  if(s.phase!=='playing'||(!music&&distance(s.player,POS.peter)>38))return false;
  if(!music&&s.peterCooldown>0){say(s,'PETER: … Zzz',POS.peter.x,POS.peter.y+27,'#c7c0e8');return false;}
  const idea=IDEAS[s.ideaIndex++%IDEAS.length];
  s.idea=idea.id;s.ideaTime=music?12:8;s.peterCooldown=36;s.ideasFound++;
  if(!music)award(s,150);
  for(const e of s.enemies){
    if(idea.id==='switch'){
      e.graph=switchAtVertex(e.graph);
      e.age*=.40;
      e.insight='switch';
    }else if(idea.id==='complement'){
      e.graph=complementGraph(e.graph);e.hp=Math.max(1,e.hp-1);e.insight='complement';
    }else{
      const children=subconstituents(e.graph);
      if(children.length)e.graph=children.reduce((a,b)=>a.n>=b.n?a:b);
      if(e.kind==='paired'){delete e.partner;e.kind='sub';e.maxHp=1;e.hp=1;e.radius=12;e.speed=34;e.splitAfter=9;}
      if(!e.boss){e.hp=Math.min(e.hp,1);e.radius=Math.min(e.radius,16);}
      e.age=0;e.insight='local';
    }
    e.flash=.25;
  }
  event(s,'idea',{id:idea.id,name:idea.name,x:POS.peter.x,y:POS.peter.y,music});
  say(s,idea.line,WIDTH/2,104,'#ffe6a1');
  return true;
}
function interactWithResearcher(s){
  const target=[['dbw',wakeDBW],['peter',wakePeter]].sort((a,b)=>distance(s.player,POS[a[0]])-distance(s.player,POS[b[0]]))[0];
  return target[1](s);
}
function tickRecital(s,dt){
  if(s.recital>0){
    s.recital=Math.max(0,s.recital-dt);
    if(!s.recital){s.recitalCountdown=45+rand(s)*12;s.player.invulnerable=Math.max(s.player.invulnerable,.8);event(s,'recitalEnd');}
  }else{
    s.recitalCountdown=Math.max(0,s.recitalCountdown-dt);
    if(!s.recitalCountdown){
      s.recital=12;s.recitals++;event(s,'recital',{x:POS.chris.x,y:POS.chris.y});
      // One awakening per recital, no automatic wake-score farming.
      wakeDBW(s,{music:true});wakePeter(s,{music:true});
      say(s,'CHRIS: EVEN THE GRAPHS MUST LISTEN',WIDTH/2,HEIGHT-66,'#f8dda4');
    }
  }
}
function bonkHonza(s){
  if(s.nap>0||s.bonkCooldown>0)return false;
  s.overtime=0;s.nap=s.player.napLength;s.bonkCooldown=s.nap+2;award(s,120);
  event(s,'bonk',{x:POS.honza.x,y:POS.honza.y});say(s,'HONZA: just one lemma… zzz',POS.honza.x-65,POS.honza.y+28,'#ffd187');return true;
}
// Moving beer is a hazard, never a player drink/pickup. It approaches
// a labelled destination and can be intercepted with an axe.
export function spawnBeer(s,target){
  if(s.beers.length||!['dbw','honza'].includes(target))return null;
  const b={id:nextId(s),target,x:WIDTH/2+(target==='dbw'?64:-64),y:HEIGHT-36,radius:10,speed:51};
  s.beers.push(b);s.beerSerial++;
  event(s,'beerSpawn',{target,x:b.x,y:b.y});
  say(s,'INCOMING BEER → '+target.toUpperCase(),WIDTH/2,HEIGHT-48,'#ffd187');return b;
}
function stopBeer(s,b){
  const i=s.beers.indexOf(b);if(i<0)return;
  s.beers.splice(i,1);s.beerStopped++;award(s,140);
  event(s,'beerStop',{x:b.x,y:b.y,target:b.target});
  say(s,'+140 · REFRESHMENTS REFEREED!',b.x,b.y-18,'#ffe197');
}
function deliverBeer(s,b){
  s.beers.splice(s.beers.indexOf(b),1);s.beerDelivered++;
  const to=POS[b.target];
  if(b.target==='honza'){
    s.nap=0;s.bonkCooldown=0;s.overtime=12;
    s.remaining=Math.min(s.remaining+3,4+2*s.wave+6);
    s.spawnTimer=Math.min(s.spawnTimer,.08);
    event(s,'overtime',{x:to.x,y:to.y});
    say(s,'HONZA: ONE MORE COUNTEREXAMPLE!',to.x-90,to.y+34,'#ffa06e');
  }else{
    s.dbwAwake=0;s.dbwAssist=0;s.hangover=18;
    event(s,'hangover',{x:to.x,y:to.y});
    say(s,'DBW: PROOF BY HIBERNATION',to.x+54,to.y+34,'#c7c0e8');
  }
}
function tickBeer(s,dt){
  if(s.recital>0)return;
  if(!s.beers.length){
    s.beerCountdown=Math.max(0,s.beerCountdown-dt);
    if(!s.beerCountdown){
      spawnBeer(s,s.beerSerial%2===0?'honza':'dbw');
      s.beerCountdown=10+rand(s)*5;
    }
  }
  for(const b of [...s.beers]){
    const to=POS[b.target],dx=to.x-b.x,dy=to.y-b.y,d=Math.hypot(dx,dy);
    if(d<=b.speed*dt+8){deliverBeer(s,b);continue;}
    b.x+=dx/d*b.speed*dt;b.y+=dy/d*b.speed*dt;
  }
}
function attack(s){
  const p=s.player;if(p.attackCooldown>0)return;
  p.attackCooldown=.34;p.attackFlash=.20;
  const reach=p.reach+(s.ideaTime>0&&s.idea==='complement'?12:0);
  // Snap the axe toward the nearest in-range target. Movement still
  // controls facing when nothing is in reach; touch and keyboard play alike.
  const targets=[...s.enemies,...s.beers];
  if(s.nap<=0&&s.bonkCooldown<=0)targets.push({...POS.honza,radius:14,honza:true});
  const nearest=targets.filter(e=>distance(p,e)<=reach+(e.radius||12)).sort((a,b)=>distance(p,a)-distance(p,b))[0];
  if(nearest){const dx=nearest.x-p.x,dy=nearest.y-p.y,d=Math.hypot(dx,dy)||1;p.facingX=dx/d;p.facingY=dy/d;}
  event(s,'swing',{x:p.x,y:p.y});
  function inArc(e){
    const dx=e.x-p.x,dy=e.y-p.y,d=Math.hypot(dx,dy);
    return d<=reach+(e.radius||12)&&(d<16||(dx*p.facingX+dy*p.facingY)/Math.max(1,d)>Math.cos(p.arc));
  }
  for(const e of [...s.enemies])if(inArc(e))hit(s,e,p.damage);
  for(const b of [...s.beers])if(inArc(b))stopBeer(s,b);
  if(inArc({...POS.honza,radius:14}))bonkHonza(s);
}
function evolve(s,e){
  if(e.kind==='primary'){
    const children=subconstituents(e.graph);
    if(s.enemies.length-1+children.length>MAX_ENEMIES){e.age=e.splitAfter-.8;return;}
    s.enemies.splice(s.enemies.indexOf(e),1);
    children.forEach((g,i)=>newEnemy(s,g,'sub',e.x+(i?18:-18),e.y+(i?-9:9),{parent:e.graph.name,family:e.family}));
    s.splits++;event(s,'split',{x:e.x,y:e.y});say(s,'SUBCONSTITUENTS!',e.x,e.y-20,'#ffc06a');
  }else if(e.kind==='sub'){
    const partner=[GRAPHS.petersen,GRAPHS.clebsch,GRAPHS.rook3][Math.floor(rand(s)*3)];
    e.kind='paired';e.partner=partner;e.hp=e.maxHp=3;e.radius=24;e.speed=27+Math.min(14,s.wave*1.5);e.age=0;e.splitAfter=Infinity;
    s.pairings++;event(s,'pair',{x:e.x,y:e.y});say(s,'PAIRED WITH '+partner.name.toUpperCase(),e.x,e.y-22,'#ffb3cb');
  }
}
function damage(s,e){
  const p=s.player;if(p.invulnerable>0||p.dashTime>0||s.practice||s.recital>0)return;
  s.integrity--;s.combo=0;s.comboTime=0;p.invulnerable=1.4;
  const dx=p.x-e.x,dy=p.y-e.y,d=Math.hypot(dx,dy)||1;
  p.x=clamp(p.x+dx/d*20,13,WIDTH-13);p.y=clamp(p.y+dy/d*20,26,HEIGHT-14);
  event(s,'hurt',{x:p.x,y:p.y});say(s,'GAP IN PROOF!',p.x,p.y-22,'#ffa6a6');
  if(s.integrity<=0){s.integrity=0;s.phase='gameover';event(s,'gameover');}
}
export function applyUpgrade(s,id){
  if(s.phase!=='upgrade'||!s.upgradeOptions.includes(id))return false;
  const p=s.player;
  if(id==='axe'){p.reach=Math.min(72,p.reach*1.1);p.arc=Math.min(2.15,p.arc+.12);}
  if(id==='power')p.damage=Math.min(3,p.damage+1);
  if(id==='coffee')p.coffee=Math.min(40,p.coffee+6);
  if(id==='nap')p.napLength=Math.min(25,p.napLength+3);
  if(id==='boots')p.speed=Math.min(185,p.speed*1.12);
  if(id==='heal')s.integrity=Math.min(s.maxIntegrity,s.integrity+2);
  beginWave(s);return true;
}
export function setPaused(s,on){
  if(on&&s.phase==='playing'){s.phase='paused';return true;}
  if(!on&&s.phase==='paused'){s.phase='playing';return true;}
  return false;
}
export function step(s,dt,input={}){
  if(s.phase!=='playing')return;
  dt=clamp(Number.isFinite(dt)?dt:0,0,.05);
  s.time+=dt;s.waveTime+=dt;
  for(const k of ['dbwAwake','dbwAssist','nap','bonkCooldown','comboTime','ideaTime','peterCooldown','hangover','overtime'])s[k]=Math.max(0,s[k]-dt);
  if(!s.ideaTime)s.idea=null;
  tickRecital(s,dt);
  if(!s.comboTime)s.combo=0;
  const p=s.player;
  for(const k of ['attackCooldown','attackFlash','dashCooldown','dashTime','invulnerable'])p[k]=Math.max(0,p[k]-dt);
  let mx=clamp(input.x||0,-1,1),my=clamp(input.y||0,-1,1),d=Math.hypot(mx,my);
  if(d){mx/=Math.max(1,d);my/=Math.max(1,d);p.vx=mx;p.vy=my;if(!p.attackFlash){p.facingX=mx;p.facingY=my;}}
  if(input.aim&&Number.isFinite(input.aim.x)&&Number.isFinite(input.aim.y)){
    const x=input.aim.x-p.x,y=input.aim.y-p.y,len=Math.hypot(x,y);
    if(len>1){p.facingX=x/len;p.facingY=y/len;}
  }
  if(input.dash&&p.dashCooldown===0){
    p.dashCooldown=1.55;p.dashTime=.17;
    if(!d){p.vx=p.facingX;p.vy=p.facingY;}
    event(s,'dash',{x:p.x,y:p.y});
  }
  if(p.dashTime>0){mx=p.vx;my=p.vy;}
  const speed=p.dashTime>0?310:p.speed;
  p.x=clamp(p.x+mx*speed*dt,13,WIDTH-13);p.y=clamp(p.y+my*speed*dt,25,HEIGHT-13);
  if(input.interact)interactWithResearcher(s);
  if(input.attack)attack(s);
  tickBeer(s,dt);
  if(s.dbwAwake>0&&s.hangover===0&&s.recital===0&&s.dbwAssist===0&&s.enemies.length){
    const e=[...s.enemies].sort((a,b)=>distance(POS.dbw,a)-distance(POS.dbw,b))[0];
    s.dbwAssist=3.1;event(s,'assist',{x:POS.dbw.x,y:POS.dbw.y,tx:e.x,ty:e.y});hit(s,e,1,true);
  }
  if(s.remaining>0&&s.nap<=0&&s.recital===0){
    s.spawnTimer-=dt*(s.overtime>0?2.45:1);
    if(s.spawnTimer<=0&&s.enemies.length<MAX_ENEMIES){
      const source=s.producer++%2?POS.little:POS.reh;
      const e=spawnPrimary(s,source.x+(rand(s)-.5)*28,source.y+30);
      if(e){s.remaining--;s.spawnTimer=Math.max(.72,2.05-s.wave*.10);event(s,'spawn',{x:source.x,y:source.y,graph:e.graph.name});}
    }
  }
  for(const e of [...s.enemies]){
    if(s.phase!=='playing')break;
    if(!s.enemies.includes(e))continue;
    // A real ceasefire: no chasing, evolution, releases or contact damage.
    // The graphs drift toward a rotating geometric arrangement independent
    // of Sofia's position, so the concert cannot become a disguised chase.
    e.age+=dt*(s.recital>0||s.idea==='switch'&&s.ideaTime>0?0:1);
    e.flash=Math.max(0,e.flash-dt);e.spin+=dt*(s.recital>0?.16:.32);
    if(s.recital===0&&e.age>=e.splitAfter){evolve(s,e);if(!s.enemies.includes(e))continue;}
    let tx=p.x,ty=p.y,speed=e.speed*(s.dbwAwake>0?.83:1)*(s.ideaTime>0?.72:1);
    if(s.recital>0){
      const orbit=s.enemies.length>10&&s.enemies.indexOf(e)%2?1:0;
      const i=s.enemies.indexOf(e),theta=TAU*i/Math.max(1,s.enemies.length)+s.time*.16;
      tx=WIDTH/2+(orbit?94:153)*Math.cos(theta);
      ty=HEIGHT/2+20+(orbit?43:91)*Math.sin(theta);
      speed=Math.min(48,Math.hypot(tx-e.x,ty-e.y)*1.3);
    }
    const dx=tx-e.x,dy=ty-e.y,d=Math.hypot(dx,dy)||1;
    e.x=clamp(e.x+(dx/d*speed+e.knockX)*dt,17,WIDTH-17);
    e.y=clamp(e.y+(dy/d*speed+e.knockY)*dt,28,HEIGHT-15);
    e.knockX*=Math.exp(-8*dt);e.knockY*=Math.exp(-8*dt);
    if(!s.recital&&distance(p,e)<e.radius+9)damage(s,e);
  }
  // Light separation prevents all monsters from sitting directly on top of
  // each other. This also keeps graph silhouettes legible.
  for(let i=0;i<s.enemies.length;i++)for(let j=i+1;j<s.enemies.length;j++){
    const a=s.enemies[i],b=s.enemies[j],dx=b.x-a.x,dy=b.y-a.y,d=Math.hypot(dx,dy)||.01;
    const want=(a.radius+b.radius)*.65;if(d<want){const v=Math.min(24,(want-d)*3)*dt;const ux=d>.02?dx/d:1,uy=d>.02?dy/d:0;a.x=clamp(a.x-ux*v,16,WIDTH-16);a.y=clamp(a.y-uy*v,26,HEIGHT-16);b.x=clamp(b.x+ux*v,16,WIDTH-16);b.y=clamp(b.y+uy*v,26,HEIGHT-16);}
  }
  for(const q of [...s.pickups]){
    q.age+=dt;if(q.age>13||distance(q,p)<17){
      s.pickups.splice(s.pickups.indexOf(q),1);if(q.age>13)continue;
      if(q.type==='heart')s.integrity=Math.min(s.maxIntegrity,s.integrity+1);
      else if(q.type==='coffee'){if(s.hangover>0){s.hangover=Math.max(0,s.hangover-6);}else{s.dbwAwake=Math.min(40,Math.max(s.dbwAwake,9)+7);}award(s,40);}
      else award(s,90);
      event(s,'pickup',{x:q.x,y:q.y,kind:q.type});
    }
  }
  if(s.phase==='playing'&&s.nap>0&&s.remaining>0&&!s.enemies.length){
    const prevented=s.remaining;s.remaining=0;award(s,40*prevented);event(s,'quiet',{prevented});say(s,'PROOF BEFORE BREAK! +'+40*prevented,WIDTH/2,HEIGHT/2,'#a9ffbb');
  }
  if(s.phase==='playing'&&s.remaining===0&&!s.enemies.length){
    award(s,350+s.wave*150+s.integrity*30);s.phase='upgrade';s.upgradeOptions=chooseUpgradeOptions(s);
    event(s,'clear',{wave:s.wave});say(s,'Q.E.D.!',WIDTH/2,HEIGHT/2,'#a9ffbb');
  }
}
export function drainEvents(s){return s.events.splice(0);}
