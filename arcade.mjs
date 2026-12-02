import {WIDTH,HEIGHT,POS,UPGRADES,IDEAS,createGame,startGame,step,applyUpgrade,setPaused,drainEvents,clamp} from './arcade-model.mjs?v=3';
import {ArcadeMusic} from './arcade-music.mjs?v=3';
const $=id=>document.getElementById(id);
const canvas=$('game'),ctx=canvas.getContext('2d',{alpha:false});
ctx.imageSmoothingEnabled=false;
const sound=new ArcadeMusic(),keys=new Set(),held=new Map();
const reduced=matchMedia('(prefers-reduced-motion: reduce)').matches;
const storageKey='eppa-sofia-arcade-best-v1';
function readBest(){try{const n=Number(localStorage.getItem(storageKey));return Number.isFinite(n)&&n>=0?Math.floor(n):0;}catch{return 0;}}
let best=readBest(),state=createGame(1),displayPhase='',lastTime=performance.now(),aim=null,interact=false,pointerAttack=false,attackPressed=false,dashPressed=false;
let particles=[],texts=[],beams=[],shake=0,frame=0,lastHUD='',lastAnnouncement='';
const colours={primary:'#ffa3a7',sub:'#ffc46c',paired:'#d5b1ff'};
const scoreFormat=n=>String(Math.floor(n)).padStart(6,'0');
function announce(text){if(lastAnnouncement!==text){$('announcement').textContent=text;lastAnnouncement=text;}}
function saveBest(){
  if(!state.practice&&state.score>best){best=state.score;try{localStorage.setItem(storageKey,String(best));}catch{}}
}
function rect(x,y,w,h,c){ctx.fillStyle=c;ctx.fillRect(Math.round(x),Math.round(y),Math.max(1,Math.round(w)),Math.max(1,Math.round(h)));}
function line(x1,y1,x2,y2,c,w=1){ctx.strokeStyle=c;ctx.lineWidth=w;ctx.beginPath();ctx.moveTo(Math.round(x1)+.5,Math.round(y1)+.5);ctx.lineTo(Math.round(x2)+.5,Math.round(y2)+.5);ctx.stroke();}
function txt(s,x,y,c='#f4ecdf',size=8,align='center',bold=false){ctx.font=(bold?'bold ':'')+size+'px ui-monospace, monospace';ctx.textAlign=align;ctx.textBaseline='middle';ctx.fillStyle=c;ctx.fillText(String(s),Math.round(x),Math.round(y));}
function ellipse(x,y,rx,ry,c){ctx.fillStyle=c;ctx.beginPath();ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill();}
function label(s,x,y,c='#f4ecdf'){
  ctx.font='bold 8px ui-monospace, monospace';const w=Math.ceil(ctx.measureText(s).width)+6;
  x=clamp(x,w/2+3,WIDTH-w/2-3);
  rect(x-w/2,y-6,w,12,'#141526e8');txt(s,x,y,c,8,'center',true);
}
function star(x,y,c,size=3){rect(x-size,y,2*size+1,1,c);rect(x,y-size,1,2*size+1,c);}
function pixelSprite(rows,palette,x,y,scale=2,flip=false){
  const w=Math.max(...rows.map(s=>s.length));
  rows.forEach((s,j)=>{[...s].forEach((v,i)=>{if(v!=='.'&&palette[v])rect(x+(flip?w-i-1:i)*scale,y+j*scale,scale,scale,palette[v]);});});
}
const heroSprite=[
  '....KKKK....',
  '...KGGGGK...',
  '..KGGGGGGK..',
  '..KGSSSSGK..',
  '..KSSOSOSK..',
  '...KSSSSK...',
  '....KSSK....',
  '...KTTTTK...',
  '..KTTTTTTK..',
  '..KTYTTYTK..',
  '..KTTTTTTK..',
  '...KTTTTK...',
  '...KK.KK....',
  '..KBB.KBB...',
  '..KKK.KKK...'
];
const heroPalette={K:'#171b2c',G:'#c6a76a',S:'#ffd6a2',O:'#283044',T:'#279e84',Y:'#ffe092',B:'#78869c'};
const robotSprite=[
  '..K....K..',
  '..KCCCCK..',
  '.KCCCCCCK.',
  '.KCEEECCK.',
  '.KCEKECCK.',
  '.KCCCCCCK.',
  '..KKKKKK..',
  '...KCCK...',
  '..KCCCCK..',
  '.KCKCCKCK.',
  '.K.KCCK.K.',
  '...KKKK...',
  '..KK..KK..'
];
const robotP={K:'#1c192c',C:'#9c7ce4',E:'#f9e4ff'},robotSmall={K:'#1c192c',C:'#70cfc5',E:'#ecfff7'};
const honzaSprite=[
  '....KKKK....',
  '...KHHHHK...',
  '..KHHHHHHK..',
  '..KSSSSSSK..',
  '..KOSOOSOK..',
  '..KSSSSSSK..',
  '...KSSSK....',
  '...KRRRRK...',
  '..KRRRRRRK..',
  '.KSRRRRRSK..',
  '.KSRRRRRSK..',
  '..KRRRRRRK..',
  '...KNNNNK...',
  '...KK..KK...',
  '..KKK..KKK..'
];
const honzaP={K:'#221c2f',H:'#55495d',S:'#ffd1a0',O:'#302a42',R:'#ad655c',N:'#6f7994'};
function drawRoom(){
  const golden=state.ideaTime>0,recital=state.recital>0;
  rect(0,0,WIDTH,HEIGHT,golden?'#142e34':recital?'#262536':'#181d31');
  for(let y=24;y<HEIGHT;y+=24)for(let x=0;x<WIDTH;x+=24){
    rect(x+1,y+1,22,22,golden?((x+y)/24)%2?'#224144':'#284a4a':recital?((x+y)/24)%2?'#302d40':'#363145':((x+y)/24)%2?'#20283d':'#242c42');
    rect(x+1,y+1,22,1,'#2b3349');
    if(((x*13+y*7)%97)<5)rect(x+5,y+7,2,2,'#303a50');
  }
  rect(0,0,WIDTH,24,'#131629');rect(0,22,WIDTH,3,'#3e3854');rect(0,25,WIDTH,1,'#7f6077');
  rect(7,3,118,16,'#22263b');txt('EPPA RESEARCH LAB',66,11,'#8997b4',8,'center',true);
  rect(195,2,90,17,'#253e40');rect(197,4,86,13,'#192e33');txt('1/3 ≤ μ/n < 1/2',240,10,'#81e7c2',8);
  rect(356,3,118,16,'#22263b');txt('DO NOT FEED THE GRAPHS',415,11,'#b29baf',7,'center',true);
  rect(0,HEIGHT-6,WIDTH,6,'#141729');rect(0,HEIGHT-7,WIDTH,1,'#43435e');
  for(const [x,y] of [[15,101],[455,101],[15,259],[455,259]]){rect(x-6,y-8,12,16,'#171a2c');rect(x-4,y-6,8,11,'#89626d');rect(x-3,y-5,6,9,'#cc986e');rect(x-2,y-5,2,4,'#ffe7a4');}
  // Chalk markings on the floor, just decorative.
  ctx.globalAlpha=.35;
  line(215,160,265,160,'#78869c');line(240,136,240,184,'#78869c');
  ctx.strokeStyle='#68768f';ctx.lineWidth=1;ctx.beginPath();ctx.arc(240,160,31,0,Math.PI*2);ctx.stroke();
  ctx.globalAlpha=1;
  if(golden){
    // A golden arrangement of circles and orbit chords, rather than a flash.
    ctx.save();ctx.globalAlpha=.46;
    for(const rad of [42,73,104]){
      ctx.strokeStyle='#c9ac70';ctx.lineWidth=1;ctx.beginPath();ctx.arc(240,166,rad,0,Math.PI*2);ctx.stroke();
      for(let j=0;j<6;j++){const v=j*Math.PI/3;star(240+rad*Math.cos(v),166+rad*Math.sin(v),'#edce8f',2);}
    }
    ctx.restore();
    const idea=IDEAS.find(x=>x.id===state.idea);
    if(idea)label('PETER’S IDEA · '+idea.name.toUpperCase(),240,97,'#ffe4a2');
  }
  if(recital){
    ctx.save();ctx.globalAlpha=.18;ctx.fillStyle='#ffdc96';ctx.beginPath();ctx.moveTo(20,HEIGHT-7);ctx.lineTo(117,HEIGHT-7);ctx.lineTo(95,HEIGHT-104);ctx.lineTo(38,HEIGHT-104);ctx.closePath();ctx.fill();ctx.restore();
    label('CHRIS · IN CONCERT',WIDTH/2,HEIGHT-36,'#ffdea4');
  }
}
function drawMascot(x,y,little,nap){
  const k=little?1.5:2,rows=robotSprite,w=10*k,h=13*k;
  ellipse(x,y+15,w*.65,4,'#111526');
  if(nap){
    ctx.save();ctx.translate(x,y+4);ctx.rotate(-.30);pixelSprite(rows,little?robotSmall:robotP,-w/2,-h/2,k);ctx.restore();
    txt('Z z',x+16,y-14,'#b5a0e9',9,'center',true);
  }else{
    const bob=Math.round(Math.sin(state.time*4+(little?1:0))*1.5);
    pixelSprite(rows,little?robotSmall:robotP,x-w/2,y-h/2+bob,k);
    // Graph scribble carried by the producer.
    rect(x+w/2-1,y-2,12,14,'#dbd4a9');line(x+w/2+2,y+2,x+w/2+8,y+7,'#534367');
    line(x+w/2+2,y+7,x+w/2+8,y+2,'#534367');rect(x+w/2+1,y+1,3,3,'#6d507e');rect(x+w/2+7,y+6,3,3,'#6d507e');
  }
  label(little?'ŘEHOŘEK':'ŘEHOŘ',x,y+24,nap?'#b4a1de':little?'#9aeadd':'#dcc2ff');
}
function drawDBW(){
  const {x,y}=POS.dbw,awake=state.dbwAwake>0;
  ellipse(x,y+21,28,5,'#111526');rect(x-21,y+6,42,12,'#50394a');rect(x-22,y+6,44,4,'#967075');rect(x-19,y+18,5,8,'#382b43');rect(x+14,y+18,5,8,'#382b43');
  rect(x-12,y-11,24,16,'#1b1b2b');rect(x-9,y-14,18,6,'#d3d4c9');rect(x-9,y-8,18,14,'#f3c6a1');
  rect(x-8,y-5,7,5,'#3a344e');rect(x+1,y-5,7,5,'#3a344e');rect(x-7,y-4,5,3,awake?'#e7e1ff':'#8c778a');rect(x+2,y-4,5,3,awake?'#e7e1ff':'#8c778a');rect(x-1,y-4,2,1,'#3a344e');
  if(awake){rect(x-6,y-3,2,2,'#1e2133');rect(x+4,y-3,2,2,'#1e2133');rect(x-3,y+3,6,1,'#a26561');}
  else{rect(x-6,y-3,4,1,'#32283e');rect(x+3,y-3,4,1,'#32283e');txt('Z z z',x+22,y-16-Math.sin(state.time*3)*3,'#b3a5db',10,'center',true);}
  rect(x-14,y+9,13,5,'#b6b68e');rect(x-13,y+8,12,2,'#f3e7ae');rect(x+6,y+5,9,10,'#d5a26b');rect(x+8,y+6,5,2,'#68464b');rect(x+15,y+7,3,5,'#dfba8a');
  label(awake?'DBW: TRIVIAL!':state.hangover>0?'DBW · HANGOVER':'DBW · Zzz',x,y+29,awake?'#93f1c8':state.hangover>0?'#ffc18a':'#c0aedc');
  if(!awake&&Math.hypot(state.player.x-x,state.player.y-y)<48)label(state.hangover>0?'NEEDS COFFEE':'E / WAKE',x,y-27,'#ffe29a');
}
function drawPeter(){
  const {x,y}=POS.peter,awake=state.ideaTime>0,ready=state.peterCooldown===0;
  ellipse(x,y+21,24,4,'#101626');
  rect(x-20,y+8,40,11,'#443a4a');rect(x-21,y+7,42,3,'#b09a76');rect(x-17,y+18,4,7,'#332c42');rect(x+13,y+18,4,7,'#332c42');
  // Grey-haired, bookish pixel avatar, sitting behind a notebook.
  rect(x-11,y-13,22,19,'#222438');rect(x-10,y-15,20,7,'#d7d2cb');rect(x-8,y-8,16,14,'#f4cfac');
  rect(x-8,y-6,7,5,'#4e4b58');rect(x+1,y-6,7,5,'#4e4b58');rect(x-7,y-5,5,3,'#eee9d9');rect(x+2,y-5,5,3,'#eee9d9');
  if(awake){rect(x-5,y-4,2,2,'#262a37');rect(x+3,y-4,2,2,'#262a37');rect(x-3,y+1,6,1,'#83655d');}
  else{rect(x-6,y-4,3,1,'#4e4b58');rect(x+3,y-4,3,1,'#4e4b58');txt('Z z z',x+23,y-13,'#c7b9dd',9,'center',true);}
  rect(x-13,y+10,25,5,'#eee4c4');rect(x-1,y+10,1,5,'#917e77');line(x-9,y+12,x-4,y+12,'#8e8290');line(x+3,y+12,x+8,y+12,'#8e8290');
  if(awake){star(x+19,y-17,'#ffe5a0',5);star(x-20,y-12,'#a8e7db',3);}
  label(awake?'PETER · EUREKA!':ready?'PETER · Zzz ✦':'PETER · Zzz',x,y+27,awake||ready?'#ffe4a1':'#c6b7dc');
  if(ready&&Math.hypot(state.player.x-x,state.player.y-y)<48)label('E / WAKE',x,y-26,'#ffe29a');
}
function drawChris(){
  if(state.recital<=0)return;
  const {x,y}=POS.chris;
  ellipse(x+8,y+22,40,6,'#161626');
  // A small grand piano, raised lid, keyboard, stool and a tuxedoed pianist.
  rect(x-25,y-14,59,25,'#141423');rect(x-25,y-15,58,4,'#58516b');
  ctx.fillStyle='#2d2b3d';ctx.beginPath();ctx.moveTo(x-25,y-15);ctx.lineTo(x+21,y-38);ctx.lineTo(x+35,y-30);ctx.lineTo(x+34,y-12);ctx.closePath();ctx.fill();
  line(x-25,y-15,x+21,y-38,'#b4a2a3',2);line(x+23,y-35,x+24,y-13,'#8b7b85');
  rect(x-25,y-1,36,9,'#eae5d1');for(let i=0;i<9;i++){rect(x-25+i*4,y-1,1,9,'#6c6476');if(i%3!==2)rect(x-23+i*4,y-2,2,5,'#191a27');}
  rect(x-21,y+11,4,15,'#252537');rect(x+26,y+11,4,15,'#252537');
  rect(x-11,y+20,14,4,'#725b70');rect(x-8,y+24,3,6,'#34283c');rect(x,y+24,3,6,'#34283c');
  rect(x-11,y+2,14,17,'#202437');rect(x-7,y+3,6,9,'#eae6d5');rect(x-5,y+5,3,3,'#4a3e57');
  rect(x-11,y-10,13,13,'#f0c49f');rect(x-11,y-13,13,6,'#c5b7a5');
  rect(x-4,y-5,2,2,'#2f3445');
  line(x-10,y+6,x-16,y+1,'#f0c49f',2);line(x+1,y+6,x+6,y+(Math.floor(state.time*7)%3)-1,'#f0c49f',2);
  for(let i=0;i<4;i++){const t=(state.time*.7+i/4)%1;ctx.globalAlpha=1-t;txt(i%2?'♫':'♪',x+23+i*10+Math.sin(t*5)*3,y-32-t*34,'#ffe0a2',11,'center',true);}
  ctx.globalAlpha=1;label('CHRIS',x-3,y+32,'#ffe4a2');
}
function drawHonza(){
  const {x,y}=POS.honza;
  ellipse(x,y+19,19,4,'#111526');
  if(state.nap>0){
    ctx.save();ctx.translate(x,y+6);ctx.rotate(Math.PI/2);pixelSprite(honzaSprite,honzaP,-12,-15,2);ctx.restore();
    txt('Z Z z',x-11,y-22,'#d0b1ef',10,'center',true);
  }else{
    pixelSprite(honzaSprite,honzaP,x-12,y-15,2);
    rect(x-23,y,13,17,'#e1d6b1');rect(x-21,y+3,9,1,'#766781');rect(x-21,y+6,8,1,'#766781');rect(x-21,y+9,7,1,'#766781');
  }
  label(state.nap>0?'HONZA · NAP':state.overtime>0?'HONZA · OVERTIME!':'HONZA · “ONE MORE”',x,y+28,state.nap>0?'#c2afdc':state.overtime>0?'#ffa06e':'#ffe19b');
  if(state.overtime>0)for(let i=0;i<3;i++)star(x-15+i*15,y-24,'#ffd187',2);
}
function drawGraph(g,x,y,r,color,angle=0,fade=1){
  const cs=Math.cos(angle),sn=Math.sin(angle);
  const pts=g.points.map(([u,v])=>[x+r*(u*cs-v*sn),y+r*(u*sn+v*cs)]);
  ctx.globalAlpha=fade*(g.edges.length>100?.62:.87);
  ctx.strokeStyle=color;ctx.lineWidth=g.n>=20?.65:1;
  ctx.beginPath();for(const [a,b] of g.edges){ctx.moveTo(pts[a][0],pts[a][1]);ctx.lineTo(pts[b][0],pts[b][1]);}ctx.stroke();ctx.globalAlpha=fade;
  for(const p of pts){rect(p[0]-1,p[1]-1,g.n>20?2:3,g.n>20?2:3,'#171a29');rect(p[0],p[1],g.n>20?1:2,g.n>20?1:2,color);}
  ctx.globalAlpha=1;
}
function drawEnemy(e){
  const {x,y}=e,rad=e.radius,c=e.flash>0?'#fff5cd':state.recital>0?'#b9ecd9':state.ideaTime>0&&e.insight?'#f8dc91':colours[e.kind],bob=Math.sin(state.time*4+e.id)*1.5;
  ellipse(x,y+rad*.7,rad*.85,4,'#151727');
  ctx.strokeStyle=e.kind==='paired'?'#946bb4':e.kind==='sub'?'#997450':'#72495d';ctx.lineWidth=1;
  ctx.beginPath();ctx.arc(x,y+bob,rad+2,0,Math.PI*2);ctx.stroke();
  if(e.kind==='paired'){
    drawGraph(e.graph,x-8,y+bob,rad*.55,c,e.spin);drawGraph(e.partner,x+9,y+bob,rad*.55,'#a7d7fd',-e.spin,.95);
    line(x-5,y+bob,x+5,y+bob,'#fff0b2',2);
  }else drawGraph(e.graph,x,y+bob,rad*.82,c,state.ideaTime>0?0:e.spin*.25);
  if(e.kind!=='paired'){
    const left=clamp(1-e.age/e.splitAfter,0,1);
    rect(x-rad*.7,y-rad-6,rad*1.4,2,'#57435c');rect(x-rad*.7,y-rad-6,rad*1.4*left,2,left<.3?'#ffc36d':c);
  }
  if(e.maxHp>1)for(let i=0;i<e.maxHp;i++)rect(x-(e.maxHp*5)/2+i*5,y+rad+3,3,2,i<e.hp?c:'#57475e');
  // Labels remain short and legible, with a more detailed hover in the UI text.
  if(e.kind==='primary'||state.enemies.length<12)label(e.boss?'REFEREE 2':e.kind==='paired'?'SRG PAIR':e.insight==='switch'?'SWITCHED':e.insight==='complement'?'COMPLEMENT':e.insight==='local'?'SUBSTRUCTURE':e.kind==='sub'?'SUB':e.graph.name,x,y+rad+11,c);
}
function drawPlayer(){
  const p=state.player,reach=p.reach+(state.ideaTime>0&&state.idea==='complement'?12:0);
  ellipse(p.x,p.y+12,13,4,'#0e1326');
  if(p.dashTime>0&&!reduced){for(let i=1;i<=3;i++){ctx.globalAlpha=.32/i;pixelSprite(heroSprite,heroPalette,p.x-12-p.vx*8*i,p.y-17-p.vy*8*i,2,p.facingX<0);}ctx.globalAlpha=1;}
  if(p.invulnerable>0&&Math.floor(p.invulnerable*12)%2&&!reduced)ctx.globalAlpha=.5;
  pixelSprite(heroSprite,heroPalette,p.x-12,p.y-17,2,p.facingX<0);ctx.globalAlpha=1;
  let angle=Math.atan2(p.facingY,p.facingX);
  if(p.attackFlash>0){
    const t=1-p.attackFlash/.20;angle+=(-1+2*t)*1.30;
    ctx.fillStyle='#ffde9235';ctx.beginPath();ctx.moveTo(p.x,p.y);ctx.arc(p.x,p.y,reach,Math.atan2(p.facingY,p.facingX)-p.arc,Math.atan2(p.facingY,p.facingX)+p.arc);ctx.closePath();ctx.fill();
    ctx.strokeStyle='#fff0bb';ctx.lineWidth=3;ctx.beginPath();ctx.arc(p.x,p.y,reach-3,angle-.48,angle+.48);ctx.stroke();
  }
  ctx.save();ctx.translate(Math.round(p.x),Math.round(p.y));ctx.rotate(angle);
  rect(6,-1,19,3,'#865d48');rect(6,-1,19,1,'#e6ac73');rect(22,-6,9,12,'#323851');rect(24,-7,7,14,'#aebccc');rect(29,-7,3,14,'#eef2dc');rect(23,-2,3,4,'#ffe3a3');ctx.restore();
  label('SOFIA',p.x,p.y+21,'#b0f4dc');
}
function drawBeer(b){
  const x=b.x,y=b.y+Math.sin(state.time*7)*1.6,to=POS[b.target],dx=to.x-x,dy=to.y-y,d=Math.hypot(dx,dy)||1;
  ctx.globalAlpha=.6;line(x+dx/d*13,y+dy/d*13,x+dx/d*27,y+dy/d*27,'#ffc86a',1);ctx.globalAlpha=1;
  const ax=x+dx/d*27,ay=y+dy/d*27;line(ax,ay,ax-dx/d*6-dy/d*4,ay-dy/d*6+dx/d*4,'#ffd187');line(ax,ay,ax-dx/d*6+dy/d*4,ay-dy/d*6-dx/d*4,'#ffd187');
  ellipse(x,y+9,10,3,'#151727');rect(x-9,y-9,15,17,'#503947');rect(x-7,y-7,11,13,'#dc9d38');rect(x-6,y-6,3,11,'#ffce64');
  rect(x+5,y-6,5,10,'#b3a08d');rect(x+6,y-4,2,6,'#283044');
  rect(x-9,y-10,15,5,'#fff0c8');rect(x-7,y-12,5,3,'#fff5df');rect(x+1,y-11,4,3,'#fff5df');
  label('BEER → '+b.target.toUpperCase(),x,y+17,'#ffd187');
}
function drawPickup(q){
  const y=q.y+Math.sin(state.time*5+q.id)*2;
  rect(q.x-6,y-5,12,10,'#1a1b30');
  if(q.type==='heart')txt('♥',q.x,y,'#ff95ac',13,'center',true);
  else if(q.type==='coffee'){rect(q.x-4,y-4,8,8,'#e5b879');rect(q.x+4,y-2,3,4,'#9b775e');rect(q.x-3,y-3,6,2,'#70424b');}
  else{rect(q.x-4,y-6,8,12,'#eadba8');rect(q.x-2,y-3,4,1,'#776581');rect(q.x-2,y,4,1,'#776581');}
}
function addParticles(x,y,c,n=8){
  if(reduced)n=Math.min(n,3);
  for(let i=0;i<n;i++){const a=i/n*Math.PI*2+Math.random()*.4,v=18+Math.random()*65;particles.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v,life:.27+Math.random()*.30,c,size:i%3===0?3:2});}
  if(particles.length>240)particles.splice(0,particles.length-240);
}
function effects(events){
  for(const e of events){
    sound.sfx(e);
    if(e.type==='kill'&&e.ref&&e.text){
      $('proofRef').textContent=e.ref;$('proofRef').href=e.href;
      $('proofQuip').textContent=e.text;
      $('proofLog').dataset.count=String(state.cleared);
    }
    if(['beerStop','overtime','hangover','beerSpawn'].includes(e.type)){
      addParticles(e.x,e.y,e.type==='beerStop'?'#ffde8a':'#d99d63',9);
      if(e.type==='beerStop')announce('Beer intercepted! Both researchers remain safe.');
      if(e.type==='overtime')announce('Honza got a beer. The two producers are working overtime.');
      if(e.type==='hangover')announce('DBW has a hangover and cannot be woken normally.');
      if(e.type==='beerSpawn')announce('Incoming beer for '+e.target+'. Intercept it with the axe.');
    }
    if(e.type==='text'){texts.push({...e,life:1.8});if(texts.length>30)texts.shift();}
    if(['kill','split','pair','bonk','wake','hit','pickup','hurt','dash'].includes(e.type)){
      const c=e.type==='kill'?'#96f1c3':e.type==='split'?'#ffbf6a':e.type==='pair'?'#d8aaff':e.type==='hurt'?'#ff769e':e.type==='dash'?'#8bdfcd':'#ffe197';
      addParticles(e.x,e.y,c,e.type==='kill'?12:7);
    }
    if(e.type==='assist'){beams.push({...e,life:.22});addParticles(e.tx,e.ty,'#e1ffad',6);}
    if(e.type==='hurt'&&!reduced)shake=.18;
    if(e.type==='idea'){
      addParticles(e.x,e.y,'#ffe6a1',24);
      announce('Peter has a radical idea: '+e.name+'.');
    }
    if(e.type==='recital'){addParticles(e.x,e.y,'#ffdda0',8);announce('Chris is playing a piano recital. The graphs are peaceful; DBW and Peter wake up.');}
    if(e.type==='recitalEnd')announce('Chris has finished the recital. Back to the seminar.');
    if(e.type==='wake')announce('DBW awake. He is helping Sofia.');
    if(e.type==='bonk')announce('Honza and both producers are sleeping.');
    if(e.type==='split')announce('A counterexample has split into subconstituents.');
    if(e.type==='pair')announce('A subconstituent has paired with a strongly regular graph.');
    if(e.type==='quiet')announce('The graph supply was interrupted. '+e.prevented+' counterexamples prevented.');
    if(e.type==='clear')announce('Wave '+e.wave+' cleared. Choose an upgrade.');
    if(e.type==='wave'){sound.setWave(e.wave);announce('Wave '+e.wave+' begins.');}
    if(e.type==='gameover')announce('Seminar over. Score '+state.score+'.');
  }
}
function updateVisual(dt){
  for(const p of particles){p.x+=p.vx*dt;p.y+=p.vy*dt;p.life-=dt;}
  particles=particles.filter(p=>p.life>0);for(const t of texts){t.y-=dt*12;t.life-=dt;}texts=texts.filter(t=>t.life>0);
  for(const b of beams)b.life-=dt;beams=beams.filter(b=>b.life>0);shake=Math.max(0,shake-dt);
}
function draw(){
  ctx.save();if(shake>0)ctx.translate(Math.round(Math.sin(frame*4)*2),Math.round(Math.cos(frame*3)*2));
  drawRoom();drawDBW();drawMascot(POS.reh.x,POS.reh.y,false,state.nap>0);drawMascot(POS.little.x,POS.little.y,true,state.nap>0);drawPeter();drawHonza();drawChris();
  for(const q of state.pickups)drawPickup(q);
  for(const b of state.beers)drawBeer(b);
  for(const e of state.enemies)drawEnemy(e);
  for(const b of beams){ctx.globalAlpha=Math.min(1,b.life*5);line(b.x,b.y,b.tx,b.ty,'#a7f8c5',2);ctx.globalAlpha=1;}
  drawPlayer();
  for(const p of particles){ctx.globalAlpha=Math.min(1,p.life*3);rect(p.x,p.y,p.size,p.size,p.c);}ctx.globalAlpha=1;
  for(const t of texts){ctx.globalAlpha=Math.min(1,t.life*2);ctx.font='bold 8px ui-monospace,monospace';const x=clamp(t.x,ctx.measureText(t.text).width/2+3,WIDTH-ctx.measureText(t.text).width/2-3);
    txt(t.text,x+1,t.y+1,'#131426',8,'center',true);txt(t.text,x,t.y,t.color,8,'center',true);}
  ctx.globalAlpha=1;
  rect(WIDTH/2-59,HEIGHT-19,118,13,'#18192ce8');
  txt('GRAPHS LEFT '+(state.enemies.length+state.remaining),WIDTH/2,HEIGHT-13,'#e1ced8',8,'center',true);
  if(state.practice)txt('PRACTICE',24,HEIGHT-13,'#ffe197',7,'left',true);
  ctx.restore();
}
function updateHUD(force=false){
  const p=state.player,k=[state.wave,state.integrity,state.score,best,state.combo,Math.ceil(state.dbwAwake),Math.ceil(state.nap),Math.ceil(state.hangover),Math.ceil(state.overtime),state.beers.map(b=>b.target).join(','),state.beerStopped,state.beerDelivered,Math.ceil(state.ideaTime),Math.ceil(state.peterCooldown),Math.ceil(state.recital),Math.round(p.dashCooldown*10),Math.round(state.comboTime*10)].join('/');
  if(!force&&lastHUD===k)return;lastHUD=k;
  $('wave').textContent=String(Math.max(1,state.wave)).padStart(2,'0');
  $('score').textContent=scoreFormat(state.score);$('best').textContent=scoreFormat(best);
  $('hearts').textContent='♥'.repeat(state.integrity)+'♡'.repeat(state.maxIntegrity-state.integrity);$('hearts').setAttribute('aria-label',state.integrity+' of '+state.maxIntegrity+' hearts');
  $('combo').textContent='×'+Math.max(1,state.combo);
  $('comboBar').style.width=100*state.comboTime/2.8+'%';
  $('dbwState').textContent=state.hangover>0?'hangover '+Math.ceil(state.hangover)+'s':state.dbwAwake>0?'awake '+Math.ceil(state.dbwAwake)+'s':'asleep';
  $('dbwDot').className='status-dot'+(state.hangover>0?' danger':state.dbwAwake>0?' awake':'');$('dbwBar').style.width=clamp(100*(state.hangover>0?state.hangover/18:state.dbwAwake/p.coffee),0,100)+'%';
  $('rehState').textContent=state.nap>0?'napping '+Math.ceil(state.nap)+'s':state.overtime>0?'overtime '+Math.ceil(state.overtime)+'s':state.remaining>0?'plotting':'out of ideas';
  $('rehDot').className='status-dot'+(state.nap<=0&&state.remaining>0?' danger':'');
  $('rehBar').style.width=state.nap>0?100*state.nap/p.napLength+'%':state.overtime>0?100*state.overtime/12+'%':'0%';
  $('beerState').textContent=state.beers.length?'Incoming → '+state.beers[0].target.toUpperCase():state.beerStopped+' intercepted';
  $('beerState').classList.toggle('incoming',state.beers.length>0);
  $('peterState').textContent=state.ideaTime>0?'idea '+Math.ceil(state.ideaTime)+'s':state.peterCooldown>0?'zzz '+Math.ceil(state.peterCooldown)+'s':'wake for idea';
  $('peterDot').className='status-dot'+(state.ideaTime>0?' golden':state.peterCooldown===0?' ready':'');
  $('peterBar').style.width=(state.ideaTime>0?100*state.ideaTime/(state.recital>0?12:8):100*(1-state.peterCooldown/36))+'%';
  $('chrisState').textContent=state.recital>0?'recital '+Math.ceil(state.recital)+'s':'on tour';
  $('chrisDot').className='status-dot'+(state.recital>0?' golden':'');
  $('chrisBar').style.width=100*state.recital/12+'%';
  $('dashState').textContent=p.dashCooldown>0?p.dashCooldown.toFixed(1)+'s':'ready';
  $('dashBar').style.width=100*(1-p.dashCooldown/1.55)+'%';
}
function button(text,fn,cls='primary'){
  const b=document.createElement('button');b.type='button';b.className=cls;b.textContent=text;b.addEventListener('click',fn);return b;
}
function element(tag,text,cls=''){const e=document.createElement(tag);e.textContent=text;if(cls)e.className=cls;return e;}
function resetInput(){keys.clear();held.clear();pointerAttack=false;interact=false;attackPressed=false;dashPressed=false;document.querySelectorAll('[data-hold].held').forEach(e=>e.classList.remove('held'));}
function showPhase(){
  if(displayPhase===state.phase)return;displayPhase=state.phase;canvas.dataset.phase=state.phase;canvas.dataset.mode=state.practice?'practice':'normal';
  const phase=state.phase,overlay=$('overlay'),card=$('overlayCard');
  $('pause').disabled=!['playing','paused'].includes(phase);$('pause').textContent=phase==='paused'?'▶ Resume':'Ⅱ Pause';
  if(phase==='ready')return;
  if(phase==='playing'){overlay.hidden=true;sound.play(true);canvas.focus({preventScroll:true});return;}
  resetInput();saveBest();updateHUD(true);sound.play(false);overlay.hidden=false;card.replaceChildren();
  if(phase==='upgrade'){
    card.append(element('p','★ Q.E.D. · WAVE '+state.wave+' COMPLETE ★','eyebrow'),element('h2','Choose your next lemma.'),element('p','One upgrade. One more wave. What could possibly go wrong?'));
    const options=document.createElement('div');options.className='upgrade-options';
    for(const id of state.upgradeOptions){
      const u=UPGRADES.find(x=>x.id===id),b=button('',()=>{applyUpgrade(state,id);showPhase();},'upgrade-option');b.dataset.upgrade=id;
      b.append(element('b',u.name),element('small',u.description));options.append(b);
    }
    card.append(options);card.querySelector('button').focus({preventScroll:true});
  }else if(phase==='paused'){
    card.append(element('p','COFFEE BREAK','eyebrow'),element('h2','Even the counterexamples can wait.'),element('p','The seminar is paused.'),button('▶ RESUME',()=>togglePause()),button('Start over',()=>newGame(state.practice),'secondary'));
    card.querySelector('button').focus({preventScroll:true});
  }else if(phase==='gameover'){
    card.append(element('p','REFEREE DECISION: MAJOR REVISION','eyebrow'),element('h2','The proof needs another lemma.'),element('p','Score '+scoreFormat(state.score),'gameover-score'),element('p','Wave '+state.wave+' · '+state.cleared+' counterexamples removed · best combo ×'+state.bestCombo),
      button('▶ TRY AGAIN',()=>newGame(false)),button('Practice with unlimited hearts',()=>newGame(true),'secondary'));
    card.querySelector('button').focus({preventScroll:true});
  }
}
async function toggleSound(){
  if(!sound.muted){sound.mute(true);$('sound').setAttribute('aria-pressed','false');$('sound').textContent='♪ SOUND OFF';return;}
  const ok=await sound.enable();if(ok){sound.play(state.phase==='playing');$('sound').setAttribute('aria-pressed','true');$('sound').textContent='♪ SOUND ON';}
  else{$('sound').textContent='♪ SOUND UNAVAILABLE';}
}
let soundChoice=false;
function newGame(practice){
  resetInput();saveBest();state=createGame((Date.now()^Math.floor(Math.random()*4294967296))>>>0,{practice});particles=[];texts=[];beams=[];shake=0;lastHUD='';lastAnnouncement='';
  $('proofRef').textContent='Theorem 1.2';$('proofRef').href='classification.html';$('proofQuip').textContent='The referee is sharpening her axe.';$('proofLog').dataset.count='0';
  startGame(state);if(!soundChoice){soundChoice=true;void toggleSound();}
  showPhase();updateHUD(true);
}
function togglePause(){if(state.phase==='playing')setPaused(state,true);else if(state.phase==='paused')setPaused(state,false);else return;showPhase();}
$('start').addEventListener('click',()=>newGame(false));
$('practice').addEventListener('click',()=>newGame(true));
$('sound').addEventListener('click',()=>{soundChoice=true;void toggleSound();});
$('pause').addEventListener('click',togglePause);
const movement={ArrowUp:'up',KeyW:'up',ArrowDown:'down',KeyS:'down',ArrowLeft:'left',KeyA:'left',ArrowRight:'right',KeyD:'right',Space:'attack',ShiftLeft:'dash',ShiftRight:'dash'};
window.addEventListener('keydown',e=>{
  if(e.ctrlKey||e.altKey||e.metaKey)return;
  // Buttons keep their ordinary keyboard activation while in an overlay.
  if(state.phase==='playing'&&movement[e.code]){
    if(e.target instanceof HTMLButtonElement&&e.code==='Space')return;
    e.preventDefault();keys.add(e.code);if(!e.repeat){if(movement[e.code]==='dash')dashPressed=true;if(movement[e.code]==='attack')attackPressed=true;}
  }
  if(state.phase==='playing'&&e.code==='KeyE'&&!e.repeat){e.preventDefault();interact=true;}
  if(['KeyP','Escape'].includes(e.code)&&!e.repeat&&['playing','paused'].includes(state.phase)){e.preventDefault();togglePause();}
  if(e.code==='KeyM'&&!e.repeat){e.preventDefault();soundChoice=true;void toggleSound();}
});
window.addEventListener('keyup',e=>{if(movement[e.code])keys.delete(e.code);});
window.addEventListener('blur',()=>{resetInput();if(state.phase==='playing')togglePause();});
document.addEventListener('visibilitychange',()=>{if(document.hidden&&state.phase==='playing')togglePause();});
for(const b of document.querySelectorAll('[data-hold]')){
  function release(e){held.delete(e.pointerId);if(![...held.values()].includes(b.dataset.hold))b.classList.remove('held');}
  b.addEventListener('pointerdown',e=>{e.preventDefault();if(state.phase!=='playing')return;b.setPointerCapture(e.pointerId);held.set(e.pointerId,b.dataset.hold);b.classList.add('held');if(b.dataset.hold==='dash')dashPressed=true;if(b.dataset.hold==='attack')attackPressed=true;});
  for(const name of ['pointerup','pointercancel','lostpointercapture'])b.addEventListener(name,release);
  b.addEventListener('keydown',e=>{if(['Space','Enter'].includes(e.code)){e.preventDefault();held.set('keyboard-'+b.dataset.hold,b.dataset.hold);b.classList.add('held');if(!e.repeat){if(b.dataset.hold==='dash')dashPressed=true;if(b.dataset.hold==='attack')attackPressed=true;}}});
  b.addEventListener('keyup',e=>{if(['Space','Enter'].includes(e.code)){e.preventDefault();held.delete('keyboard-'+b.dataset.hold);b.classList.remove('held');}});
}
document.querySelector('[data-action="interact"]').addEventListener('click',()=>{interact=true;});
function cursor(e){const r=canvas.getBoundingClientRect();return {x:(e.clientX-r.left)*WIDTH/r.width,y:(e.clientY-r.top)*HEIGHT/r.height};}
canvas.addEventListener('pointermove',e=>{aim=cursor(e);});
canvas.addEventListener('pointerdown',e=>{if(state.phase!=='playing')return;e.preventDefault();canvas.setPointerCapture(e.pointerId);aim=cursor(e);pointerAttack=true;attackPressed=true;});
for(const n of ['pointerup','pointercancel','lostpointercapture'])canvas.addEventListener(n,()=>{pointerAttack=false;});
function loop(now){
  const dt=clamp((now-lastTime)/1000,0,.05);lastTime=now;frame++;
  const active=x=>[...keys].some(k=>movement[k]===x)||[...held.values()].includes(x);
  if(state.phase==='playing'){
    const x=Number(active('right'))-Number(active('left')),y=Number(active('down'))-Number(active('up'));
    step(state,dt,{x,y,attack:active('attack')||pointerAttack||attackPressed,dash:active('dash')||dashPressed,interact,aim:pointerAttack||attackPressed?aim:null});interact=false;attackPressed=false;dashPressed=false;
  }
  sound.setRecital(state.recital>0);effects(drainEvents(state));updateVisual(dt);showPhase();updateHUD();sound.tick();draw();
  // Read-only geometry attributes support accessibility and browser regressions.
  canvas.dataset.x=state.player.x.toFixed(2);canvas.dataset.y=state.player.y.toFixed(2);canvas.dataset.enemies=String(state.enemies.length);canvas.dataset.idea=state.idea||'';canvas.dataset.recital=String(state.recital>0);canvas.dataset.music=state.recital>0?'piano':'chiptune';
  canvas.dataset.splits=String(state.splits);canvas.dataset.pairings=String(state.pairings);canvas.dataset.beers=String(state.beers.length);canvas.dataset.beerStopped=String(state.beerStopped);canvas.dataset.beerDelivered=String(state.beerDelivered);canvas.dataset.hangover=state.hangover.toFixed(2);canvas.dataset.overtime=state.overtime.toFixed(2);canvas.dataset.peaceful=String(state.recital>0);canvas.dataset.dbwAwake=state.dbwAwake.toFixed(2);canvas.dataset.ideas=String(state.ideasFound);requestAnimationFrame(loop);
}
window.addEventListener('pagehide',saveBest);
updateHUD(true);showPhase();draw();requestAnimationFrame(loop);
