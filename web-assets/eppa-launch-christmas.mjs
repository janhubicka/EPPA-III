import {drawCharacter} from "./eppa-launch-cabaret.mjs";
import {createSnowfall} from "./eppa-launch-snow.mjs";
const clamp=x=>Math.max(0,Math.min(1,x)), smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
const lerp=(a,b,t)=>a+(b-a)*t;
export const CHRISTMAS_END=144;
// These are fictional mathematical wishes, never claims of actual results.
export const GIFT_POOLS=[
 ["Sofia",["EPPA for all finite tournaments","Coherent EPPA for Steiner systems","Polynomial-size EPPA witnesses for graphs","A classification of minimal tournament EPPA witnesses"]],
 ["Honza",["A short direct density Hales–Jewett proof","Polynomial density Hales–Jewett with explicit bounds","Rado’s boundedness conjecture","A one-page density structural Ramsey theorem"]],
 ["Jařík",["A short proof of the girth Ramsey theorem","A deterministic density girth Ramsey theorem","Sharp sparse Ramsey bounds","Girth Ramsey for all closed hypergraphs"]],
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
   if(typed.endsWith('chrismas')||typed.endsWith('christmas')){typed='';return true;}return false;
 };
}
export function christmasStage(t){
 if(t<7)return ['snow','Sofia: Snow! SNOW!'];
 if(t<19)return ['battle','Sofia starts a snowball fight!'];
 if(t<27)return ['arrival','Jařík arrives as Santa. Petra brings Vánoční stromeček!'];
 if(t<43)return ['carol','Jařík · Pásli ovce valaši'];
 if(t<55)return ['guitar','Peter · Deck the Halls · guitar'];
 if(t<67)return ['cello','Sofia · O Tannenbaum · cello'];
 if(t<79)return ['clarinet','David Bradley · God Rest Ye Merry, Gentlemen · clarinet'];
 if(t<81)return ['sad','Honza: I have no talent…'];
 if(t<105)return ['comet','Řehořek · A Star for Every Theorem · original Christmas music'];
 if(t<113)return ['give','Řehořek distributes the presents!'];
 if(t<137)return ['gift','Everyone opens their presents together! Even the heavens are cheering!'];
 return ['farewell','Petra takes Vánoční stromeček home. Veselé Vánoce!'];
}
export function createChristmas(W,H,ground,seed=251226){
 const snow=createSnowfall(W,ground,seed);
 return {W,H,ground,snow,gifts:christmasGifts(seed),t:0,step(dt){this.t=Math.min(CHRISTMAS_END,this.t+dt);snow.advanceTo(this.t);}};
}
export function drawChristmas(ctx,w){
 const {W,H,ground:g,t,snow,gifts}=w,stage=christmasStage(t)[0],c=W/2,sz=Math.min(1.45,W/430);
 const line=(a,b,x,y,color,width=1)=>{ctx.beginPath();ctx.strokeStyle=color;ctx.lineWidth=width;ctx.lineCap='round';ctx.moveTo(a,b);ctx.lineTo(x,y);ctx.stroke();};
 const circle=(x,y,r,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();};
 const ellipse=(x,y,rx,ry,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill();};
 const text=(s,x,y,n,color='#fff4d1',weight=750)=>{ctx.font=(weight>=700?'bold ':'')+n+'px sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle=color;ctx.fillText(s,x,y);};
 const poly=(ps,color)=>{ctx.beginPath();ctx.moveTo(...ps[0]);for(const p of ps.slice(1))ctx.lineTo(...p);ctx.closePath();ctx.fillStyle=color;ctx.fill();};
 const star=(x,y,r,color)=>{let ps=[];for(let i=0;i<10;i++){let a=-Math.PI/2+i*Math.PI/5,d=i%2?r*.42:r;ps.push([x+d*Math.cos(a),y+d*Math.sin(a)]);}poly(ps,color);};
 const box=(x,y,r,color,open=false)=>{ctx.fillStyle=color;ctx.fillRect(x-r,y-r*1.2,r*2,r*1.5);ctx.fillStyle='#ffdc8c';ctx.fillRect(x-r*.16,y-r*1.2,r*.32,r*1.5);ctx.fillRect(x-r,y-r*.65,r*2,r*.22);ctx.save();ctx.translate(x,y-r*1.2);if(open){ctx.translate(r*.8,-r*.55);ctx.rotate(.55);}ctx.fillStyle=color;ctx.fillRect(-r*1.12,-r*.32,r*2.24,r*.38);ctx.fillStyle='#ffdc8c';ctx.fillRect(-r*.16,-r*.32,r*.32,r*.38);line(0,-r*.32,-r*.42,-r*.65,'#ffdc8c',2);line(0,-r*.32,r*.42,-r*.65,'#ffdc8c',2);ctx.restore();};
 // The caller has rendered the ordinary launch sky, moon, terrain,
 // launch pad, snowfall accumulation, and permanent workshop.
 const base=g-3,treeY=g-11*sz,tableY=g-21*sz;
 let treeX=c;
 if(t<27)treeX=lerp(W+65*sz,c,smooth((t-19)/8));
 if(t>=137)treeX=lerp(c,W+100*sz,smooth((t-137)/7));
 function tree(x,y){
   const h=Math.min(235*sz,W<850?230:g-365),r=h*.34;
   ctx.fillStyle='#805137';ctx.fillRect(x-6*sz,y-25*sz,12*sz,25*sz);
   for(let i=3;i>=0;i--){const a=i/4;poly([[x,y-h+(.54*h)*a],[x-r*(.46+.18*i),y-h+(.44+.15*i)*h],[x+r*(.46+.18*i),y-h+(.44+.15*i)*h]],['#1f8368','#1b735b','#17614e','#12503f'][i]);}
   for(let j=0;j<20;j++){const f=(j+1)/22,y0=y-h+f*h*.90,x0=x+Math.sin(j*3.1)*f*r*.83;circle(x0,y0,(2.6+j%2)*sz,['#ffdb8d','#f39983','#a9dcff'][j%3]);}
   for(let j=0;j<14;j++){let f=j/14;circle(x+Math.sin(j*2.5)*f*r*.7,y-h+f*h,.9*sz,'#fff6b8');}
   star(x,y-h-2*sz,13*sz,'#ffdf76');
   text('Vánoční stromeček',x,y-46*sz,Math.min(11*sz,W*.032),'#fff4d1');
 }

 const names=['Sofia','Honza','DBW','Peter','Řehořek','Jařík','Petra'];
 const actor=(name,x,y,options={})=>{ellipse(x,y+2,11*sz,3*sz,'#111f3766');drawCharacter(ctx,w,{line,circle,text},name,x,y,{scale:sz,happy:true,...options,santa:name==='Jařík',nameOffsetY:name==='Jařík'?-10*sz:0});};
 const dance=t>=27&&t<79||t>=81&&t<105;
 let positions=names.map((name,i)=>{
   let x=W*(.10+.8*i/6),y=base,walk=0,pose='stand';
   if(t<19&&i<5){x=W*(.15+.7*i/4)+Math.sin(t*2+i)*Math.min(12,W*.025);pose=t<7?(i===0?'cheer':'stars'):Math.sin(t*5+i)>0?'snowthrow':'avoid';y-=i===0&&t<7?Math.abs(Math.sin(t*7))*5:0;}
   if(t>=19&&t<27&&i<5){x=lerp(x,W*(.22+.56*i/4),smooth((t-19)/2));}
   if(i===5&&t<27){x=lerp(-38*sz,W*.08,smooth((t-19)/8));walk=1.5;}
   if(i===6&&t<27){x=treeX+22*sz;walk=1.5;pose="push";}
   if(dance){const a=(t-27)*.73+i*2*Math.PI/7;
     const join=smooth((t-27)/2.0),rx=Math.min(W*.35,140*sz);x=lerp(x,c+Math.cos(a)*rx,join);y=lerp(y,treeY+Math.sin(a)*29*sz,join);walk=1.7;pose='cheer';}
   if(t>=137&&i===6){x=treeX+22*sz;walk=1.5;pose="push";}
   if(t>=105&&t<137){x=W*(.065+.87*i/6);y=g+17*sz;
     if(t>=113){pose=t<114?'work':'cheer';y-=Math.abs(Math.sin(t*7+i*.8))*5*sz;}}
   if(t>=137&&i!==6){x=W*(.065+.87*i/6);pose='cheer';}
   return {name,x,y,walk,pose,i};
 });
 const musician={carol:'Jařík',guitar:'Peter',cello:'Sofia',clarinet:'DBW',comet:'Řehořek'}[stage];
 if(musician&&stage!=='comet'){let a=positions.find(p=>p.name===musician);a.x=c-W*.35;a.y=base;a.pose='stand';a.walk=0;}
 function instrument(a){
   const {x,y,name}=a;ctx.save();ctx.translate(x,y);ctx.scale(sz,sz);
   if(name==='Peter'){ellipse(8,-25,9,10,'#c48c4e');ellipse(14,-31,6,7,'#e1a557');circle(11,-29,3,'#65432d');line(14,-34,29,-45,'#b67e45',5);line(8,-27,29,-45,'#f3d9b2',.7);line(8,-26,15,-32,'#efc5a4',2);}
   if(name==='Sofia'){ellipse(8,-14,8,13,'#b77139');ellipse(8,-25,6,8,'#d39054');line(8,-21,8,-45,'#724731',4);line(8,-40,8,-2,'#f1e0a6',.7);line(8,-2,8,4,'#795d42',1);line(-3+4*Math.sin(t*6),-20,21+4*Math.sin(t*6),-16,'#e6d5bd',2);}
   if(name==='DBW'){line(2,-40,16,-14,'#171c29',4);for(let i=0;i<5;i++)circle(5+i*2.1,-34+i*3.8,1,'#f7d8ab');ellipse(16,-14,3,2,'#11202b');}
   ctx.restore();
 }
 // Painter's algorithm based on each object’s contact with the ground.
 // Back dancers are genuinely occluded by both the tree and the table.
 const layers=[];
 if(t>=19)layers.push({y:treeY,draw(){tree(treeX,treeY);}});
 if(t>=27&&t<137)layers.push({y:tableY+28*sz,draw(){
   line(c-35*sz,tableY,c-40*sz,tableY+28*sz,'#886446',5*sz);line(c+35*sz,tableY,c+40*sz,tableY+28*sz,'#886446',5*sz);
   ellipse(c,tableY,47*sz,15*sz,'#b93144');ellipse(c,tableY-2*sz,44*sz,12*sz,'#f6ead1');
   for(let i=0;i<5;i++)circle(c+(i-2)*14*sz,tableY,3*sz,'#b98746');
   line(c,tableY,c,tableY-17*sz,'#fff0c9',3);circle(c,tableY-19*sz,3*sz,'#ffd472');
 }});
 for(const a of positions.filter(a=>t>=19||a.i<5))layers.push({y:a.y,draw(){
   actor(a.name,a.x,a.y,{pose:a.pose,walk:a.walk,sad:stage==='sad'&&a.name==='Honza',happy:!(stage==='sad'&&a.name==='Honza'),speaking:(musician===a.name&&stage==='carol')||(stage==='gift'&&a.name!=='Řehořek')});
   if(musician===a.name&&['guitar','cello','clarinet'].includes(stage))instrument(a);
   if(t>=105&&t<137&&a.name!=='Řehořek'){
     const i=gifts.findIndex(q=>q[0]===a.name),unwrapped=t>=113+i*.09;
     if(i>=0&&t>=105+(i+1)*1.2){box(a.x+10*sz,a.y-7*sz,6.7*sz,['#aa4158','#4d9d92','#426fa5'][i%3],unwrapped);
       if(unwrapped&&a.name!=='Petra'){
         ctx.save();ctx.translate(a.x+15*sz,a.y-36*sz);ctx.rotate(-.16+.1*Math.sin(t*5+i));ctx.fillStyle='#ffefd2';ctx.fillRect(-6*sz,-10*sz,12*sz,20*sz);
         text('QED',0,0,5.5*sz,'#235667');ctx.restore();
       }
     }
   }
 }});
 layers.sort((a,b)=>a.y-b.y).forEach(o=>o.draw());
 if(stage==='battle'&&snow.landed>0){for(let k=0;k<28;k++){let u=(t-7-k*.39)/.78;if(u<0||u>1)continue;let from=k%2?1+k%4:0,to=from===0?1+k%4:0;let a=positions[from],b=positions[to];circle(lerp(a.x,b.x,u),lerp(a.y,b.y,u)-34*sz-160*sz*u*(1-u),3.7*sz,'#fff');}}
 if(stage==='give'&&t<112.2){let i=Math.min(5,Math.floor((t-105)/1.2)),target=positions.find(a=>a.name===gifts[i][0]),robot=positions[4],f=clamp((t-105-i*1.2)/1.2);box(lerp(robot.x,target.x,f),lerp(robot.y,target.y,f)-25*sz-80*sz*f*(1-f),9*sz,'#bd445e');}
 if(t>=114&&t<144){const p=positions[6];actor('Secretary',p.x-8*sz,p.y+18*sz,{robot:true,scale:sz*.70});}
 if(stage==='comet'){
   const r=positions[4];for(let j=0;j<7;j++){let f=(t*1.1+j/7)%1;ctx.save();ctx.globalAlpha=(1-f)*.8;text(['♪','♫','✧'][j%3],r.x+Math.sin(j*3.1+t*2)*33*sz,r.y-65*sz-f*63*sz,12*sz,'#ffecaa');ctx.restore();}
   if(t>=82&&t<96){const f=clamp((t-82)/14),x=lerp(-30,W+30,f),y=146+23*Math.sin(f*Math.PI);
   for(let i=28;i>0;i--)line(x-i*4*sz,y+i*1.4*sz,x-(i-1)*4*sz,y+(i-1)*1.4*sz,'rgba(255,222,144,'+(.03+.5*(1-i/28))+')',Math.max(1,7*sz*(1-i/28)));
   star(x,y,14*sz,'#fff3b1');}
 }
 if(t>=91&&t<141){
   const heavens=['Erdős','Euler','Gauss','Ramsey','Rado','Noether'];
   const rr=Math.min(17,W*.042),bright=t>=113?1:0;
   // Two graceful arcs below the HUD; the central sky and tree stay clear.
   const coords=[[.095,205],[.255,169],[.41,205],[.59,205],[.745,181],[.905,205]];
   for(let i=0;i<heavens.length;i++){
     const [xf,yy0]=coords[i],xx=W*xf,yy=yy0+1.5*Math.sin(t*1.2+i);
     ctx.save();ctx.globalAlpha=smooth((t-91)/1.8)*smooth((141-t)/3);
     circle(xx,yy,rr*1.55,bright?'#ffd57433':'#f4cb6c15');
     star(xx,yy,rr*(1+.07*Math.sin(t*3+i)),bright?'#ffe09a':'#eec978');
     circle(xx,yy,rr*.55,'#fff2c4');circle(xx-rr*.19,yy-rr*.1,rr*.06,'#544251');circle(xx+rr*.19,yy-rr*.1,rr*.06,'#544251');
     ctx.strokeStyle='#544251';ctx.lineWidth=1.4;ctx.beginPath();ctx.arc(xx,yy+rr*.02,rr*.24,0,Math.PI);ctx.stroke();
     text(heavens[i],xx,yy+rr+10,Math.min(12,W*.029),'#ffedbc');
     if(bright){for(let k=0;k<4;k++){const a=t*1.3+k*Math.PI*.5+i,rad=rr*(1.3+.22*Math.sin(t*4+k));star(xx+Math.cos(a)*rad,yy+Math.sin(a)*rad,2.4,'#fff8d7');}}
     ctx.restore();
   }
 }
 if(stage==='carol'){
   const verse=t<34?'Pásli ovce valaši':t<37?'při betlémské salaši':'Hajdom, hajdom, tydlidom!';
   text(verse,c,Math.min(175,H*.25),Math.min(19,W*.046),'#fff4d1');
 }
 if(stage==='sad'){const a=positions[1];text('I have no talent…',a.x,a.y-84*sz,Math.min(15*sz,W*.037),'#d0e7ff');}
 if(stage==='gift'){
   // Each recipient gets its own simultaneous, readable announcement.
   // Two wings avoid the tree; at phone width the cards sit above its crown.
   const cw=Math.min(284,W*.46),ch=W<540?55:54,top=239,fs=Math.min(13,W*.031);
   for(let i=0;i<gifts.length;i++){
     const [name,gift]=gifts[i],col=Math.floor(i/3),row=i%3,x=col?W-cw/2-5:cw/2+5,y=top+row*(ch+4);
     const f=smooth((t-113-i*.09)/.65);if(f<=0)continue;
     ctx.save();ctx.globalAlpha=f;
     ctx.fillStyle='#142e46ee';ctx.fillRect(x-cw/2,y,cw,ch);ctx.strokeStyle='#e8cc8d';ctx.strokeRect(x-cw/2+.5,y+.5,cw-1,ch-1);
     text(name+' · HURRAH!',x,y+10,fs,'#ffe39c');
     ctx.font='bold '+fs+'px sans-serif';const rows=[];let rowText='';
     for(const word of gift.split(' ')){if(rowText&&ctx.measureText(rowText+' '+word).width>cw-12){rows.push(rowText);rowText=word;}else rowText+=(rowText?' ':'')+word;}if(rowText)rows.push(rowText);
     const fss=Math.min(fs,(ch-28)/Math.max(1,rows.length-1)-1);
     for(let j=0;j<rows.length;j++)text(rows[j],x,y+22+j*(fss+1),fss,'#fff8df');
     ctx.restore();
   }
   // The persistent HUD already marks the entire scene as fictional.
 }
 snow.drawAir(ctx);
}

// Traditional public-domain melodies in original, deliberately simple
// arrangements; the finale is an original melody with luminous arpeggios.
function score(start,notes,beat,kind){
 let t=start;return notes.map(([note,d=1,v='ah'])=>{const e={time:t,note,duration:d*beat*.91,kind,v};t+=d*beat;return e;});
}
const pasli=[[55,1,'ah'],[62,1,'eh'],[62,1,'oh'],[60,1,'eh'],[59,1,'ah'],[60,1,'ah'],[62,2,'eh'],[55,1,'eh'],[62,1,'eh'],[62,1,'eh'],[60,1,'eh'],[59,1,'ah'],[57,1,'ah'],[55,2,'eh'],[59,1,'ah'],[59,1,'oh'],[59,1,'ah'],[60,1,'oh'],[59,1,'eh'],[57,1,'eh'],[55,2,'oh']];
const deck=[[79,1.5],[77,.5],[76,1],[74,1],[72,1],[74,1],[76,1],[72,1],[74,.5],[76,.5],[77,.5],[74,.5],[76,1.5],[74,.5],[72,2]];
const tannen=[[55,1],[60,1.5],[60,.5],[60,2],[62,1],[64,1.5],[64,.5],[64,2],[64,1],[62,.5],[64,.5],[65,1],[59,1],[62,1],[60,2]];
const merry=[[57,1],[57,1],[64,1],[64,1],[62,1],[60,1],[59,1],[57,1],[55,1],[57,1],[59,1],[60,1],[62,2],[64,2]];
const finale=[[72,1],[76,1],[79,2],[81,1],[79,1],[76,2],[74,1],[77,1],[81,2],[79,1],[77,1],[74,2],[72,1],[76,1],[83,2],[84,1],[83,1],[79,2],[76,1],[74,1],[72,3]];
// Continuous chamber ensemble throughout the entire special. Bass and
// arpeggiated harmony support each solo, and continue through the presents.
const CHORDS=[[48,55,60,64,67],[50,57,62,65,69],[52,59,64,67,71],[41,53,57,60,65],[43,55,59,62,67],[45,52,57,60,64],[47,54,59,62,66],[50,57,62,66,69],[43,55,60,64,67]];
function fillPhrase(start,end,phrase,b,kind){let out=[],t=start;
 const length=phrase.reduce((sum,n)=>sum+(n[1]??1),0)*b;
 while(t<end){out.push(...score(t,phrase,b,kind).filter(e=>e.time<end).map(e=>({...e,duration:Math.min(e.duration,end-e.time+.09)})));t+=length;}
 return out;
}
const sections=[
 [0,27,finale,.45,'star',0], [27,43,pasli,.49,'voice',4],
 [43,55,deck,.48,'guitar',0], [55,67,tannen,.48,'cello',0],
 [67,79,merry,.52,'clarinet',5], [79,81,[[60,1],[59,1],[57,2]],.49,'guitar',5],
 [81,105,finale,.57,'star',0], [105,137,[...deck,...finale],.45,'guitar',0],
 [137,144,[[76],[74],[72,2],[67],[72,3]],.51,'star',0]
];
const EVENTS=[];
for(const [start,end,phrase,beat,kind,home] of sections){
 const lead=fillPhrase(start,end,phrase,beat,kind);EVENTS.push(...lead);
 let previous=home;
 for(let t=start;t<end;t+=4*beat){
   const notes=lead.filter(e=>e.time<t+4*beat&&e.time+e.duration>t);
   const value=(chord,i)=>notes.reduce((s,n)=>s+(chord.some(x=>x%12===n.note%12)?Math.min(2,n.duration/beat):0),0)+(i===home?.34:0)+(i===previous?.19:0);
   const rank=CHORDS.map((c,i)=>[i,value(c,i)]).sort((a,b)=>b[1]-a[1]);
   const chord=CHORDS[previous=rank[0][0]];
   EVENTS.push({time:t,note:chord[0],duration:Math.min(beat*4.08,end-t+.15),kind:'bass'});
   if(kind==='star'&&start===81)EVENTS.push({time:t,note:chord[2]-12,duration:Math.min(beat*4.2,end-t+.1),kind:'pad'});
   for(let j=0;j<4&&t+j*beat<end;j++)EVENTS.push({time:t+j*beat,note:chord[1+j],duration:beat*1.75,kind:'bell'});
 }
}
EVENTS.sort((a,b)=>a.time-b.time);
export function christmasScoreBetween(from,to){return EVENTS.filter(e=>e.time>from&&e.time<=to);}
