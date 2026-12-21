import {drawCharacter} from "./eppa-launch-cabaret.mjs";
import {createSnowfall} from "./eppa-launch-snow.mjs";
const clamp=x=>Math.max(0,Math.min(1,x)), smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
const lerp=(a,b,t)=>a+(b-a)*t;
export const CHRISTMAS_END=144;
export const GIFTS=[
 ["Sofia","EPPA for tournaments"],["Honza","Density Hales–Jewett"],["Jařík","A short proof of the girth Ramsey theorem"],
 ["DBW","Big Ramsey degrees for pseudotrees"],["Peter","A short proof of the group Ramsey theorem"],["Petra","Her own robotic secretary"]
];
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
 if(t<84)return ['sad','Honza: I have no talent…'];
 if(t<105)return ['comet','Řehořek · A Star for Every Theorem · original Christmas music'];
 if(t<113)return ['give','Řehořek distributes the presents!'];
 if(t<137){const i=Math.min(5,Math.floor((t-113)/4));return ['gift',GIFTS[i][0]+' unwraps a Christmas wish'];}
 return ['farewell','Petra takes Vánoční stromeček home. Veselé Vánoce!'];
}
export function createChristmas(W,H,ground){
 const snow=createSnowfall(W,ground,251226);
 return {W,H,ground,snow,t:0,step(dt){this.t=Math.min(CHRISTMAS_END,this.t+dt);snow.advanceTo(this.t);}};
}
export function drawChristmas(ctx,w){
 const {W,H,ground:g,t,snow}=w,stage=christmasStage(t)[0],c=W/2,sz=Math.min(1.7,W/420);
 const line=(a,b,x,y,color,width=1)=>{ctx.beginPath();ctx.strokeStyle=color;ctx.lineWidth=width;ctx.lineCap='round';ctx.moveTo(a,b);ctx.lineTo(x,y);ctx.stroke();};
 const circle=(x,y,r,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();};
 const ellipse=(x,y,rx,ry,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill();};
 const text=(s,x,y,n,color='#fff4d1',weight=750)=>{ctx.font=(weight>=700?'bold ':'')+n+'px sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle=color;ctx.fillText(s,x,y);};
 const poly=(ps,color)=>{ctx.beginPath();ctx.moveTo(...ps[0]);for(const p of ps.slice(1))ctx.lineTo(...p);ctx.closePath();ctx.fillStyle=color;ctx.fill();};
 const star=(x,y,r,color)=>{let ps=[];for(let i=0;i<10;i++){let a=-Math.PI/2+i*Math.PI/5,d=i%2?r*.42:r;ps.push([x+d*Math.cos(a),y+d*Math.sin(a)]);}poly(ps,color);};
 const box=(x,y,r,color,open=false)=>{ctx.fillStyle=color;ctx.fillRect(x-r,y-r*1.2,r*2,r*1.5);ctx.fillStyle='#ffdc8c';ctx.fillRect(x-r*.16,y-r*1.2,r*.32,r*1.5);ctx.fillRect(x-r,y-r*.65,r*2,r*.22);ctx.save();ctx.translate(x,y-r*1.2);if(open){ctx.translate(r*.8,-r*.55);ctx.rotate(.55);}ctx.fillStyle=color;ctx.fillRect(-r*1.12,-r*.32,r*2.24,r*.38);ctx.fillStyle='#ffdc8c';ctx.fillRect(-r*.16,-r*.32,r*.32,r*.38);line(0,-r*.32,-r*.42,-r*.65,'#ffdc8c',2);line(0,-r*.32,r*.42,-r*.65,'#ffdc8c',2);ctx.restore();};
 const sky=ctx.createLinearGradient(0,0,0,H);sky.addColorStop(0,'#09162f');sky.addColorStop(.63,'#233c5d');sky.addColorStop(1,'#51617b');ctx.fillStyle=sky;ctx.fillRect(0,0,W,H);
 for(let i=0;i<82;i++)circle((i*97.37)%W,95+(i*61.73)%(g-160),.5+(i%3)*.35,'#c8dcf7');
 for(let k=0;k<3;k++){let ps=[[0,g+10]];for(let j=0;j<=24;j++)ps.push([W*j/24,g-37-k*17-15*Math.sin(j*.73+k)]);ps.push([W,H],[0,H]);poly(ps,['#354967','#283b56','#1e334b'][k]);}
 ctx.fillStyle='#13243c';ctx.fillRect(0,g,W,H-g);
 ctx.fillStyle='#52627a';ctx.fillRect(c-44*sz,g-10,88*sz,10);
 snow.drawGround(ctx);
 const base=g-3,treeY=g-6,tableY=g-75*sz;
 let treeX=c;
 if(t<27)treeX=lerp(W+65*sz,c,smooth((t-19)/8));
 if(t>=137)treeX=lerp(c,W+100*sz,smooth((t-137)/7));
 function tree(x,y){
   const h=Math.min(235*sz,g-165),r=h*.31;
   ctx.fillStyle='#805137';ctx.fillRect(x-6*sz,y-25*sz,12*sz,25*sz);
   for(let i=3;i>=0;i--){const a=i/4;poly([[x,y-h+(.54*h)*a],[x-r*(.46+.18*i),y-h+(.44+.15*i)*h],[x+r*(.46+.18*i),y-h+(.44+.15*i)*h]],['#1f8368','#1b735b','#17614e','#12503f'][i]);}
   for(let j=0;j<20;j++){const f=(j+1)/22,y0=y-h+f*h*.90,x0=x+Math.sin(j*3.1)*f*r*.83;circle(x0,y0,(2.6+j%2)*sz,['#ffdb8d','#f39983','#a9dcff'][j%3]);}
   for(let j=0;j<14;j++){let f=j/14;circle(x+Math.sin(j*2.5)*f*r*.7,y-h+f*h,.9*sz,'#fff6b8');}
   star(x,y-h-2*sz,13*sz,'#ffdf76');
   text('Vánoční stromeček',x,y-14*sz,Math.min(13*sz,W*.039),'#fff4d1');
 }
 if(t>=19)tree(treeX,treeY);
 const names=['Sofia','Honza','DBW','Peter','Řehořek','Jařík','Petra'];
 const actor=(name,x,y,options={})=>{ellipse(x,y+2,11*sz,3*sz,'#111f3766');drawCharacter(ctx,w,{line,circle,text},name,x,y,{scale:sz,happy:true,...options,santa:name==='Jařík',nameOffsetY:name==='Jařík'?-10*sz:0});};
 const dance=t>=27&&t<79||t>=84&&t<105;
 let positions=names.map((name,i)=>{
   let x=W*(.10+.8*i/6),y=base,walk=0,pose='stand';
   if(t<19&&i<5){x=W*(.15+.7*i/4)+Math.sin(t*2+i)*Math.min(12,W*.025);pose=t<7?(i===0?'cheer':'stars'):Math.sin(t*5+i)>0?'snowthrow':'avoid';y-=i===0&&t<7?Math.abs(Math.sin(t*7))*5:0;}
   if(t>=19&&t<27&&i<5){x=lerp(x,W*(.22+.56*i/4),smooth((t-19)/2));}
   if(i===5&&t<27){x=lerp(-38*sz,W*.08,smooth((t-19)/8));walk=1.5;}
   if(i===6&&t<27){x=treeX+22*sz;walk=1.5;pose="push";}
   if(dance){const a=t*.66+i*2*Math.PI/7;x=c+Math.cos(a)*W*.33;y=tableY+44*sz+Math.sin(a)*30*sz;walk=1.7;pose='cheer';}
   if(t>=137&&i===6){x=treeX+22*sz;walk=1.5;pose="push";}
   if(t>=105&&t<137){x=W*(.075+.85*i/6);y=base;}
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
 if(t>=27&&t<137){
   // The round dance is depth-sorted around a real table, not a row.
   const table=()=>{line(c-35*sz,tableY,c-40*sz,tableY+48*sz,'#886446',5*sz);line(c+35*sz,tableY,c+40*sz,tableY+48*sz,'#886446',5*sz);ellipse(c,tableY,55*sz,19*sz,'#b93144');ellipse(c,tableY-2*sz,52*sz,15*sz,'#f6ead1');for(let i=0;i<5;i++){circle(c+(i-2)*18*sz,tableY,4*sz,'#b98746');}line(c,tableY,c,tableY-20*sz,'#fff0c9',3);circle(c,tableY-22*sz,3*sz,'#ffd472');};
   for(const a of positions.filter(a=>a.y<tableY+13*sz).sort((a,b)=>a.y-b.y))actor(a.name,a.x,a.y,{pose:a.pose,walk:a.walk});
   table();
 }
 const front=positions.filter(a=>t>=19||a.i<5).filter(a=>!(t>=27&&t<137&&a.y<tableY+13*sz)).sort((a,b)=>a.y-b.y);
 for(const a of front){
   actor(a.name,a.x,a.y,{pose:a.pose,walk:a.walk,sad:stage==='sad'&&a.name==='Honza',happy:!(stage==='sad'&&a.name==='Honza'),speaking:musician===a.name&&stage==='carol'});
   if(musician===a.name&&['guitar','cello','clarinet'].includes(stage))instrument(a);
   if(t>=105&&t<137&&a.name!=='Řehořek'){const i=GIFTS.findIndex(q=>q[0]===a.name);if(i>=0&&t>=105+i*1.2)box(a.x+13*sz,a.y-7*sz,8*sz,['#aa4158','#4d9d92','#426fa5'][i%3],t>=113+i*4);}
 }
 if(stage==='battle'&&snow.landed>0){for(let k=0;k<28;k++){let u=(t-7-k*.39)/.78;if(u<0||u>1)continue;let from=k%2?1+k%4:0,to=from===0?1+k%4:0;let a=positions[from],b=positions[to];circle(lerp(a.x,b.x,u),lerp(a.y,b.y,u)-34*sz-160*sz*u*(1-u),3.7*sz,'#fff');}}
 if(stage==='give'){let i=Math.min(5,Math.floor((t-105)/1.2)),target=positions.find(a=>a.name===GIFTS[i][0]),robot=positions[4],f=clamp((t-105-i*1.2)/1.2);box(lerp(robot.x,target.x,f),lerp(robot.y,target.y,f)-25*sz-80*sz*f*(1-f),9*sz,'#bd445e');}
 if(t>=133&&t<144){const p=positions[6];actor('Secretary',p.x-22*sz,p.y,{robot:true,scale:sz*.75});}
 if(stage==='comet'){
   const r=positions[4];for(let j=0;j<7;j++){let f=(t*1.1+j/7)%1;ctx.save();ctx.globalAlpha=(1-f)*.8;text(['♪','♫','✧'][j%3],r.x+Math.sin(j*3.1+t*2)*33*sz,r.y-65*sz-f*63*sz,12*sz,'#ffecaa');ctx.restore();}
   const f=clamp((t-85)/14),x=lerp(-30,W+30,f),y=150+70*Math.sin(f*Math.PI);
   for(let i=28;i>0;i--)line(x-i*4*sz,y+i*1.4*sz,x-(i-1)*4*sz,y+(i-1)*1.4*sz,'rgba(255,222,144,'+(.03+.5*(1-i/28))+')',Math.max(1,7*sz*(1-i/28)));
   star(x,y,14*sz,'#fff3b1');
   const heavens=['Erdős','Euler','Gauss','Ramsey','Rado','Noether'];
   for(let i=0;i<heavens.length;i++){let xx=W*(.12+.76*(i%3)/2),yy=235+Math.floor(i/3)*86;star(xx,yy,24*sz,'#efc86c');circle(xx,yy,12*sz,'#ffe9b0');circle(xx-4*sz,yy-2*sz,1.3*sz,'#544251');circle(xx+4*sz,yy-2*sz,1.3*sz,'#544251');line(xx-4*sz,yy+3*sz,xx,yy+6*sz,'#544251',1.5);line(xx,yy+6*sz,xx+4*sz,yy+3*sz,'#544251',1.5);text(heavens[i],xx,yy+33*sz,12*sz);}
 }
 if(stage==='carol'){
   const verse=t<34?'Pásli ovce valaši':t<37?'při betlémské salaši':'Hajdom, hajdom, tydlidom!';
   text(verse,c,Math.min(175,H*.25),Math.min(19,W*.046),'#fff4d1');
 }
 if(stage==='sad'){const a=positions[1];text('I have no talent…',a.x,a.y-84*sz,Math.min(15*sz,W*.037),'#d0e7ff');}
 if(stage==='gift'){
   const i=Math.min(5,Math.floor((t-113)/4)),[name,gift]=GIFTS[i],y=H*.36;
   ctx.fillStyle='#142e46e9';ctx.fillRect(W*.06,y-47,W*.88,112);ctx.strokeStyle='#e8cc8d';ctx.strokeRect(W*.06,y-47,W*.88,112);
   text(name+' · Christmas wish',c,y-27,Math.min(15,W*.04),'#e9c983');
   const words=gift.split(' '),rows=[],fontSize=Math.min(22,W*.047);ctx.font='bold '+fontSize+'px sans-serif';let row='';for(const word of words){if(ctx.measureText(row+' '+word).width>W*.79&&row){rows.push(row);row=word;}else row+=(row?' ':'')+word;}if(row)rows.push(row);
   for(let j=0;j<rows.length;j++)text(rows[j],c,y+3+j*20,Math.min(22,W*.047),'#fff8df');
   text('An imaginary festive present',c,y+51,Math.min(11,W*.03),'#b8cce4',550);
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
const EVENTS=[
 ...score(27,[...pasli,...pasli.slice(14)],.49,'voice'),
 ...score(43,[...deck,...deck.slice(0,7)],.48,'guitar'),
 ...score(55,[...tannen,...tannen.slice(0,6)],.48,'cello'),
 ...score(67,[...merry,...merry.slice(0,6)],.52,'clarinet'),
 ...score(84,finale,.66,'star'),
 ...Array.from({length:32},(_,i)=>({time:84+i*.62,note:[48,55,64,67,50,57,65,69,45,52,60,64,43,50,59,62][i%16],duration:1.75,kind:'pad'})),
 ...score(105,[[72],[76],[79],[84],[79],[76],[72,2]],.48,'guitar'),
 ...score(137,[[76],[74],[72,2],[67],[72,3]],.7,'star')
].sort((a,b)=>a.time-b.time);
export function christmasScoreBetween(from,to){return EVENTS.filter(e=>e.time>from&&e.time<=to);}
