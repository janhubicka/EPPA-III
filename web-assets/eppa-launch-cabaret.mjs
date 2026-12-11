// Fictional EPPA celebration sketches. Procedural drawing only.
const episodes=[
 ["The finish-line theorem","Řehoř: I am already carrying you over the finish line!"],
 ["The imaginary SB invasion","Sam: one more row? Řehoř: compress the table!"],
 ["The FINAL-final-final version","DBW: a tiny correction. Řehořek: all 72 pages. Again."],
 ["Sofia vs. the subconstituents","Some graphs are not ready for their classification."],
 ["The sleeping co-author lemma","Peter wakes up: a much prettier proof appears."],
 ["Chris saves the seminar","Classical piano: even the Schläfli graph calms down."],
 ["The dreaded letter c","Honza: c. Řehořek: another million graphs?!"],
 ["The compression theorem","The graphs fit. The suitcase has other ideas."],
 ["The twins' family dispute","EPPA and coherent EPPA: identical twins? Not quite."],
 ["The sauna corollary","DBW celebrates a theorem. The next proof is waiting."],
 ["Honorary co-authorship","Lean: kernel checked. Řehoř: where is my medal?"],
 ["The British spelling audit","Colour. Neighbour. Generalise. Rocket fuel: petrol."],
 ["A very Czech corollary","Honza gets a beer: all the Řehořeks work overtime."],
 ["GitHub Actions versus infinity","The budget is finite. Honza’s research programme is not."],
 ["The AllTrans expedition","Order 42 first. Then 40. Nobody mention 44 or 46."],
 ["The arXiv suitcase diet","31 orders in the suitcase. 27 if the suitcase refuses."],
 ["The missing Pictures directory","There are 49 figures. The ZIP has thoughtfully supplied zero."],
 ["The trial of the overfull boxes","The accused: four boxes. Maximum offence: 2.24 pt."],
 ["The wandering theorem number","Theorem 1.2 becomes 1.3. The classifier requests a recount."],
 ["The one-third expedition","Below one half, the classification theorem cannot save you."],
 ["The nauty–dejavu race","Different runners, identical results. Řehořek checks the checksum."],
 ["The Lean marker parade","Verified statement, related result, partial proof: read the labels!"],
 ["The EPPA number factory","1, 2, 4, 9, 27, 64, 224… Where is the next one?"],
 ["The comment-removal theorem","72 pages before. 72 pages after. Not a pixel out of place."]
];
export function drawCabaret(ctx,world,{line,poly,circle,text,roman,graphTemplate}){
 const age=world.age,start=world.ignition+6,slots=5;
 if(age<start)return;
 const duration=(world.cycleDuration-start)/slots,elapsed=(age-start)/duration;
 const part=Math.min(slots-1,Math.max(0,Math.floor(elapsed))),u=Math.max(0,Math.min(1,elapsed-part));
 const i=((world.volume-3)*slots+part)%episodes.length;
 const W=340,H=178,z=Math.min(1.42,(world.W-16)/W),floor=130;
 const gold="#ffe39c",green="#a2e9cf",blue="#cce2f4";
 function actor(name,x,y,o={}){
  const shirt=o.shirt||"#8ba6ca",sz=o.scale||1,walk=o.walk||0,pose=o.pose||"stand";
  ctx.save();ctx.translate(x,y);ctx.scale(sz,sz);
  if(pose==="sleep"){ctx.rotate(-Math.PI/2);ctx.translate(0,-7);}
  const s=Math.sin(world.t*10+walk)*walk*2.5;
  line(-4,-16,-6+s,0,"#c8d5e7",4);line(5,-16,7-s,0,"#aebed5",4);
  ctx.fillStyle=shirt;ctx.fillRect(-10,-35,20,20);
  line(-9,-30,-17,-24+(pose==="push"?0:s),"#efc5a4",3.8);
  line(9,-30,pose==="push"?-18:18,pose==="push"?-22:-24-s,"#efc5a4",3.8);
  if(name==="Sofia"){circle(0,-44,11,"#55354c");circle(7,-37,6,"#55354c");}
  if(o.robot){
   ctx.fillStyle="#c3d8eb";ctx.fillRect(-10,-54,20,18);
   ctx.fillStyle="#233b57";ctx.fillRect(-8,-51,16,10);
   circle(-4,-46,2,"#9bf2e5");circle(4,-46,2,"#9bf2e5");
   line(0,-54,0,-60,"#c5dbec",2);circle(0,-61,2.6,gold);
   text("Ř",0,-24,12,"#283b55",850);
  }else{
   circle(0,-45,9,"#efc5a4");
   ctx.fillStyle=name==="Peter"?"#d8d5ca":name==="Sofia"?"#55354c":"#6c5051";
   ctx.fillRect(-7,-53,14,5);
   if(name==="DBW"||name==="Peter"){ctx.strokeStyle="#303e54";ctx.lineWidth=1;ctx.strokeRect(-6,-48,5,4);ctx.strokeRect(1,-48,5,4);line(-1,-46,1,-46,"#303e54");}
   if(name==="Peter")circle(0,-40,4,"#e0d7c8");
   if(o.spy){ctx.fillStyle="#28324c";ctx.fillRect(-13,-54,26,4);ctx.fillRect(-8,-63,16,11);ctx.fillRect(-8,-48,16,5);}
   else if(pose!=="sleep"){circle(-3,-45,1,"#233b57");circle(3,-45,1,"#233b57");}
  }
  ctx.restore();
  text(name,x,y-(pose==="sleep"?36:65)*sz,10,"#ffebc9",800);
 }
 function paper(x,y,caption,w=32,h=40,angle=0){
  ctx.save();ctx.translate(x,y);ctx.rotate(angle);
  ctx.fillStyle="#fff0cc";ctx.fillRect(-w/2,-h/2,w,h);
  ctx.strokeStyle="#bc9d6c";ctx.lineWidth=1;ctx.strokeRect(-w/2,-h/2,w,h);
  text(caption,0,-h/2+8,Math.min(9,w/Math.max(3,caption.length)*1.5),"#293b56",800);
  for(let j=0;j<3;j++)line(-w/2+4,-h/2+15+j*5,w/2-5,-h/2+15+j*5,"#9ca3a0",.8);
  ctx.restore();
 }
 function graph(type,x,y,r,color,phase=0){
  const g=graphTemplate(type),m=Math.max(1,...g.points.map(([a,b])=>Math.hypot(a,b)));
  const pts=g.points.map(([a,b])=>[x+(a*Math.cos(phase)-b*Math.sin(phase))*r/m,y+(a*Math.sin(phase)+b*Math.cos(phase))*r/m]);
  for(const [a,b] of g.edges)line(...pts[a],...pts[b],color,.9);
  for(const p of pts)circle(p[0],p[1],1.9,color);
 }
 const robot=(name,x,o={})=>actor(name,x,floor,{robot:true,shirt:"#dabc58",...o});
 const dbw=(x,o={})=>actor("DBW",x,floor,{shirt:"#cf8750",...o});
 const honza=(x,o={})=>actor("Honza",x,floor,{shirt:"#4da4c6",...o});
 ctx.save();ctx.translate(world.W*.5-W*z/2,world.ground-H*z-48);ctx.scale(z,z);
 ctx.globalAlpha=Math.min(1,u*12);
 ctx.fillStyle="#101f37ed";ctx.fillRect(0,0,W,H);
 ctx.strokeStyle="#c3a368";ctx.lineWidth=1.5;ctx.strokeRect(0,0,W,H);
 ctx.fillStyle="#243953";ctx.fillRect(1,1,W-2,27);
 text(episodes[i][0],W/2,11,13,gold,850);
 text("FICTIONAL EPPA CABARET",W/2,22,7,"#a7c6df",700);
 line(14,floor,W-14,floor,"#71839e",1);
 if(i===0){
  const finish=245;
  line(finish,floor-77,finish,floor,"#e9e6cf",2);
  for(let j=0;j<5;j++)for(let k=0;k<2;k++){ctx.fillStyle=(j+k)%2?"#f7e8cd":"#293950";ctx.fillRect(finish+k*7,floor-77+j*7,7,7);}
  text("arXiv",finish+7,floor-87,10,gold,800);
  const x=62+237*Math.min(1,u*1.18),hx=x-32;
  robot("Řehoř",x,{walk:2,pose:"push"});
  ctx.fillStyle="#8799ad";ctx.fillRect(hx-15,floor-13,35,6);
  circle(hx-9,floor-3,5,"#29394d");circle(hx+15,floor-3,5,"#29394d");
  actor("Honza",hx,floor-12,{shirt:"#4da4c6",scale:.8,pose:"sleep"});
  line(x-11,floor-27,hx+18,floor-15,"#f1c974",1.5);
  if(u>.76)text("HONORARY CO-AUTHOR +1",W/2,40,12,gold,850);
 }else if(i===1){
  // A playful staging of the SB-notation joke; not a real allegation.
  const sx=Math.min(286,305-67*Math.min(1,u*1.8)+(u>.65?(u-.65)*135:0));
  actor("Sam Braunfeld (SB)",sx,floor,{shirt:"#575078",spy:true,walk:1,pose:"push"});
  robot("Řehoř",49,{pose:"push"});
  const compact=u>.55,tw=compact?75:118,th=compact?35:58,tx=155,ty=81;
  ctx.fillStyle="#fff0d0";ctx.fillRect(tx-tw/2,ty-th/2,tw,th);
  ctx.strokeStyle="#ac986e";ctx.strokeRect(tx-tw/2,ty-th/2,tw,th);
  for(let j=1;j<(compact?3:6);j++)line(tx-tw/2,ty-th/2+j*th/(compact?3:6),tx+tw/2,ty-th/2+j*th/(compact?3:6),"#8a8d93",.9);
  for(let j=1;j<4;j++)line(tx-tw/2+j*tw/4,ty-th/2,tx-tw/2+j*tw/4,ty+th/2,"#8a8d93",.9);
  text(compact?"SB-resistant table":"Rank-3 table",tx,ty-th/2-11,10,gold,750);
  if(!compact)paper(217-45*u,65,"SB?",28,32,-.2);
  else{text("✓",204,80,25,green,850);text("INVASION FOILED",167,116,9,green,850);}
 }else if(i===2){
  dbw(62);robot("Řehořek",285);
  const n=1+Math.floor(12*u);
  for(let j=0;j<n;j++)paper(165+(j%3-1)*15,115-j*4,j===n-1?"FINAL":"diff",42,36,j*.035);
  text("LaTeX run "+(1+Math.floor(4*u)),174,43,11,gold,800);
 }else if(i===3){
  const x=60+110*u;
  actor("Sofia",x,floor,{shirt:"#ac68bf",walk:2});
  const swing=Math.sin(u*18);
  line(x+13,105,x+30+5*swing,76+11*swing,"#be945f",3);
  poly([[x+24,76+11*swing],[x+40,72+11*swing],[x+43,83+11*swing],[x+29,85+11*swing]],"#bccad9","#637992");
  for(let j=0;j<3;j++)graph(["Petersen","C₅","Cube"][j],185+j*48+Math.sin(u*7+j)*10,91-8*Math.abs(Math.sin(u*10+j)),18,green,u*2+j);
  text(u>.6?"classified!":"subconstituents on the loose",205,44,10,gold,800);
 }else if(i===4){
  const awake=u>.48;
  actor("Peter",124,floor,{shirt:"#5caa8e",pose:awake?"stand":"sleep"});
  dbw(260,{pose:"sleep"});actor("Sofia",55,floor,{shirt:"#ac68bf",pose:"push"});
  if(awake){circle(174,58,13,"#ffdc74");ctx.fillStyle="#c0a276";ctx.fillRect(169,69,10,6);graph("Cube",208,92,22,green,u);}
  else text("Z z z",160,60,15,blue,850);
  text("Z z z",290,61,12,blue,800);
 }else if(i===5){
  actor("Chris",72,floor,{shirt:"#4da4c6"});
  ctx.fillStyle="#61718b";ctx.fillRect(103,86,95,16);
  for(let j=0;j<10;j++){ctx.fillStyle="#f3e9d5";ctx.fillRect(106+j*9,87,8,12);}
  for(let j=0;j<8;j++){ctx.fillStyle="#24364d";ctx.fillRect(111+j*10,87,4,7);}
  for(let j=0;j<5;j++)text(j%2?"♫":"♪",109+j*20,75-24*((u+j*.17)%1),16,gold,800);
  graph("Schläfli",268,85,33,green,.2*Math.sin(u*4));
 }else if(i===6){
  honza(62);robot("Řehořek",280);
  ctx.fillStyle="#e0c570";ctx.fillRect(140,55,60,56);
  text("c",170,80,32+8*Math.sin(u*24),"#273d56",850);
  for(let j=0;j<Math.floor(u*7);j++)paper(225+j*8,116-j*6,"job",18,26,.14);
  text("New computation queued",170,43,10,gold,750);
 }else if(i===7){
  robot("Řehořek",52);honza(290);
  const h=32+32*Math.sin(u*Math.PI),y=floor-h;
  ctx.fillStyle="#b88b5a";ctx.fillRect(115,y,110,h);
  ctx.strokeStyle="#f1d096";ctx.strokeRect(115,y,110,h);ctx.strokeRect(151,y-10,38,10);
  text("catalogue.zip",170,y+17,11,"#2c3a54",850);
  for(let j=0;j<4;j++)graph(["Cube","Clebsch","Petersen","Wagner"][j],119+j*34,45+40*u,13,green,u*3);
 }else if(i===8){
  graph("C₅",105,83,33,"#9edbd7",u);graph("C₅",235,83,33,"#e9b0d8",-u);
  text("EPPA",105,44,11,blue,800);text("coherent EPPA",235,44,11,blue,800);
  text(u>.4?"≠":"?",170,86,30,gold,850);
 }else if(i===9){
  dbw(170);
  for(let j=0;j<5;j++)line(116+j*25,92-15*u,121+j*25+5*Math.sin(u*8+j),54-10*u,"#c8e7e8",1.8);
  text("SAUNA",170,40,11,gold,850);
  if(u>.6)paper(280-55*u,91,"EPPA "+roman(world.volume+1),38,44,-.12);
 }else if(i===10){
  robot("Řehoř",94);robot("Řehořek",250);
  paper(172,83,"Lean ✓",54,60);
  const my=53+20*Math.sin(Math.PI*u);circle(94,my,11,"#e9c15c");text("HON.",94,my,8,"#273a54",800);
 }else if(i===11){
  dbw(62);honza(278);paper(168,83,".tex",74,64);
  text(u<.4?"color → colour":u<.7?"neighbor → neighbour":"generalize → generalise",168,45,10,gold,800);
 }else if(i===12){
  honza(62);
  const x=210-123*u;
  ctx.fillStyle="#c89239";ctx.fillRect(x,83,19,24);
  ctx.strokeStyle="#e7ca88";ctx.strokeRect(x+19,87,7,13);
  for(let j=0;j<4;j++)circle(x+3+j*5,82,4,"#fff0cf");
  for(let j=0;j<3;j++)robot("Řehoř"+(j===0?"ek":""),177+j*55,{walk:u>.5?2:0,scale:.75});
  if(u>.5)text("OVERTIME × 3",225,43,10,gold,850);
 }else if(i===13){
  honza(44);robot("Řehořek",293);
  text("GitHub Actions",170,43,12,gold,800);
  ctx.fillStyle="#33485f";ctx.fillRect(95,61,150,15);
  ctx.fillStyle=u>.78?"#e59a80":"#91dbb1";ctx.fillRect(95,61,150*(1-u),15);
  text("CI minutes: "+Math.ceil(100*(1-u))+"%",170,69,9,"#fff0ce",750);
  for(let j=0;j<5;j++)paper(107+j*30,106-10*Math.sin(u*5+j),"job",23,29,.12*Math.sin(j));
  if(u>.78)text("one more worker?",170,124,9,gold,850);
 }else if(i===14){
  robot("Řehořek",45);
  const orders=[27,31,42,40,44,46];
  for(let j=0;j<orders.length;j++){
   const x=101+(j%3)*76,y=59+Math.floor(j/3)*42,done=j<Math.floor(u*4);
   ctx.fillStyle=j>3?"#573f55":done?"#315e59":"#435673";ctx.fillRect(x-25,y-12,50,24);
   text(String(orders[j]),x,y,12,"#fff0ce",800);
   if(done)text("✓",x+20,y-10,12,green,800);
   if(j>3)line(x-23,y+10,x+23,y-10,"#ec9c90",2);
  }
  text("ALLTRANS",170,39,10,gold,800);
 }else if(i===15){
  honza(49);robot("Řehořek",291);
  const shrink=u>.58,w=shrink?84:120,h=shrink?47:64;
  ctx.fillStyle="#b88b5a";ctx.fillRect(170-w/2,floor-h,w,h);ctx.strokeStyle=gold;ctx.strokeRect(170-w/2,floor-h,w,h);ctx.strokeRect(155,floor-h-10,30,10);
  text(shrink?"order 27":"order 31",170,floor-h+18,12,"#273950",850);
  text(shrink?"8.85 MB":"25.25 MB",170,floor-h+32,10,"#273950",800);
  text("arXiv size check",170,42,11,gold,800);
 }else if(i===16){
  robot("Řehořek",47);dbw(293);
  ctx.fillStyle="#cb9e54";ctx.fillRect(113,60,114,64);ctx.fillRect(113,51,48,12);
  ctx.fillStyle="#e7bc73";ctx.fillRect(111,68,118,55);
  text("Pictures/",170,82,12,"#273950",800);
  text(u<.42?"0 files":"49 figures!",170,105,14,"#273950",850);
  if(u>.42)for(let j=0;j<4;j++)graph(["Petersen","Cube","C₅","Clebsch"][j],125+j*30,45-7*Math.sin(u*6+j),9,green,u);
 }else if(i===17){
  dbw(56);robot("Řehořek",291);
  ctx.fillStyle="#f7e8cf";ctx.fillRect(111,45,108,78);
  for(let j=0;j<4;j++){line(121,61+j*14,212+(j===3?9:4),61+j*14,"#51667d",2);circle(224,61+j*14,2,"#d38d71");}
  text("2.24 pt",170,39,11,gold,850);
  if(u>.60)text("ACQUITTED",172,110,11,"#37694e",850);
 }else if(i===18){
  robot("Řehořek",56);dbw(284);
  paper(170,80,u<.44?"Thm 1.2":"Thm 1.3",100,70);
  text(u<.44?"classifier: 1.2":"classifier: 1.3",170,107,11,gold,800);
  text("Renumbering in progress",170,39,10,blue,800);
 }else if(i===19){
  actor("Sofia",49,floor,{shirt:"#ac68bf"});robot("Řehořek",290);
  line(94,82,249,82,"#6985a4",3);
  for(const [n,x] of [["1/2",115],["1/3",190],["1/4",242]]){line(x,76,x,88,"#e4ca91",2);text(n,x,97,11,gold,800);}
  graph(u<.5?"C₅":"Wagner",110+125*u,60,21,green,u);
  text(u<.4?"classified territory":"beyond the theorem",170,35,10,gold,800);
 }else if(i===20){
  const x=62+205*Math.min(1,u*1.15);
  for(let j=0;j<2;j++){const y=58+45*j;line(40,y+15,302,y+15,"#71839e",1);graph("Cube",x,y,14,j?"#e8b5db":green,u*2);text(j?"dejavu":"nauty",Math.max(40,x-26),y-18,9,blue,750);}
  if(u>.8)text("SAME CHECKSUM ✓",170,36,10,gold,850);
 }else if(i===21){
  robot("Řehořek",55);actor("Peter",292,floor,{shirt:"#5caa8e"});
  const labels=[["statement","#8ed9b4"],["related","#edcc87"],["partial","#d8a4d5"]];
  for(let j=0;j<labels.length;j++){const y=50+j*28;ctx.fillStyle="#3b526b";ctx.fillRect(104,y,138,20);circle(115,y+10,4,labels[j][1]);text(labels[j][0],174,y+10,10,labels[j][1],800);}
  if(u>.65)text("Respect the trust boundary",173,39,9,gold,800);
 }else if(i===22){
  robot("Řehořek",42);honza(298);
  const seq=[1,2,4,9,27,64,224],n=1+Math.floor(u*6.99);
  for(let j=0;j<n;j++){const x=91+(j%4)*49,y=57+Math.floor(j/4)*42;paper(x,y,String(seq[j]),36,30,.04*(j%2?1:-1));}
  text("eppa(n)",170,36,12,gold,850);
  if(u>.9)text("next = ?",266,103,10,gold,850);
 }else{
  robot("Řehořek",46);dbw(292);
  paper(126,83,"72 pp.",66,76);paper(221,83,"72 pp.",66,76);
  text(u>.5?"=":"diff",173,85,25,gold,850);
  text("0 changed pixels",173,39,11,green,800);
  if(u>.5)text("comments removed",173,125,9,gold,750);
 }
 ctx.fillStyle="#243953";ctx.fillRect(1,137,W-2,40);
 ctx.font="600 11px system-ui";
 const words=episodes[i][1].split(" "),lines=[];let row="";
 for(const word of words){
  const s=row?row+" "+word:word;
  if(row&&ctx.measureText(s).width>W-16){lines.push(row);row=word;}else row=s;
 }
 if(row)lines.push(row);
 for(let j=0;j<Math.min(3,lines.length);j++)text(lines[j],W/2,146+j*12,11,"#f1e9d7",600);
 ctx.restore();
}
