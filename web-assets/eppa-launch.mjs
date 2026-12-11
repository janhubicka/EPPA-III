// EPPA III launch celebration — procedural Canvas 2D; no media assets.
function simulation(W,H,seed=12345){
  let rng=seed>>>0;
  const random=()=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng/4294967296};
  const range=(a,b)=>a+(b-a)*random();
  const colors=["#ffcf62","#ff6b99","#a58bff","#6cf1e2","#ff875b","#79caff","#fff5bb"];
  const ground=H-55, pad=ground-50;
  const rocket={x:W*.5,y:pad,oldY:pad,oldX:W*.5};
  const planes=[], shells=[], sparks=[], smoke=[], rings=[], stars=[];
  const stats={rocket:0,fireworks:0,landed:0};
  let t=0, wave=0, nextShell=1.05, nextPuff=0;
  const schedule=[.15,1.4,2.8,4.4,5.7,7.2,8.7,10.1,11.3];
  for(let i=0;i<110;i++)stars.push({x:random()*W,y:random()*ground,r:range(.45,1.65),phase:range(0,6.28)});
  function rocketY(at){const u=Math.max(0,at-2.8);return pad-20*u-27*u*u;}
  function plane(i){
    const d=i%2===0?1:-1, x=d===1?-55:W+55;
    // First pilot crosses the rising rocket's corridor, but all crashes
    // require a real hit, not a scheduled explosion.
    const speed=i===0?(W*.5+55)/(4.65-schedule[0]):range(90,147)+W*.045;
    const y=i===0?rocketY(4.65):range(H*.30,H*.70);
    planes.push({id:i,x,y,baseY:y,oldX:x,oldY:y,d,speed,phase:range(0,6.28),color:colors[i%colors.length],state:"flying",angle:0,vy:0,vx:0,crashedAt:0});
  }
  function burst(x,y,color,count=66,kind="firework"){
    rings.push({x,y,r:4,age:0,color});
    for(let i=0;i<count;i++){
      const a=i*6.283185/count+range(-.13,.13), speed=range(35,145);
      sparks.push({x,y,ox:x,oy:y,vx:Math.cos(a)*speed,vy:Math.sin(a)*speed,life:range(.85,1.9),max:1.9,color,size:range(1.1,2.8),kind});
    }
  }
  function puff(x,y,vx,vy,color,r=5,life=.8){
    smoke.push({x,y,vx,vy,color,r,age:0,life});
  }
  function crash(p,source){
    if(p.state!=="flying")return;
    p.state="falling";p.crashedAt=t;p.vx=p.d*p.speed*.52;p.vy=-28;p.angle=0;
    stats[source]++;
    burst(p.x,p.y,"#ffb55d",22,"debris");
    for(let i=0;i<7;i++)puff(p.x,p.y,range(-45,45),range(-60,10),"#8c91aa",range(5,12),range(.7,1.6));
  }
  function dist2(ax,ay,bx,by){return (ax-bx)**2+(ay-by)**2;}
  // Swept point against a moving circular target in relative coordinates.
  function hit(ax,ay,bx,by,px,py,qx,qy,r){
    const x=ax-px,y=ay-py,dx=bx-qx-x,dy=by-qy-y;
    const len=dx*dx+dy*dy;
    const u=len?Math.max(0,Math.min(1,-(x*dx+y*dy)/len)):0;
    return (x+u*dx)**2+(y+u*dy)**2<=r*r;
  }
  function rocketHit(p){
    // Cover the rocket's body and nose with overlapping collision circles.
    for(const offset of [-29,-10,12,28])
      if(hit(rocket.oldX,rocket.oldY+offset,rocket.x,rocket.y+offset,p.oldX,p.oldY,p.x,p.y,25))return true;
    return false;
  }
  function shell(){
    const duration=range(.65,1.15);
    const candidates=planes.filter(p=>p.state==="flying"&&p.x>W*.13&&p.x<W*.87);
    const target=candidates.length&&random()<.45?candidates[Math.floor(random()*candidates.length)]:null;
    const x=range(W*.1,W*.9),tx=target?Math.max(30,Math.min(W-30,target.x+target.d*target.speed*duration)):range(W*.10,W*.90);
    const ty=target?target.baseY:range(H*.21,H*.64);
    shells.push({x,y:ground,ox:x,oy:ground,sx:x,sy:ground,tx,ty,age:0,duration,color:colors[Math.floor(random()*colors.length)]});
  }
  function step(dt){
    t+=dt;
    rocket.oldX=rocket.x;rocket.oldY=rocket.y;
    rocket.y=rocketY(t);
    rocket.x=W*.5+(t>2.8?Math.sin((t-2.8)*2.3)*Math.min(7,(t-2.8)*1.5):0);
    while(wave<schedule.length&&t>=schedule[wave])plane(wave++);
    if(t>=nextShell&&t<13.3){shell();nextShell=t+range(.48,.86);}
    if(t>2.3&&rocket.y>-90&&t>=nextPuff){
      for(let i=0;i<5;i++)puff(rocket.x+range(-9,9),rocket.y+37,range(-27,27),range(25,100),i<2?"#ffbb58":"#92a2c0",range(5,13),range(.55,1.25));
      nextPuff=t+.033;
    }
    for(const p of planes){
      p.oldX=p.x;p.oldY=p.y;
      if(p.state==="flying"){
        p.x+=p.d*p.speed*dt;p.y=p.baseY+(p.id===0?0:Math.sin(t*1.7+p.phase)*6);
        if(rocket.y>-90&&rocketHit(p))crash(p,"rocket");
      }else if(p.state==="falling"){
        p.vy+=185*dt;p.x+=p.vx*dt;p.y+=p.vy*dt;p.angle+=p.d*3.6*dt;
        if(random()<dt*23)puff(p.x,p.y,range(-25,25),range(-28,5),"#a1a5bb",range(4,9),1);
        if(p.y>=ground-12){p.state="landed";p.y=ground-12;stats.landed++;burst(p.x,p.y,"#ffad65",16,"debris");for(let i=0;i<8;i++)puff(p.x,p.y,range(-35,35),range(-65,-15),"#777f9a",range(6,12),1.6);}
      }
    }
    for(let i=shells.length-1;i>=0;i--){
      const s=shells[i];s.ox=s.x;s.oy=s.y;s.age+=dt;const u=Math.min(1,s.age/s.duration);
      s.x=s.sx+(s.tx-s.sx)*u;s.y=s.sy+(s.ty-s.sy)*(1-(1-u)**2);
      let contact=false;
      for(const p of planes)if(p.state==="flying"&&hit(s.ox,s.oy,s.x,s.y,p.oldX,p.oldY,p.x,p.y,16)){crash(p,"fireworks");contact=true;break;}
      if(contact||u>=1){burst(s.x,s.y,s.color);shells.splice(i,1);}
    }
    for(const s of sparks){
      s.ox=s.x;s.oy=s.y;s.vy+=51*dt;s.vx*=Math.exp(-.6*dt);s.vy*=Math.exp(-.25*dt);
      s.x+=s.vx*dt;s.y+=s.vy*dt;s.life-=dt;
      if(s.kind==="firework"&&s.life>.12)for(const p of planes){
        if(p.state==="flying"&&hit(s.ox,s.oy,s.x,s.y,p.oldX,p.oldY,p.x,p.y,15)){crash(p,"fireworks");s.life=0;break;}
      }
    }
    for(let i=sparks.length-1;i>=0;i--)if(sparks[i].life<=0)sparks.splice(i,1);
    if(sparks.length>2000)sparks.splice(0,sparks.length-2000);
    for(const s of smoke){s.x+=s.vx*dt;s.y+=s.vy*dt;s.age+=dt;s.r+=12*dt;}
    for(let i=smoke.length-1;i>=0;i--)if(smoke[i].age>=smoke[i].life)smoke.splice(i,1);
    if(smoke.length>700)smoke.splice(0,smoke.length-700);
    for(const r of rings){r.age+=dt;r.r+=115*dt;}
    for(let i=rings.length-1;i>=0;i--)if(rings[i].age>.46)rings.splice(i,1);
    for(let i=planes.length-1;i>=0;i--){const p=planes[i];if(p.state==="landed"&&t-p.crashedAt>6||p.state==="flying"&&(p.d===1?p.x>W+280:p.x<-280)||p.state==="falling"&&(p.x<-100||p.x>W+100))planes.splice(i,1);}
  }
  return {W,H,ground,rocket,planes,shells,sparks,smoke,rings,stars,stats,step,hit,crash,get t(){return t}};
}
(function install(simulation){
  "use strict";
  const key="eppa-iii-launch-20261211", title="EPPA III launch to arXiv";
  const style=document.createElement("style");
  style.textContent=`
  #eppaLaunchDialog{position:fixed;inset:0;width:100%;height:100%;height:100dvh;max-width:none;max-height:none;margin:0;padding:0;border:0;overflow:hidden;background:#08152f;color:#fff;font-family:system-ui,sans-serif;box-sizing:border-box;z-index:2147483647}
  #eppaLaunchDialog::backdrop{background:#08152f}
  #eppaLaunchDialog canvas{position:absolute;inset:0;width:100%;height:100%;display:block;pointer-events:none}
  #eppaLaunchDialog .launch-hud{position:absolute;top:clamp(12px,3vh,30px);left:0;right:0;text-align:center;padding:0 12px;pointer-events:none;text-shadow:0 2px 12px #08152f,0 0 20px #08152f}
  #eppaLaunchDialog .launch-kicker{font-size:clamp(10px,1.6vw,15px);letter-spacing:.24em;font-weight:750;color:#bceaff;text-transform:uppercase;margin:0 0 5px}
  #eppaLaunchDialog .launch-hud h2{font-size:clamp(24px,5.2vw,64px);line-height:1.05;margin:0;color:#fff8e5;font-weight:850;letter-spacing:-.035em}
  #eppaLaunchDialog .launch-status{font-size:clamp(13px,2vw,20px);font-weight:650;color:#ffe29b;margin:8px 0}
  #eppaLaunchDialog .launch-controls{position:absolute;right:max(12px,env(safe-area-inset-right));bottom:max(12px,env(safe-area-inset-bottom));display:flex;gap:8px;align-items:center;flex-wrap:wrap;justify-content:flex-end}
  #eppaLaunchDialog button{background:#14294e;color:white;border:1px solid #b2ccee;border-radius:999px;padding:11px 16px;font:600 14px system-ui;cursor:pointer;box-shadow:0 2px 8px #08152f}
  #eppaLaunchDialog button:focus-visible,#eppaLaunchReplay:focus-visible{outline:3px solid #facc6a;outline-offset:3px}
  #eppaLaunchDialog .launch-end{display:none;position:absolute;left:50%;top:51%;transform:translate(-50%,-50%);width:min(82%,520px);padding:24px 16px;border:1px solid #e3cb85;border-radius:14px;background:rgba(10,23,48,.92);box-shadow:0 0 36px #fbd06c38;text-align:center}
  #eppaLaunchDialog .launch-end.visible{display:block}
  #eppaLaunchDialog .launch-end strong{font-size:clamp(22px,5vw,46px);color:#ffe19a;display:block;line-height:1.1}
  #eppaLaunchDialog .launch-end p{color:#dfeafa;margin:12px 0}
  #eppaLaunchReplay{border:1px solid currentColor;border-radius:999px;padding:.45em .9em;font:inherit;font-weight:650;cursor:pointer;background:transparent;color:inherit;white-space:normal}
  `;
  document.head.append(style);
  const replay=document.createElement("button");replay.type="button";replay.id="eppaLaunchReplay";replay.textContent="🚀 Replay EPPA III launch";
  const nav=document.querySelector(".catalogue-nav")||document.querySelector(".reference-links")||document.querySelector("header");
  if(nav)nav.append(replay);else document.body.prepend(replay);
  let active=null;
  const rnd=(a,b)=>a+(b-a)*Math.random();
  function launch(){
    if(active)return;
    try{sessionStorage.setItem(key,"1");}catch{}
    const dialog=document.createElement("dialog");dialog.id="eppaLaunchDialog";dialog.setAttribute("aria-label",title);
    dialog.innerHTML='<canvas aria-hidden="true"></canvas><div class="launch-hud"><p class="launch-kicker">The EPPA III mission</p><h2>EPPA III launch to arXiv</h2><p class="launch-status" aria-hidden="true">Preparing for liftoff…</p></div><div class="launch-end"><strong>MISSION LAUNCHED!</strong><p>Graphs with small EPPA witnesses<br>Congratulations to the whole EPPA III crew.</p><button type="button" class="launch-enter">Explore the catalogue →</button></div><div class="launch-controls"><button type="button" class="launch-skip">Skip celebration · Esc</button></div>';
    document.body.append(dialog);
    const canvas=dialog.querySelector("canvas"),ctx=canvas.getContext("2d"),status=dialog.querySelector(".launch-status"),end=dialog.querySelector(".launch-end"),skip=dialog.querySelector(".launch-skip");
    if(!ctx||typeof dialog.showModal!=="function"){dialog.remove();return;}
    let world=null,scale=1,offsetX=0,offsetY=0,dpr=1,raf=0,last=0,acc=0,closed=false;
    function resize(){
      const w=dialog.clientWidth||innerWidth,h=dialog.clientHeight||innerHeight;
      dpr=Math.min(2,devicePixelRatio||1);canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);
      if(!world){const W=Math.max(360,Math.min(1800,700*w/h));world=simulation(W,700,Math.floor(Math.random()*4294967296));}
      scale=Math.min(w/world.W,h/world.H);offsetX=(w-world.W*scale)/2;offsetY=(h-world.H*scale)/2;
    }
    function line(x1,y1,x2,y2,color,width=1){ctx.strokeStyle=color;ctx.lineWidth=width;ctx.beginPath();ctx.moveTo(x1,y1);ctx.lineTo(x2,y2);ctx.stroke();}
    function poly(points,fill,stroke){ctx.beginPath();ctx.moveTo(...points[0]);for(const p of points.slice(1))ctx.lineTo(...p);ctx.closePath();ctx.fillStyle=fill;ctx.fill();if(stroke){ctx.strokeStyle=stroke;ctx.lineWidth=1;ctx.stroke();}}
    function circle(x,y,r,fill){ctx.fillStyle=fill;ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fill();}
    function text(s,x,y,size,color,weight=600,align="center"){ctx.font=weight+" "+size+"px system-ui,sans-serif";ctx.textAlign=align;ctx.textBaseline="middle";ctx.fillStyle=color;ctx.fillText(s,x,y);}
    function plane(p,t){
      const d=p.d;
      if(p.state==="flying"){
        const tail=p.x-d*20,far=tail-d*174,top=p.y-10;
        line(tail,p.y,tail-d*17,p.y+2,"#e3eafa",1);
        ctx.save();ctx.translate(Math.min(far,tail-d*17),top);
        ctx.beginPath();ctx.moveTo(0,Math.sin(t*7)*2);ctx.lineTo(157,0);ctx.lineTo(157,23);ctx.lineTo(0,23+Math.sin(t*7)*2);ctx.closePath();
        ctx.fillStyle="#fff5d6";ctx.fill();ctx.strokeStyle=p.color;ctx.lineWidth=2;ctx.stroke();
        text(title,78.5,11.5,10.9,"#192c4e",800);ctx.restore();
      }
      if(p.state==="landed")return;
      ctx.save();ctx.translate(p.x,p.y);ctx.rotate(p.angle);ctx.scale(d,1);
      poly([[-15,1],[-25,-13],[-18,-13],[-6,-2]],p.color,"#1b2547");
      poly([[-9,0],[-1,17],[8,16],[6,1]],p.color,"#1b2547");
      poly([[-8,-1],[-3,-15],[6,-15],[4,0]],p.color,"#1b2547");
      ctx.fillStyle="#f6f4e6";ctx.beginPath();ctx.ellipse(0,0,20,7,0,0,Math.PI*2);ctx.fill();ctx.strokeStyle=p.color;ctx.lineWidth=2;ctx.stroke();
      ctx.fillStyle="#7cd5e8";ctx.beginPath();ctx.ellipse(5,-5,8,5,0,Math.PI,Math.PI*2);ctx.fill();
      ctx.fillStyle=p.color;ctx.fillRect(15,-4,6,8);
      line(23,-12*Math.abs(Math.cos(t*27)),23,12*Math.abs(Math.cos(t*27)),"#e9effb",2);
      ctx.restore();
    }
    function draw(){
      const {W,H,ground,rocket,planes,shells,sparks,smoke,rings,stars,t}=world;
      ctx.setTransform(dpr,0,0,dpr,0,0);const w=canvas.width/dpr,h=canvas.height/dpr;
      let sky=ctx.createLinearGradient(0,0,0,h);sky.addColorStop(0,"#08132e");sky.addColorStop(.55,"#23315e");sky.addColorStop(1,"#875775");ctx.fillStyle=sky;ctx.fillRect(0,0,w,h);
      ctx.translate(offsetX,offsetY);ctx.scale(scale,scale);
      for(const s of stars){ctx.globalAlpha=.45+.35*Math.sin(s.phase+t*.8);circle(s.x,s.y,s.r,"#e6eeff");}ctx.globalAlpha=1;
      // Distant moon and silhouetted launch-site hills.
      circle(W*.84,H*.19,26,"#f7e7b1");circle(W*.84+10,H*.19-9,25,"#142448");
      for(let j=0;j<3;j++){
        ctx.beginPath();ctx.moveTo(0,ground+15);
        for(let i=0;i<=24;i++){let x=W*i/24,y=ground-24-j*10-Math.sin(i*.85+j*2)*17-Math.cos(i*.43+j)*11;ctx.lineTo(x,y);}
        ctx.lineTo(W,H);ctx.lineTo(0,H);ctx.closePath();ctx.fillStyle=["#343557","#252f4a","#1b293f"][j];ctx.fill();
      }
      ctx.fillStyle="#111e31";ctx.fillRect(0,ground,W,H-ground);
      line(0,ground,W,ground,"#7b86a3",1);
      const px=W*.5;
      ctx.fillStyle="#45516b";ctx.fillRect(px-47,ground-9,94,9);ctx.fillRect(px-27,ground-14,54,5);
      for(let i=0;i<5;i++){line(px-46+i*18,ground-8,px-40+i*18,ground-1,"#e8bf73",3);}
      for(const s of smoke){ctx.globalAlpha=.42*(1-s.age/s.life);circle(s.x,s.y,s.r,s.color);}ctx.globalAlpha=1;
      for(const r of rings){ctx.globalAlpha=.23*(1-r.age/.46);ctx.strokeStyle=r.color;ctx.lineWidth=1.5;ctx.beginPath();ctx.arc(r.x,r.y,r.r,0,Math.PI*2);ctx.stroke();}ctx.globalAlpha=1;
      for(const s of shells){line(s.ox,s.oy,s.x,s.y,"#ffd5a0",2.5);circle(s.x,s.y,3,s.color);}
      for(const s of sparks){ctx.globalAlpha=Math.min(1,Math.max(0,s.life/.45));line(s.ox,s.oy,s.x,s.y,s.color,s.size);circle(s.x,s.y,s.size*.65,s.color);}ctx.globalAlpha=1;
      for(const p of planes)plane(p,t);
      if(rocket.y>-75){
        ctx.save();ctx.translate(rocket.x,rocket.y);
        if(t>2.3){const f=20+Math.sin(t*36)*7;poly([[-9,32],[0,32+f+14],[9,32]],"#faaa4d");poly([[-4,32],[0,32+f],[4,32]],"#fff0aa");}
        poly([[-10,16],[-24,37],[-10,32],[10,32],[24,37],[10,16]],"#e75e5e","#79394a");
        const grad=ctx.createLinearGradient(-13,0,13,0);grad.addColorStop(0,"#9ab4d1");grad.addColorStop(.42,"#f8f5ed");grad.addColorStop(1,"#c6d9e9");
        ctx.beginPath();ctx.moveTo(0,-51);ctx.bezierCurveTo(-13,-34,-13,-28,-13,-12);ctx.lineTo(-13,29);ctx.lineTo(13,29);ctx.lineTo(13,-12);ctx.bezierCurveTo(13,-28,13,-34,0,-51);ctx.closePath();ctx.fillStyle=grad;ctx.fill();ctx.strokeStyle="#526483";ctx.lineWidth=1;ctx.stroke();
        poly([[0,-51],[-10,-31],[10,-31]],"#e75e5e");
        circle(0,-19,6,"#25486b");circle(-1,-20,3,"#9ce9ef");
        ctx.save();ctx.translate(0,7);ctx.rotate(-Math.PI/2);text("EPPA III",0,0,10,"#263c59",850);ctx.restore();
        ctx.restore();
      }
      if(t<2.8)text("T − "+Math.max(1,Math.ceil(2.8-t)),px,ground+25,20,"#ffe09b",800);
      else text(t<8?"LIFTOFF!":"FLIGHT SUCCESSFUL",px,ground+25,16,"#ffe09b",750);
      if(world.stats.rocket+world.stats.fireworks>0)text("Cartoon aviation incidents: "+(world.stats.rocket+world.stats.fireworks),10,ground-10,10,"#e1e8fc",650,"left");
    }
    const previous=document.activeElement;
    function stop(){
      if(closed)return;closed=true;cancelAnimationFrame(raf);window.removeEventListener("resize",resize);
      if(dialog.open)dialog.close();dialog.remove();active=null;
      if(previous&&previous.isConnected&&typeof previous.focus==="function")previous.focus({preventScroll:true});
    }
    function frame(now){
      if(closed)return;
      if(!last)last=now;acc+=Math.min(.15,(now-last)/1000);last=now;
      while(acc>=1/120){world.step(1/120);acc-=1/120;}
      draw();
      const t=world.t;
      const message=t<2.8?"Countdown: "+Math.max(1,Math.ceil(2.8-t)):t<7?"LIFTOFF! Clear the airspace!":t<13?"The airspace is experiencing partial automorphisms.":"EPPA III is on its way!";
      if(status.textContent!==message)status.textContent=message;
      if(t>=13)end.classList.add("visible");
      if(t>=19){stop();return;}raf=requestAnimationFrame(frame);
    }
    dialog.addEventListener("cancel",e=>{e.preventDefault();stop();});
    dialog.addEventListener("close",stop);
    skip.addEventListener("click",stop);dialog.querySelector(".launch-enter").addEventListener("click",stop);
    active={stop};dialog.showModal();skip.focus();resize();window.addEventListener("resize",resize);raf=requestAnimationFrame(frame);
  }
  replay.addEventListener("click",launch);
  let seen=false;
  try{seen=sessionStorage.getItem(key)==="1";}catch{}
  const reduced=window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  if(!seen&&!reduced&&!location.search&&!location.hash)launch();
})(simulation);
