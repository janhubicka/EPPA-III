// Seeded precipitation: every visible deposit comes from a flake striking
// the ground. No wrapping, pre-existing snowbank, or time-based white fill.
export function createSnowfall(width,ground,seed=1729,{rampSeconds=0,initialFraction=.70}={}){
  let t=0,next=0,flakes=[],landed=0,deposited=0;
  const bins=new Float32Array(Math.ceil(width/8)),step=width/bins.length;
  const rand=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296);
  const rate=Math.max(32,width*.072);
  function emit(initial=false){
    // Windward boundary is the top or left edge; seed only airborne flakes.
    const left=rand()<.26, y=initial?rand()*(ground-28):left?rand()*ground:-5;
    flakes.push({x:initial?rand()*width:left?-5:rand()*width,y,
      vx:19+rand()*15,vy:24+rand()*17,r:.8+rand()*1.7,phase:rand()*6.283});
  }
  // An optional gradual onset starts with only a few widely scattered flakes;
  // the existing winter cameo retains its established precipitation density.
  for(let i=0;i<Math.round(rate*ground/39*initialFraction);i++)emit(true);
  const emissionRate=time=>{if(!rampSeconds)return rate;const x=Math.min(1,time/rampSeconds);return rate*(.045+.955*x*x*(3-2*x));};
  function advanceTo(time){
    if(time<t-1e-6)throw Error('snow clock reversed');
    while(t<time-1e-8){
      const dt=Math.min(.05,time-t);t+=dt;
      while(next<=t){emit();next+=1/emissionRate(t);}
      const live=[];
      for(const f of flakes){
        f.x+=(f.vx+4*Math.sin(t*1.2+f.phase))*dt;f.y+=f.vy*dt;
        if(f.x>width+5)continue;
        const i=Math.floor(f.x/step);
        if(i>=0&&i<bins.length&&f.y>=ground-bins[i]){
          const mass=f.r*f.r*.16;bins[i]+=mass;landed++;deposited+=mass;
          // Compact snow to a shallow drift, not an ever-growing wall.
          bins[i]=Math.min(25,bins[i]);continue;
        }
        if(f.y<ground+8)live.push(f);
      }
      flakes=live;
    }
  }
  function drawGround(ctx,alpha=1){
    ctx.save();ctx.globalAlpha*=alpha;ctx.fillStyle='#e7f2ff';
    for(let i=0;i<bins.length;){
      if(bins[i]<=0){i++;continue;}
      let a=i;while(i<bins.length&&bins[i]>0)i++;
      ctx.beginPath();ctx.moveTo(a*step,ground+2);
      ctx.lineTo(a*step,ground-bins[a]*.6);
      for(let j=a;j<i;j++){
        const d=bins[j],next=j+1<i?bins[j+1]:0;
        ctx.quadraticCurveTo((j+.5)*step,ground-d,(j+1)*step,ground-(d+next)/2);
      }
      ctx.lineTo(i*step,ground+2);ctx.closePath();ctx.fill();
    }
    ctx.restore();
  }
  function drawAir(ctx,alpha=1){
    ctx.save();ctx.globalAlpha*=alpha*.88;ctx.fillStyle='#f4f9ff';
    ctx.beginPath();for(const f of flakes){ctx.moveTo(f.x+f.r,f.y);ctx.arc(f.x,f.y,f.r,0,Math.PI*2);}ctx.fill();
    ctx.restore();
  }
  return {advanceTo,drawGround,drawAir,get t(){return t},get landed(){return landed},
    get deposited(){return deposited},get flakes(){return flakes},get bins(){return bins}};
}
