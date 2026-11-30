// Structural drawing and naming helpers. No network requests; all names
// must follow from an explicit construction or an exact isomorphism.
import {decode,encode,vertices,edgeList,complement,findInduced,budget,Limit} from './core.mjs';

const tau=2*Math.PI;
function ring(n,r=1,phase=-Math.PI/2,cx=0,cy=0){
  return n===1?[{x:cx,y:cy}]:Array.from({length:n},(_,i)=>({x:cx+r*Math.cos(phase+tau*i/n),y:cy+r*Math.sin(phase+tau*i/n)}));
}
function fit(P,w=320,h=260){
  if(!P.length)return [];
  const xs=P.map(p=>p.x),ys=P.map(p=>p.y),xmin=Math.min(...xs),xmax=Math.max(...xs),ymin=Math.min(...ys),ymax=Math.max(...ys);
  const s=Math.min((w-44)/Math.max(.001,xmax-xmin),(h-44)/Math.max(.001,ymax-ymin));
  if(P.length===1)return [{x:w/2,y:h/2}];
  return P.map(p=>({x:w/2+(p.x-(xmin+xmax)/2)*s,y:h/2+(p.y-(ymin+ymax)/2)*s}));
}
function grid(n){
  const c=Math.ceil(Math.sqrt(n*1.23));
  return Array.from({length:n},(_,i)=>({x:i%c,y:Math.floor(i/c)}));
}
function rows(n){const k=Math.ceil(n/2);return Array.from({length:n},(_,i)=>({x:(i%k)-(Math.min(k,n-(i<k?0:k))-1)/2,y:i<k?0:Math.max(1,k*.62)}));}
function placed(order,P){const out=[];order.forEach((v,i)=>out[v]=P[i]);return out;}
export function components(A){
  const seen=new Set(),out=[];
  for(const v of vertices(A)){
    if(seen.has(v))continue;
    const C=[v];seen.add(v);
    for(let i=0;i<C.length;i++)for(const u of vertices(A))if(A[C[i]][u]&&!seen.has(u)){seen.add(u);C.push(u);}
    out.push(C);
  }
  return out;
}
function cycleOrder(A){
  if(A.length<3||A.some(r=>r.filter(Boolean).length!==2))return null;
  const Q=[0],seen=new Set(Q);
  for(let i=0;i<A.length-1;i++){
    const v=vertices(A).find(v=>A[Q.at(-1)][v]&&!seen.has(v));
    if(v===undefined)return null;
    Q.push(v);seen.add(v);
  }
  return A[Q.at(-1)][0]?Q:null;
}
function bipartition(A){
  const col=Array(A.length).fill(-1);
  for(const v of vertices(A)){
    if(col[v]>=0)continue;
    const Q=[v];col[v]=0;
    for(let i=0;i<Q.length;i++)for(const u of vertices(A))if(A[Q[i]][u]){
      if(col[u]===col[Q[i]])return null;
      if(col[u]<0){col[u]=1-col[Q[i]];Q.push(u);}
    }
  }
  const L=vertices(A).filter(v=>col[v]===0),R=vertices(A).filter(v=>col[v]===1);
  return R.length?[L,R]:null;
}
function bipartiteLayout(A,part){
  let [L,R]=part.map(x=>x.slice());
  const bary=(v,side)=>{let n=0,s=0;side.forEach((u,i)=>{if(A[v][u]){n++;s+=i;}});return n?s/n:0;};
  for(let i=0;i<6;i++){
    R.sort((a,b)=>bary(a,L)-bary(b,L)||a-b);
    L.sort((a,b)=>bary(a,R)-bary(b,R)||a-b);
  }
  const k=Math.max(L.length,R.length),P=[];
  for(const [i,B] of [L,R].entries())B.forEach((v,j)=>P[v]={x:j-(B.length-1)/2,y:(i-.5)*Math.max(1,k*.62)});
  return P;
}
function twins(A){
  const groups=[];
  for(const v of vertices(A)){
    const C=groups.find(B=>B.every(u=>vertices(A).every(w=>w===u||w===v||A[u][w]===A[v][w])));
    if(C)C.push(v);else groups.push([v]);
  }
  return groups;
}
function grouped(B){
  // Use separate, nonoverlapping cells. Individual labels are preserved.
  const k=Math.ceil(Math.sqrt(B.length*1.23)),P=[];
  for(const [i,C] of B.entries()){
    const cx=2.5*(i%k),cy=2.5*Math.floor(i/k),local=ring(C.length,.83,-Math.PI/2,cx,cy);
    C.forEach((v,j)=>P[v]=local[j]);
  }
  return P;
}
function force(A,initial,steps=110){
  const n=A.length;if(n<2)return fit(initial);
  const P=fit(initial).map(p=>({x:p.x-160,y:p.y-130})),ideal=Math.sqrt(240*200/n);
  for(let t=0;t<steps;t++){
    const F=P.map(()=>({x:0,y:0})),temp=12*(1-t/steps)+.3;
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
      let dx=P[v].x-P[u].x,dy=P[v].y-P[u].y;
      if(Math.abs(dx)+Math.abs(dy)<.001){dx=.01*(v-u);dy=.01;}
      const d=Math.max(.01,Math.hypot(dx,dy)),f=(A[u][v]?d*d/ideal:0)-ideal*ideal/d;
      const x=dx*f/d,y=dy*f/d;
      F[u].x+=x;F[u].y+=y;F[v].x-=x;F[v].y-=y;
    }
    P.forEach((p,u)=>{
      const f=F[u];f.x-=.025*p.x;f.y-=.025*p.y;
      const d=Math.max(.001,Math.hypot(f.x,f.y)),s=Math.min(1,temp/d);
      p.x+=s*f.x;p.y+=s*f.y;
    });
  }
  return fit(P);
}
function quality(A,P){
  // A layout heuristic, not the manuscript's selection-ranking score.
  // Prefer clearances and fewer proper crossings, then regular lengths.
  const E=edgeList(A),cross=(a,b,c)=>(b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
  let z=0,total=0,squares=0;
  for(let u=0;u<P.length;u++)for(let v=u+1;v<P.length;v++){
    const d=Math.hypot(P[u].x-P[v].x,P[u].y-P[v].y);if(d<18)z+=30*(18-d)**2;
  }
  for(let i=0;i<E.length;i++){
    const [u,v]=E[i],a=P[u],b=P[v],dx=b.x-a.x,dy=b.y-a.y,l=Math.max(.01,dx*dx+dy*dy),d=Math.sqrt(l);
    total+=d;squares+=l;
    for(let w=0;w<P.length;w++)if(w!==u&&w!==v){
      const c=P[w],t=((c.x-a.x)*dx+(c.y-a.y)*dy)/l;
      if(t>0&&t<1){const dist=Math.abs(cross(a,b,c))/d;if(dist<11)z+=5*(11-dist)**2;}
    }
    for(let j=0;j<i;j++){
      const [x,y]=E[j];if(x===u||x===v||y===u||y===v)continue;
      const c=P[x],e=P[y];
      if(cross(a,b,c)*cross(a,b,e)<-1e-6&&cross(c,e,a)*cross(c,e,b)<-1e-6)z+=150;
    }
  }
  if(E.length)z+=.03*Math.max(0,squares-total*total/E.length);
  return z;
}
function validCoords(P,n){return Array.isArray(P)&&P.length===n&&P.every(p=>p&&Number.isFinite(p.x)&&Number.isFinite(p.y))&&new Set(P.map(p=>p.x.toFixed(5)+','+p.y.toFixed(5))).size===n;}
// Exact recognition, independent of graph6 labelling and name sidecars.
// A triangular prism consists of two disjoint triangles linked by a
// perfect matching. Place corresponding vertices along the same radii.
export function triangularPrismPoints(A){
  if(A.length!==6||A.some(row=>row.filter(Boolean).length!==3))return null;
  let U=null,V=null;
  for(let i=1;i<6&&!U;i++)for(let j=i+1;j<6&&!U;j++){
    const a=[0,i,j];
    if(!A[0][i]||!A[0][j]||!A[i][j])continue;
    const b=vertices(A).filter(v=>!a.includes(v));
    if(!b.every(u=>b.every(v=>u===v||A[u][v])))continue;
    if(!a.every(u=>b.filter(v=>A[u][v]).length===1)||!b.every(v=>a.filter(u=>A[u][v]).length===1))continue;
    U=a;V=a.map(u=>b.find(v=>A[u][v]));
  }
  if(!U)return null;
  const P=Array(6),outer=ring(3),inner=ring(3,.45);
  U.forEach((v,i)=>{P[v]=outer[i];P[V[i]]=inner[i];});
  return P;
}
export function graphLayout(A,kind='auto',{template=null,blocks=null,fast=false}={}){
  const n=A.length;if(!n)return {points:[],method:'Empty graph'};
  const C=components(A),B=complement(A),D=components(B),cyc=cycleOrder(A),compCyc=cycleOrder(B);
  const base=ring(n);
  const validBlocks=Array.isArray(blocks)&&blocks.length>1&&blocks.flat().length===n&&new Set(blocks.flat()).size===n&&blocks.flat().every(v=>Number.isInteger(v)&&v>=0&&v<n);
  const result=(P,method)=>({points:fit(P),method});
  if(kind==='circle')return result(placed(cyc||vertices(A),base),'Circle');
  if(kind==='grid')return result(grid(n),'Grid');
  if(kind==='rows')return result(rows(n),'Two rows');
  if(kind==='blocks')return validBlocks?result(grouped(blocks),'Imprimitivity blocks'):result(grouped(C.length>1?C:D.length>1?D:twins(A)),'Structural groups');
  const dense=edgeList(A).length>n*(n-1)/4;
  const H=dense?B:A;
  if(kind==='force')return {points:force(H,base,150),method:dense?'Force-directed on complement':'Force-directed'};
  const prism=triangularPrismPoints(A);
  if(kind==='auto'&&prism)return result(prism,'Planar triangular prism');
  if(template&&validCoords(template,n))return result(template,'Standard graph layout');
  if(cyc)return result(placed(cyc,base),'Cycle order');
  if(compCyc)return result(placed(compCyc,base),'Cycle order of complement');
  if(C.length>1&&C.length<n)return result(grouped(C),'Connected components');
  if(D.length>1&&D.length<n)return result(grouped(D),'Complement components');
  if(n<3||edgeList(A).length===0)return result(grid(n),'Grid');
  const T=twins(A);
  if(T.length>1&&T.length<n)return result(grouped(T),'Twin classes');
  const part=bipartition(H);
  if(fast)return result(part?bipartiteLayout(H,part):base,part?'Bipartition':'Circle');
  const candidates=[result(base,'Circle'),result(grid(n),'Grid'),{points:force(H,base),method:dense?'Force-directed on complement':'Force-directed'}];
  if(part)candidates.push(result(bipartiteLayout(H,part),dense?'Complement bipartition':'Bipartition'));
  if(validBlocks&&blocks[0].length>=2)candidates.push(result(grouped(blocks),'Imprimitivity blocks'));
  // A second deterministic force start avoids a particularly bad labelled circle.
  const order=components(H).flat();
  candidates.push({points:force(H,placed(order,ring(n)),90),method:dense?'Force-directed on complement':'Force-directed'});
  return candidates.filter(c=>validCoords(c.points,n)).map(c=>({...c,cost:quality(H,c.points)})).sort((a,b)=>a.cost-b.cost)[0]||result(base,'Circle');
}

function signature(A){
  const ds=A.map(r=>r.filter(Boolean).length).sort((a,b)=>a-b),ts=A.map((r,i)=>{
    let t=0;for(let u=0;u<A.length;u++)if(r[u])for(let v=u+1;v<A.length;v++)if(r[v]&&A[u][v])t++;return t;
  }).sort((a,b)=>a-b);
  return A.length+':'+ds.join(',')+':'+ts.join(',');
}
export function basicName(A){
  const n=A.length;if(!n)return null;
  const d=A.map(r=>r.filter(Boolean).length),E=d.reduce((s,x)=>s+x,0)/2;
  if(E===0)return {name:n===1?'Complete graph K1':'Independent set on '+n+' vertices'};
  if(E===n*(n-1)/2)return {name:'Complete graph K'+n};
  if(cycleOrder(A))return {name:'Cycle C'+n};
  if(components(A).length===1&&E===n-1&&d.every(x=>x===1||x===2))return {name:'Path P'+n};
  const parts=components(A),cliques=(H,B)=>B.every(C=>C.every(u=>C.every(v=>u===v||H[u][v])));
  if(cliques(A,parts)){
    const counts=new Map();for(const C of parts)counts.set(C.length,(counts.get(C.length)||0)+1);
    return {name:[...counts].sort((a,b)=>b[0]-a[0]).map(([t,s])=>(s===1?'':s+' × ')+'K'+t).join(' + ')};
  }
  const H=complement(A),B=components(H);
  if(B.length>1&&cliques(H,B)){
    return {name:B.length===2?'Complete bipartite graph K('+B.map(c=>c.length).sort((a,b)=>a-b).join(',')+')':'Complete multipartite graph ('+B.map(c=>c.length).sort((a,b)=>a-b).join(', ')+')'};
  }
  return null;
}
export class NamedGraphs{
  constructor(data={models:[],hosts:{}}){
    this.models=Array.isArray(data.models)?data.models:[];
    this.hosts=data.hosts||{};this.bySig=new Map();this.cache=new Map();
    this.models.forEach(m=>{if(typeof m.signature==='string'){if(!this.bySig.has(m.signature))this.bySig.set(m.signature,[]);this.bySig.get(m.signature).push(m);}});
  }
  named(m,P){
    if(!m)return null;
    let coords=null;
    if(Array.isArray(m.coords)&&m.coords.length===P.length){
      coords=[];for(let u=0;u<P.length;u++)coords[P[u]]={x:m.coords[u][0],y:m.coords[u][1]};
      if(!validCoords(coords,P.length))coords=null;
    }
    return {name:m.name,aliases:m.aliases||[],hog:Number.isInteger(m.hog)&&m.hog>0?m.hog:null,coords};
  }
  host(code,A){
    const r=Object.hasOwn(this.hosts,code)?this.hosts[code]:null,m=r&&this.models[r.model];
    // Check the actual marked graph before transferring labels/coordinates.
    if(m&&Array.isArray(r.map)&&r.map.length===A.length&&new Set(r.map).size===A.length&&r.map.every(v=>Number.isInteger(v)&&v>=0&&v<A.length)){
      const Q=decode(m.code);
      if(Q.length===A.length&&Q.every((row,u)=>row.every((v,w)=>v===A[r.map[u]][r.map[w]])))return this.named(m,r.map);
    }
    return basicName(A);
  }
  recognize(A){
    const code=encode(A);
    if(this.cache.has(code))return this.cache.get(code);
    let found=this.host(code,A);
    // Basic families already have precise names, but an independently
    // recognized named model can supply the conventional name and HoG ID.
    if(!found||!found.hog){
      const list=this.bySig.get(signature(A))||[],check=budget(45,1400);
      for(const m of list){
        try{
          const Q=decode(m.code),P=findInduced(Q,A,check);
          if(P){found=this.named(m,P);break;}
        }catch(e){if(e instanceof Limit)break;throw e;}
      }
    }
    if(this.cache.size>=256)this.cache.delete(this.cache.keys().next().value);
    this.cache.set(code,found||null);return found||null;
  }
}


export class PaperLayouts{
  constructor(data={}){
    this.models=data.schema==='eppa-paper-layouts-v1'&&Array.isArray(data.models)?data.models:[];
    this.records=this.models.length?data.records||{}:{};
    this.bySig=new Map();
    for(const m of this.models){
      const k=signature(decode(m.code));
      if(!this.bySig.has(k))this.bySig.set(k,[]);
      this.bySig.get(k).push(m);
    }
  }
  transported(m,A,P){
    if(!m||!Array.isArray(P)||P.length!==A.length||new Set(P).size!==A.length||
       !P.every(v=>Number.isInteger(v)&&v>=0&&v<A.length))return null;
    const Q=decode(m.code);
    if(Q.length!==A.length||!Q.every((r,u)=>r.every((x,v)=>x===A[P[u]][P[v]])))return null;
    if(!Array.isArray(m.coords)||m.coords.length!==A.length)return null;
    const coords=[];
    for(let u=0;u<P.length;u++)coords[P[u]]={x:m.coords[u][0],y:m.coords[u][1]};
    if(!validCoords(coords,A.length))return null;
    return {name:m.name,coords,source:m.source,adaptation:m.adaptation||'',
            method:m.adaptation?'Manuscript layout (adapted)':'Manuscript layout'};
  }
  lookup(code,A,selection=null,allowIso=false){
    const row=Object.hasOwn(this.records,code)?this.records[code]:null;
    if(row){
      const key=selection?.slice().sort((a,b)=>a-b).join(',');
      const P=row.pair_maps?.[key]?.map||row.map;
      const found=this.transported(this.models[row.model],A,P);
      if(found)return found;
    }
    if(!allowIso)return null;
    const check=budget(80,20000);
    for(const m of this.bySig.get(signature(A))||[]){
      try{
        const P=findInduced(decode(m.code),A,check);
        if(P){const r=this.transported(m,A,P);if(r)return r;}
      }catch(e){if(e instanceof Limit)break;throw e;}
    }
    return null;
  }
}

// Geometry only: this never changes the graph's edge set or selected vertices.
// In a grid, straight collinear segments with positive-length overlap must
// have an unrelated endpoint on at least one of the segments (assuming
// distinct vertex positions). Keep unobstructed short segments straight;
// route the longer/obstructed edges around the vertices. Near-collinear
// routed edges are assigned different lanes, not mistaken for block arcs.
const EDGE_EPS=1e-7;
function segmentDistance2(x,y,ax,ay,bx,by){
  const dx=bx-ax,dy=by-ay,d=dx*dx+dy*dy;
  const t=d?Math.max(0,Math.min(1,((x-ax)*dx+(y-ay)*dy)/d)):0;
  return (x-ax-t*dx)**2+(y-ay-t*dy)**2;
}
function edgeFrame(P,u,v){
  const a=P[u],b=P[v],length=Math.hypot(b.x-a.x,b.y-a.y);
  const x=length?(b.x-a.x)/length:1,y=length?(b.y-a.y)/length:0;
  return {u,v,a,b,length,x,y,local:p=>({x:(p.x-a.x)*x+(p.y-a.y)*y,y:-(p.x-a.x)*y+(p.y-a.y)*x})};
}
function heightAt(route,t){
  const s=1-t;return 3*s*t*(s*route.b1+t*route.b2);
}
function routePoint(r,t){
  const h=heightAt(r,t),x=r.length*t;
  return {x:r.a.x+r.x*x-r.y*h,y:r.a.y+r.y*x+r.x*h};
}
function controls(r){
  return [{x:r.a.x+(r.b.x-r.a.x)/3-r.y*r.b1,y:r.a.y+(r.b.y-r.a.y)/3+r.x*r.b1},
          {x:r.a.x+2*(r.b.x-r.a.x)/3-r.y*r.b2,y:r.a.y+2*(r.b.y-r.a.y)/3+r.x*r.b2}];
}
function routePath(r){
  if(!r.curved)return null;
  const [a,b]=controls(r);
  return 'M '+r.a.x+' '+r.a.y+' C '+a.x+' '+a.y+' '+b.x+' '+b.y+' '+r.b.x+' '+r.b.y;
}
// The projection along a chord is exactly linear for these cubics. Compare
// lanes only over overlapping, nearly collinear chords; ordinary crossings
// do not trigger bends. Skip endpoints so sharing a vertex is not a penalty.
function nearLanes(r,previous,tolerance){
  const out=[];
  for(const s of previous){
    if(!s.curved||s.length<EDGE_EPS)continue;
    const a=r.local(s.a),b=r.local(s.b);
    if(Math.max(Math.abs(a.y),Math.abs(b.y))>tolerance)continue;
    const lo=Math.max(0,Math.min(a.x,b.x)),hi=Math.min(r.length,Math.max(a.x,b.x));
    if(hi-lo<Math.max(10,tolerance))continue;
    out.push({s,lo,hi,a,b});
  }
  return out;
}
function lanePenalty(r,lanes,clearance){
  let penalty=0;
  for(const {s,lo,hi,a,b} of lanes){
    if(Math.abs(b.x-a.x)<EDGE_EPS)continue;
    let close=0;
    for(const z of [.2,.4,.6,.8]){
      const x=lo+(hi-lo)*z,t=(x-a.x)/(b.x-a.x);
      const q=routePoint(s,t),p=r.local(q);
      if(Math.abs(p.y-heightAt(r,x/r.length))<clearance)close++;
    }
    // A single ordinary crossing is fine; two close samples suggest a lane
    // that would visually merge over a significant part of its length.
    if(close>1)penalty+=close-1;
  }
  return penalty;
}
function evaluateRoute(r,obstacles,bounds,clearance,lanes,fast=false){
  // The maximum deviation of the cubic from its sampled chord polyline is
  // bounded by sup |f''|/(8*N^2). Add that amount to the clearance, so a
  // clear polyline certifies clearance of the actual cubic as well.
  const steps=fast?16:32,dx=r.length/steps,ys=new Float64Array(steps+1);
  const error=Math.max(Math.abs(-12*r.b1+6*r.b2),Math.abs(6*r.b1-12*r.b2))/(8*steps*steps);
  const required=clearance+error,rr=required*required;
  let clipped=0,depth=0,hits=0;
  for(let k=0;k<=steps;k++){
    const t=k/steps;ys[k]=heightAt(r,t);
    const x=r.a.x+r.x*r.length*t-r.y*ys[k],y=r.a.y+r.y*r.length*t+r.x*ys[k],margin=2+error;
    clipped=Math.max(clipped,bounds[0]+margin-x,bounds[1]+margin-y,x-bounds[2]+margin,y-bounds[3]+margin,0);
  }
  for(const o of obstacles){
    if(o.x< -required||o.x>r.length+required)continue;
    const lo=Math.max(0,Math.floor((o.x-required)/dx)),hi=Math.min(steps-1,Math.floor((o.x+required)/dx));
    let best=rr;
    for(let k=lo;k<=hi;k++){
      best=Math.min(best,segmentDistance2(o.x,o.y,dx*k,ys[k],dx*(k+1),ys[k+1]));
    }
    if(best<rr-EDGE_EPS){hits++;depth+=required-Math.sqrt(best);}
  }
  return {hits,depth,clipped,lanes:lanePenalty(r,lanes,Math.max(5,clearance*.85))};
}
function routeScore(r,result){
  // Prefer no obscured vertices and an in-bounds route. A minor crossing
  // is preferable to an excessively long detour. The stable tie-break
  // favours the smaller bend and uses the original vertex labels.
  return 1000000*Number(result.clipped>0)+100000*result.hits+1500*result.depth+5000*result.clipped+
    80*result.lanes+Math.abs(r.b1)+Math.abs(r.b2)+.18*Math.abs(r.b1-r.b2);
}
export function routeGraphEdges(P,E,{radius=5.6,bounds=[0,0,320,260],fast=false,previousRoutes=[]}={}){
  if(!Array.isArray(P)||!P.every(p=>p&&Number.isFinite(p.x)&&Number.isFinite(p.y)))throw Error('Invalid edge drawing coordinates');
  // A generous gap distinguishes the arc from a vertex incidence.
  const clearance=radius+5.0;
  const frames=E.map(([u,v],index)=>{
    const r=edgeFrame(P,u,v);
    const obstacles=P.flatMap((p,w)=>w===u||w===v?[]:[r.local(p)]);
    const blocked=r.length>EDGE_EPS&&obstacles.some(o=>segmentDistance2(o.x,o.y,0,0,r.length,0)<clearance*clearance);
    return {...r,index,obstacles,blocked,b1:0,b2:0,curved:false};
  });
  const result=Array(E.length),previous=[];
  const preferred=fast?new Map(previousRoutes.filter(r=>r.curved).map(r=>[r.u+','+r.v,r])):new Map();
  // Shorter unobstructed edges retain the direct connection. Avoid changing
  // the input order: the renderer separately controls highlight z-order.
  for(const r of frames.slice().sort((a,b)=>a.length-b.length||a.index-b.index)){
    let chosen=r;
    if(r.blocked){
      // During motion prefer stable, checked lanes. Full inter-edge separation
      // is refined on release; skip its expensive search while dragging.
      const lanes=fast?[]:nearLanes(r,previous,clearance*1.25);
      let best=Infinity,bestEvaluation=null;
      // The midpoint bow for a symmetric cubic is .75*b, much more visible
      // than the 3.5-unit bow of the dashed block-pair quadratic.
      // Avoid tiny bows even when a smaller displacement would suffice.
      const isClear=ev=>ev&&ev.hits===0&&ev.clipped===0&&ev.lanes===0;
      const tryCurve=(b1,b2)=>{
        const candidate={...r,b1,b2,curved:true},ev=evaluateRoute(candidate,r.obstacles,bounds,clearance,lanes,fast);
        const score=routeScore(candidate,ev);
        if(score<best-EDGE_EPS){best=score;chosen=candidate;bestEvaluation=ev;}
        return isClear(ev);
      };
      // During dragging, reuse the previous lane if it is still clear.
      // Test its geometry again: another vertex may have moved into it.
      const old=preferred.get(r.u+','+r.v);
      const reused=old&&tryCurve(old.b1,old.b2);
      if(!reused){
        const bends=fast?[34,48,66,100,150]:[34,44,58,76,100,130,165];
        search:for(const magnitude of bends){
          for(const sign of [1,-1]){
            const b=sign*magnitude;
            const options=fast?[[b,b],[b,.45*b],[.45*b,b]]:[[b,b],[b,.45*b],[.45*b,b],[b,-.7*b],[-.7*b,b]];
            for(const [b1,b2] of options){
              const good=tryCurve(b1,b2);
              if(fast&&good)break search;
            }
          }
          // Larger bends cannot improve a clear, separated, in-bounds route
          // once their minimum possible bend cost exceeds the best score.
          if(isClear(bestEvaluation)&&1.45*magnitude>best)break;
        }
      }
      if(!fast&&(bestEvaluation.hits||bestEvaluation.clipped)){
        for(const b1 of [-180,-145,-110,-80,-55,-34,0,34,55,80,110,145,180])for(const b2 of [-180,-145,-110,-80,-55,-34,0,34,55,80,110,145,180]){
          if(Math.max(Math.abs(b1),Math.abs(b2))<34)continue;
          tryCurve(b1,b2);
        }
      }
      // Coincident or nearly coincident dragged vertices may make clearance
      // impossible. Still draw the real edge, and record the compromise.
      chosen={...chosen,clear:bestEvaluation.hits===0&&bestEvaluation.clipped===0};
    }
    previous.push(chosen);
    result[r.index]={u:r.u,v:r.v,curved:chosen.curved,clear:r.length>EDGE_EPS&&(chosen.clear??true),
      path:routePath(chosen),b1:chosen.b1,b2:chosen.b2};
  }
  return result;
}
