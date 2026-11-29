// Reusable geometry-only interaction assertions for browser tests.
import assert from 'node:assert/strict';
export async function graphGeometry(svg){
  return svg.evaluate(el=>[...el.querySelectorAll('[data-drag-region]')].map(r=>{
    const points=[...r.querySelectorAll('circle[data-v],g[data-vertex]')].map(v=>{
      const group=v.localName==='g';
      return [Number(group?v.dataset.vertex:v.dataset.v),
        Number(group?v.dataset.x:v.getAttribute('cx')),Number(group?v.dataset.y:v.getAttribute('cy')),
        v.dataset.selected??v.dataset.highlighted??''];
    }).sort((a,b)=>a[0]-b[0]);
    const edges=[...r.querySelectorAll('line[data-u][data-v]')].map(e=>[
      Number(e.dataset.u),Number(e.dataset.v),e.dataset.relation??'edge',
      Number(e.getAttribute('x1')),Number(e.getAttribute('y1')),
      Number(e.getAttribute('x2')),Number(e.getAttribute('y2')),e.dataset.highlighted??''
    ]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2].localeCompare(b[2]));
    return {points,edges};
  }));
}
export function validateEndpoints(geometry){
  for(const r of geometry){
    const P=new Map(r.points.map(([id,x,y])=>[id,[x,y]]));
    for(const [u,v,kind,x1,y1,x2,y2] of r.edges){
      assert.deepEqual([x1,y1],P.get(u),'incorrect first endpoint');
      assert.deepEqual([x2,y2],P.get(v),'incorrect second endpoint');
    }
  }
}
export async function dragAndCheck(page,svg,selector,dx=20,dy=12){
  await svg.scrollIntoViewIfNeeded();
  const target=svg.locator(selector);
  assert.equal(await target.count(),1);
  const before=await graphGeometry(svg);
  validateEndpoints(before);
  const hit=await target.evaluate(el=>{
    const group=el.localName==='g',p=el.ownerSVGElement.createSVGPoint();
    p.x=Number(group?el.dataset.x:el.getAttribute('cx'));p.y=Number(group?el.dataset.y:el.getAttribute('cy'));
    const q=p.matrixTransform(el.ownerSVGElement.getScreenCTM());
    return {x:q.x,y:q.y,id:Number(group?el.dataset.vertex:el.dataset.v),region:[...el.ownerSVGElement.querySelectorAll('[data-drag-region]')].indexOf(el.closest('[data-drag-region]'))};
  });
  await page.mouse.move(hit.x,hit.y);await page.mouse.down();
  await page.mouse.move(hit.x+dx,hit.y+dy,{steps:5});await page.mouse.up();
  const after=await graphGeometry(svg);
  validateEndpoints(after);
  assert.notDeepEqual(after[hit.region].points.find(p=>p[0]===hit.id),before[hit.region].points.find(p=>p[0]===hit.id),'vertex did not move');
  for(let i=0;i<before.length;i++){
    assert.deepEqual(after[i].edges.map(e=>[...e.slice(0,3),e[7]]),before[i].edges.map(e=>[...e.slice(0,3),e[7]]));
    assert.deepEqual(after[i].points.map(p=>[p[0],p[3]]),before[i].points.map(p=>[p[0],p[3]]));
    for(const point of before[i].points)if(i!==hit.region||point[0]!==hit.id)assert.deepEqual(after[i].points.find(p=>p[0]===point[0]),point);
  }
  return {before,after};
}
