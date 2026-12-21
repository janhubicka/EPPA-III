// Exercise the generated, content-addressed modules against the actual site.
// Node workers run the identical browser archive code, with only the platform
// message bridge adapted. No census files are altered and only order 1 is read.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createServer} from 'node:http';
import {resolve,dirname,join,relative} from 'node:path';
import {pathToFileURL} from 'node:url';
import {Worker as Thread} from 'node:worker_threads';
import {createHash} from 'node:crypto';

const root=resolve(process.argv[2]||'site');
const html=await readFile(join(root,'index.html'),'utf8');
const entry=[...html.matchAll(/<script type="module" src="([^"]+)"><\/script>/g)].map(m=>m[1]);
const bootstrap=entry.filter(x=>x.startsWith('eppa-catalogue-bootstrap-'));
assert.equal(bootstrap.length,1);assert(!entry.some(x=>x.startsWith('app.mjs')||x.startsWith('eppa-launch-')));
async function checked(name){
  const b=await readFile(join(root,name));
  assert.equal(createHash('sha256').update(b).digest('hex').slice(0,12),name.match(/-([0-9a-f]{12})\.mjs$/)[1],name);
  return b.toString();
}
const boot=await checked(bootstrap[0]);
const launch=boot.match(/import "\.\/(eppa-launch-[0-9a-f]+\.mjs)"/)[1];
const activityName=boot.match(/from "\.\/(eppa-catalogue-activity-[0-9a-f]+\.mjs)"/)[1];
const appName=boot.match(/await import\("\.\/(eppa-paused-app-[0-9a-f]+\.mjs)"\)/)[1];
assert(boot.indexOf('await catalogueActivity.whenRunning()')<boot.indexOf('await import('));
const launchCode=await checked(launch);
assert(launchCode.includes(activityName)&&launchCode.includes('catalogueActivity.pause()')&&launchCode.includes('catalogueActivity.resume()'));
const app=await checked(appName);
const clientName=app.match(/from '\.\/(eppa-catalogue-client-[0-9a-f]+\.mjs)'/)[1];
assert(app.includes(activityName));assert(app.includes('await catalogueActivity.whenRunning()'));
assert(!/\bfetch\(/.test(app));assert(!/new Worker\(/.test(app));
const clientCode=await checked(clientName);
assert(clientCode.includes(activityName));
const workerName=clientCode.match(/new URL\('\.\/(eppa-archive-worker-[0-9a-f]+\.mjs)'/)[1];
await checked(workerName);
const {createActivity}=await import(pathToFileURL(join(root,activityName)));
const {createArchiveClient,makeCompactBrowse}=await import(pathToFileURL(join(root,clientName)));

const server=createServer(async(req,res)=>{
  try{
    const path=resolve(root,'.'+new URL(req.url,'http://localhost').pathname);
    if(relative(root,path).startsWith('..'))throw Error('Outside fixture');
    const data=await readFile(path);res.writeHead(200);res.end(data);
  }catch{res.writeHead(404);res.end();}
});
await new Promise(r=>server.listen(0,'127.0.0.1',r));
const base='http://127.0.0.1:'+server.address().port+'/';
const threads=[];
let creations=0;
function factory(){
  creations++;
  const script=`import {parentPort} from 'node:worker_threads';
    globalThis.self=globalThis;
    self.postMessage=x=>parentPort.postMessage(x);
    await import(${JSON.stringify(pathToFileURL(join(root,workerName)).href)});
    parentPort.on('message',data=>self.onmessage({data}));`;
  const worker=new Thread(new URL('data:text/javascript,'+encodeURIComponent(script)));
  threads.push(worker);
  const proxy={postMessage:x=>worker.postMessage(x),terminate:()=>worker.terminate()};
  worker.on('message',data=>proxy.onmessage?.({data}));worker.on('error',e=>proxy.onerror?.(e));
  return proxy;
}
const a=createActivity(),c=createArchiveClient(a,factory);
const abort=new AbortController();
try{
  a.pause();const manifest=c.request('readJSON',[base+'catalogue/index.json',{}]);
  await new Promise(r=>setTimeout(r,25));assert.equal(creations,0);
  a.resume();const legacy=(await manifest).value;
  const reg=(await c.request('loadCompactRegistry',[base,{...legacy,orders:[...legacy.orders,...(await c.request('loadOrdinaryExtension',[base,legacy])).value]}])).value;
  assert.equal(typeof reg.url,'string');assert.equal(reg.orders[1].records,1);
  // Real content, original readers, exact index and exact witness.
  const {CLASSIFICATION_GROUPS}=await import(pathToFileURL(join(root,'core.mjs')));
  const d={mode:'occupancy',min:1,max:1,availableOrders:[1],ratio:'0',classification:CLASSIFICATION_GROUPS,connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,coherence:'all'};
  const {compactBrowse}=await import(pathToFileURL(join(root,'compact-browse.mjs')));
  const reference=await compactBrowse(reg,d);
  const session=await makeCompactBrowse(a,factory,reg,d,()=>{},abort.signal);
  assert.equal(session.total,reference.total);assert.equal(session.checked,reference.checked);assert.deepEqual(session.counts,reference.counts);
  assert.deepEqual(await session.page(0),await reference.page(0));
  const n=creations;a.pause();const page=session.page(0);
  await new Promise(r=>setTimeout(r,25));assert.equal(creations,n);
  a.resume();assert.deepEqual(await page,await reference.page(0));assert.equal(creations,n+1);
  console.log('Generated entrypoint waits for launch; actual catalogue worker matches original exact order-1 browse and resumes pagination.');
}finally{
  abort.abort();c.dispose();await Promise.all(threads.map(w=>w.terminate()));await new Promise(r=>server.close(r));
}
