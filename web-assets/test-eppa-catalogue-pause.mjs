import assert from 'node:assert/strict';
import {createActivity} from './eppa-catalogue-activity.mjs';
import {createArchiveClient,makeCompactBrowse,makeRestartableWorker} from './eppa-catalogue-client.mjs';

const tick=()=>new Promise(r=>setImmediate(r));
function harness(){
  const workers=[];
  return {workers,factory:()=>{
    const w={messages:[],dead:false,postMessage(m){assert(!this.dead);this.messages.push(m);},
      terminate(){this.dead=true;},reply(m,fields){this.onmessage?.({data:{id:m.id,...fields}});}};
    workers.push(w);return w;
  }};
}
{
  const a=createActivity(),h=harness(),c=createArchiveClient(a,h.factory);
  a.pause();const p=c.request('readJSON',['manifest']);
  await tick();assert.equal(h.workers.length,0,'no archive startup while animation runs');
  a.resume();await tick();
  const first=h.workers[0];assert.equal(first.messages.length,1);
  a.pause();assert(first.dead);
  first.reply(first.messages[0],{value:'STALE'});await tick();assert.equal(h.workers.length,1);
  a.resume();await tick();
  const second=h.workers[1];assert.deepEqual(second.messages[0].args,first.messages[0].args);
  second.reply(second.messages[0],{value:'verified'});
  assert.equal((await p).value,'verified');c.dispose();assert(second.dead);
}
{
  const a=createActivity(),h=harness(),controller=new AbortController();
  const p=makeCompactBrowse(a,h.factory,{orders:{}},{mode:'occupancy'},()=>{},controller.signal);
  await tick();const w=h.workers[0],m=w.messages[0];assert.equal(m.method,'browse');
  w.reply(m,{value:{total:42,checked:42,missingOrders:[],counts:{match:42}}});
  const session=await p;
  const page=session.page(25);await tick();const old=w.messages[1];assert.equal(old.method,'page');
  a.pause();assert(w.dead);w.reply(old,{value:['incorrect result']});
  await tick();assert.equal(h.workers.length,1);
  a.resume();await tick();
  const fresh=h.workers[1];assert.equal(fresh.messages[0].method,'browse');
  assert.deepEqual(fresh.messages[0].args,m.args);
  fresh.reply(fresh.messages[0],{value:{total:42,checked:42,missingOrders:[],counts:{match:42}}});
  await tick();assert.equal(fresh.messages[1].method,'page');assert.deepEqual(fresh.messages[1].args,[25,25]);
  fresh.reply(fresh.messages[1],{value:['correct']});assert.deepEqual(await page,['correct']);
  a.pause();const cancelled=session.page(0);await tick();controller.abort();
  await assert.rejects(cancelled);a.resume();await tick();assert.equal(h.workers.length,2,'stopped searches never resurrect');
}
{
  const a=createActivity(),h=harness(),w=makeRestartableWorker(a,h.factory);
  const responses=[],req={type:'search',query:'test'};let restarts=0;
  w.onmessage=e=>responses.push(e.data);w.onRestart=()=>{restarts++;responses.length=0;};
  w.postMessage(req);const old=h.workers[0];old.onmessage({data:'partial'});
  a.pause();assert(old.dead);old.onmessage({data:'stale'});assert.deepEqual(responses,['partial']);
  a.resume();assert.equal(restarts,1);const next=h.workers[1];assert.deepEqual(next.messages,[req]);next.onmessage({data:'fresh'});
  assert.deepEqual(responses,['fresh']);a.pause();w.terminate();a.resume();assert.equal(h.workers.length,2);
}
{
  const a=createActivity(),h=harness(),w=makeRestartableWorker(a,h.factory);
  a.pause();w.postMessage({type:'check'});assert.equal(h.workers.length,0);
  a.resume();assert.equal(h.workers.length,1);w.terminate();
}
console.log('Archive startup, worker termination, stale-message rejection, exact request restart, restored pagination, user cancellation, and replay verified.');
