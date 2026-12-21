// All archive operations run in a disposable worker. Pausing kills the worker
// immediately, including synchronous index scans, JSON parsing and decompression.
import {catalogueActivity} from './eppa-catalogue-activity.mjs';
const interrupted=Symbol('catalogue paused or session invalidated');
const defaultFactory=()=>new Worker(new URL('./eppa-archive-worker.mjs',import.meta.url),{type:'module'});

export function createArchiveClient(activity=catalogueActivity,makeWorker=defaultFactory,signal){
  let worker=null,epoch=0,sequence=0,disposed=false;
  const pending=new Map();
  const stopped=()=>signal?.reason??Error('Archive client closed');
  function terminate(reason){
    const old=worker;worker=null;epoch++;
    if(old)old.terminate();
    for(const {reject} of pending.values())reject(reason);
    pending.clear();
  }
  const unsubscribe=activity.subscribe(paused=>{if(paused)terminate(interrupted);});
  function dispose(){
    if(disposed)return;disposed=true;unsubscribe();signal?.removeEventListener('abort',dispose);
    terminate(stopped());
  }
  if(signal?.aborted)dispose();else signal?.addEventListener('abort',dispose,{once:true});
  function getWorker(){
    if(worker)return worker;
    const w=worker=makeWorker();
    w.onmessage=({data})=>{
      if(w!==worker||activity.paused)return; // Ignore even previously queued messages.
      const p=pending.get(data.id);if(!p)return;
      if(Object.hasOwn(data,'progress')){p.progress?.(data.progress);return;}
      pending.delete(data.id);
      if(Object.hasOwn(data,'error'))p.reject(Error(data.error));
      else p.resolve({value:data.value,epoch});
    };
    w.onerror=e=>{if(w===worker)terminate(Error(e.message||'Archive worker failed'));};
    w.onmessageerror=()=>{if(w===worker)terminate(Error('Archive worker message could not be decoded'));};
    return w;
  }
  async function once(method,args,progress,expectedEpoch){
    await activity.whenRunning(signal);
    if(disposed)throw stopped();
    if(activity.paused||(expectedEpoch!==undefined&&expectedEpoch!==epoch))throw interrupted;
    const w=getWorker(),id=++sequence;
    return new Promise((resolve,reject)=>{
      pending.set(id,{resolve,reject,progress});
      try{w.postMessage({id,method,args});}catch(e){pending.delete(id);reject(e);}
    });
  }
  async function request(method,args,progress){
    for(;;){
      try{return await once(method,args,progress);}
      catch(e){if(e!==interrupted)throw e;}
    }
  }
  return {once,request,dispose,get epoch(){return epoch;}};
}
const archive=createArchiveClient();
const invoke=async(method,args)=>(await archive.request(method,args)).value;
export const readJSON=(url,options)=>invoke('readJSON',[String(url),options]);
export const readDataJSON=(url,packed)=>invoke('readDataJSON',[String(url),packed]);
export const loadStorage=base=>invoke('loadStorage',[String(base)]);
export const loadShardIndex=(base,manifest)=>invoke('loadShardIndex',[String(base),manifest]);
export const exactRecord=(...args)=>invoke('exactRecord',args);
export const loadOrdinaryExtension=(base,legacy)=>invoke('loadOrdinaryExtension',[String(base),legacy]);
export const loadCompactRegistry=(base,manifest)=>invoke('loadCompactRegistry',[String(base),manifest]);
export const lookupCompactRecord=(...args)=>invoke('lookupCompactRecord',args);

export async function makeCompactBrowse(activity,factory,reg,request,onProgress,signal){
  const client=createArchiveClient(activity,factory,signal);
  let current=null,scanning=null;
  // A finished session is cheap to keep while idle. If a launch terminated
  // its worker, reconstruct the same query lazily on the next page request.
  async function ensure(progress){
    if(current?.epoch===client.epoch)return current;
    if(!scanning)scanning=client.request('browse',[reg,request],progress)
      .then(result=>current=result).finally(()=>{scanning=null;});
    return scanning;
  }
  try{
    const first=await ensure(onProgress);
    return {...first.value,async page(offset,size=25){
      for(;;){
        try{
          const s=await ensure();
          return (await client.once('page',[offset,size],undefined,s.epoch)).value;
        }catch(e){if(e!==interrupted)throw e;}
      }
    }};
  }catch(e){client.dispose();throw e;}
}
export const compactBrowse=(reg,request,progress,signal)=>makeCompactBrowse(catalogueActivity,defaultFactory,reg,request,progress,signal);

// Legacy search and per-selection workers do not expose safe interrupt
// checkpoints. Keep their exact request and restart it once after the show.
export function makeRestartableWorker(activity,makeWorker){
  let native=null,request,closed=false,restart=false;
  const wrapper={onmessage:null,onerror:null,onRestart:null,postMessage(data){
    if(closed)return;
    request=data;restart=false;start();
  },terminate(){
    if(closed)return;closed=true;unsubscribe();kill();request=undefined;
  }};
  function kill(){const w=native;native=null;if(w)w.terminate();}
  function start(){
    if(closed||activity.paused||native||request===undefined)return;
    if(restart){restart=false;wrapper.onRestart?.();}
    if(closed||activity.paused)return;
    let w;try{w=native=makeWorker();}catch(e){wrapper.onerror?.(e);return;}
    w.onmessage=e=>{if(w===native&&!activity.paused)wrapper.onmessage?.(e);};
    w.onerror=e=>{if(w===native&&!activity.paused)wrapper.onerror?.(e);};
    w.onmessageerror=e=>{if(w===native&&!activity.paused)wrapper.onerror?.(e);};
    w.postMessage(request);
  }
  const unsubscribe=activity.subscribe(paused=>{
    if(paused){if(native){restart=true;kill();}}
    else start();
  });
  return wrapper;
}
export const catalogueWorker=url=>makeRestartableWorker(catalogueActivity,()=>new Worker(url,{type:'module'}));
