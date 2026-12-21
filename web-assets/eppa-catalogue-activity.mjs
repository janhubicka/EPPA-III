// One lifecycle for the launch dialog and the catalogue. No timers or polling.
export function createActivity(){
  let paused=false;
  const listeners=new Set();
  function set(value){
    if(paused===value)return;
    paused=value;
    for(const f of [...listeners])f(paused);
  }
  return {
    get paused(){return paused;},
    pause(){set(true);},
    resume(){set(false);},
    subscribe(f){listeners.add(f);return ()=>listeners.delete(f);},
    whenRunning(signal){
      if(signal?.aborted)return Promise.reject(signal.reason);
      if(!paused)return Promise.resolve();
      return new Promise((resolve,reject)=>{
        const cleanup=()=>{listeners.delete(onChange);signal?.removeEventListener('abort',onAbort);};
        const onChange=value=>{if(!value){cleanup();resolve();}};
        const onAbort=()=>{cleanup();reject(signal.reason);};
        listeners.add(onChange);signal?.addEventListener('abort',onAbort,{once:true});
      });
    }
  };
}
export const catalogueActivity=createActivity();
