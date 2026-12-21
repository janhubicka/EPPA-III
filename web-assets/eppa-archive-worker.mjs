// Only the worker reads, decompresses, parses or searches the archive.
// It is terminated (not merely hidden) for the duration of a launch.
import {loadShardIndex,exactRecord,loadStorage,readDataJSON} from './catalogue-io.mjs';
import {loadCompactRegistry,compactBrowse,lookupCompactRecord,loadOrdinaryExtension} from './compact-browse.mjs?v=shared-profiles-2';
let session=null;
async function readJSON(url,options){
  const r=await fetch(url,options);if(!r.ok)throw Error(r.status+' '+url);return r.json();
}
const methods={loadShardIndex,exactRecord,loadStorage,readDataJSON,readJSON,lookupCompactRecord,loadOrdinaryExtension,
  async loadCompactRegistry(...args){
    const r=await loadCompactRegistry(...args);return r?{...r,url:String(r.url)}:null;
  }
};
self.onmessage=async({data:{id,method,args}})=>{
  try{
    let value;
    if(method==='browse'){
      session=await compactBrowse(...args,p=>self.postMessage({id,progress:p}));
      const {total,counts,checked,missingOrders}=session;
      value={total,counts,checked,missingOrders};
    }else if(method==='page'){
      if(!session)throw Error('Missing compact browse session');
      value=await session.page(...args);
    }else{
      if(!Object.hasOwn(methods,method))throw Error('Unknown archive request');
      value=await methods[method](...args);
    }
    self.postMessage({id,value});
  }catch(e){self.postMessage({id,error:e?.message??String(e)});}
};
