import assert from 'node:assert/strict';
import {createReadStream,createWriteStream} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {createInterface} from 'node:readline';
import {Readable,Transform} from 'node:stream';
import {pipeline} from 'node:stream/promises';
import {createGzip} from 'node:zlib';
// Large orders must not hold every detailed profile or a single giant
// serialized JSON string in V8. Stream completed profiles to disk, then add
// their exact host weights during a second sequential pass.
export async function emitProfilePayload(dir,spool,header,profiles){
  const hash=createHash('sha256');let bytes=0,packedBytes=0;
  async function* chunks(){
    yield JSON.stringify(header).slice(0,-1)+',"profiles":[';
    let i=0;
    for await(const line of createInterface({input:createReadStream(spool),crlfDelay:Infinity})){
      const p=JSON.parse(line);assert.equal(p.id,i);
      p.hosts=profiles[i].hosts;
      yield (i++?',':'')+JSON.stringify(p);
    }
    assert.equal(i,profiles.length);yield ']}\n';
  }
  const tap=new Transform({transform(b,_,cb){hash.update(b);bytes+=b.length;cb(null,b);}});
  const packed=new Transform({transform(b,_,cb){packedBytes+=b.length;cb(null,b);}});
  const file='profiles.json.gz';
  await pipeline(Readable.from(chunks()),tap,createGzip({level:9}),packed,createWriteStream(join(dir,file)));
  return {file,bytes,packedBytes,sha256:hash.digest('hex')};
}
