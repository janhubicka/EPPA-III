import json, hashlib, datetime, pathlib
root=pathlib.Path(__file__).parent
manifest=json.loads((root/'metadata.json').read_text())
def oid(kind,b):return hashlib.sha1(f'{kind} {len(b)}\0'.encode()+b).hexdigest()
def save(kind,h,b):
    if oid(kind,b)!=h: raise ValueError(f'{kind} {h} hash mismatch')
    (root/'objects'/h).write_bytes(b)
for h,entries in manifest['trees'].items():
    # API recursively enumerates Git tree in canonical Git entry order.
    entries=sorted(entries,key=lambda x:(x[1]+('/' if x[3]=='tree' else '')).encode())
    b=b''.join(f'{int(mode,8):o} {name}\0'.encode()+bytes.fromhex(sha) for mode,name,sha,typ in entries)
    save('tree',h,b)
print('Exact trees',len(manifest['trees']))
for h,c in manifest['commits'].items():
    prefix=f"tree {c['tree']['sha']}\n"+''.join(f"parent {p['sha']}\n" for p in c['parents'])
    def person(kind,offset):
        x=c[kind];t=int(datetime.datetime.fromisoformat(x['date'].replace('Z','+00:00')).timestamp())
        return f"{kind} {x['name']} <{x['email']}> {t} {offset}\n"
    zones=['+0000','-0000']+[f"{s}{i:02d}{m:02d}" for i in range(15) for m in (0,15,30,45) for s in '+-' if i or m]
    found=False
    for za in zones:
        if found:break
        for zc in zones:
            header=prefix+person('author',za)+person('committer',zc)+'\n'
            for ending in ('\n','','\n\n'):
                b=(header+c['message']+ending).encode()
                if oid('commit',b)==h:
                    save('commit',h,b);found=True;break
            if found:break
    if not found: raise ValueError(f'Cannot reconstruct exact commit {h}')
print('Exact commits',len(manifest['commits']))
