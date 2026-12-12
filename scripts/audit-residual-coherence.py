#!/usr/bin/env python3
"""Audit immutable residual-coherence worker patches, preserving known statuses.

Produces a source-bound candidate overlay only; does not alter the live site.
"""
import argparse, gzip, hashlib, json, re, gc
from collections import Counter
from pathlib import Path

VALID={'yes','no','unknown'}
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads(p.read_bytes())
def require(ok,msg):
    if not ok: raise ValueError(msg)
def mask(x):
    require(isinstance(x,str) and re.fullmatch('[0-9a-f]+',x) is not None,'bad mask')
    return int(x,16)
def statuses(p):
    require(len(p['maxima'])==len(p['maximal_statuses']),'maximal alignment')
    yield 'maximal_statuses',p['maxima']
    if 'coherence' in p:
        require(len(p['positive'])==len(p['coherence']),'positive alignment')
        yield 'coherence',[x['mask'] for x in p['positive']]

def counts(data):
    c=Counter()
    for p in data['profiles']:
        w=p['hosts']
        require(type(w) is int and w>0,'invalid weight')
        c['records']+=w
        if p['coherenceComplete']:
            require(all('unknown' not in p[k] for k,_ in statuses(p)),'invalid complete profile')
            c['coherenceHosts']+=w
        for k,ms in statuses(p):
            for s in p[k]:
                require(s in VALID,'invalid status')
                c[('maximal' if k=='maximal_statuses' else 'positive')+s.title()]+=w
    return c

def merge(data,reports,m):
    n=data['order'];groups={};by_id=[]
    require(len(data['profiles'])==m['profiles'] and len(data['actions'])==m['actions'],'profile dimensions')
    for i,a in enumerate(data['actions']):
        key=json.dumps(a['gs'],separators=(',',':'))
        g=groups.setdefault(key,dict(ids=[],unknown=Counter(),known={},patch={}))
        g['ids'].append(i);by_id.append(g)
    def add(g,S,s,w):
        S=mask(S);require(s in VALID,'bad status')
        if s=='unknown':g['unknown'][S]+=w
        else:
            require(g['known'].get(S,s)==s,'known status conflict')
            g['known'][S]=s
    for i,p in enumerate(data['profiles']):
        require(p['id']==i and 0<=p['action']<len(by_id),'bad profile index')
        for k,ms in statuses(p):
            for S,s in zip(ms,p[k]):add(by_id[p['action']],S,s,p['hosts'])
    for i,a in enumerate(data['actions']):
        for S,s in a.get('marked_coherence',[]):
            if s!='unknown':add(by_id[i],S,s,0)
    candidates=sorted((g for g in groups.values() if g['unknown']),key=lambda g:(-sum(g['unknown'].values()),-len(g['unknown']),g['ids'][0]))
    before=counts(data)
    for k in ('records','coherenceHosts','maximalYes','maximalNo','maximalUnknown','positiveYes','positiveNo','positiveUnknown'):
        require(before[k]==m[k],f'base count mismatch {n} {k}')
    require(before['records']==m['records'],'record coverage')
    lanes=len(reports)
    require(lanes>0 and sorted(r['lane'] for r in reports)==list(range(lanes)),'incomplete or duplicate lanes')
    audited=0
    for r in sorted(reports,key=lambda r:r['lane']):
        require(r['schema']=='eppa-residual-coherence-results-v1' and r['order']==n and r['lanes']==lanes,'wrong lane identity')
        for k in ('source_sha256','archive_manifest_sha256'):
            require(r[k]==m[k],f'wrong {k}')
        require(r['base_payload_sha256']==m['payload']['sha256'],'wrong payload identity')
        selected=candidates[r['lane']::lanes]
        require(r['totalActions']==len(selected) and len(r['actions'])<=len(selected),'wrong lane assignments')
        for g,x in zip(selected,r['actions']):
            require(x['ids']==g['ids'] and x['tests']==len(g['unknown']),'wrong action group or marks')
            patch={}
            for S,s in x['results']:
                S=mask(S)
                require(S in g['unknown'] and S not in patch and s in ('yes','no'),'not an undecided mark')
                require(g['known'].get(S,s)==s,'contradicts known status')
                patch[S]=s
            require(len(patch)==x['resolved'] and sum(g['unknown'][S] for S in patch)==x['weighted'],'wrong result totals')
            require(not g['patch'],'duplicate action group')
            g['patch']=patch;audited+=1
    changes=0
    for p in data['profiles']:
        patch=by_id[p['action']]['patch']
        if not patch:continue
        for k,ms in statuses(p):
            for i,S in enumerate(ms):
                if p[k][i]=='unknown' and mask(S) in patch:
                    p[k][i]=patch[mask(S)]
                    if k=='coherence' and 'coherence_methods' in p:
                        require(len(p['coherence_methods'])==len(p[k]),'bad methods')
                        p['coherence_methods'][i]='residual-gap-exact'
                    changes+=1
        if p['status'] in ('coherence-only','complete-obstacles','homogeneous-structural'):
            p['coherenceComplete']=all('unknown' not in p[k] for k,_ in statuses(p))
        if 'allPositiveCoherent' in p:
            p['allPositiveCoherent']=all(all(s=='yes' for s in p[k]) for k,_ in statuses(p))
    # Preserve all previous action marks; update only explicitly unknown ones.
    for i,a in enumerate(data['actions']):
        patch=by_id[i]['patch']
        for row in a.get('marked_coherence',[]):
            if row[1]=='unknown' and mask(row[0]) in patch:row[1]=patch[mask(row[0])]
    after=counts(data)
    require(after['records']==before['records'],'record count changed')
    require(after['coherenceHosts']>=before['coherenceHosts'],'host coverage regressed')
    for k in ('maximal','positive'):
        require(after[k+'Yes']>=before[k+'Yes'] and after[k+'No']>=before[k+'No'] and after[k+'Unknown']<=before[k+'Unknown'],'status regression')
        require(sum(before[k+s] for s in ('Yes','No','Unknown'))==sum(after[k+s] for s in ('Yes','No','Unknown')),'orbit count changed')
    return dict(before=before,after=after,changedProfileMarks=changes,auditedActionGroups=audited,totalActionGroups=len(candidates))

def emit(out,name,value):
    raw=(json.dumps(value,separators=(',',':'))+'\n').encode()
    packed=gzip.compress(raw,compresslevel=6,mtime=0)
    (out/name).write_bytes(packed)
    return dict(file=name,bytes=len(raw),packedBytes=len(packed),sha256=sha(raw))

def selftest():
    p=dict(id=0,action=0,hosts=2,maxima=['3','7'],maximal_statuses=['yes','unknown'],status='coherence-only',coherenceComplete=False,allPositiveCoherent=False)
    data=dict(order=4,actions=[dict(gs=[[0,1,2,3]])],profiles=[p])
    m=dict(profiles=1,actions=1,records=2,coherenceHosts=0,maximalYes=2,maximalNo=0,maximalUnknown=2,positiveYes=0,positiveNo=0,positiveUnknown=0,source_sha256='s',archive_manifest_sha256='a',payload={'sha256':'b'})
    r=dict(schema='eppa-residual-coherence-results-v1',order=4,lane=0,lanes=1,source_sha256='s',archive_manifest_sha256='a',base_payload_sha256='b',totalActions=1,actions=[dict(ids=[0],tests=1,resolved=1,weighted=2,results=[['7','no']])])
    import copy
    bad=copy.deepcopy(r);bad['actions'][0]['results']=[['3','no']]
    try:merge(copy.deepcopy(data),[bad],m)
    except ValueError:pass
    else:raise AssertionError('accepted known mark replacement')
    s=merge(data,[r],m)
    require(p['maximal_statuses']==['yes','no'] and p['coherenceComplete'] and s['after']['coherenceHosts']==2,'fixture merge failed')
    print('RESIDUAL_MERGE_FIXTURE_OK',flush=True)

def main():
    a=argparse.ArgumentParser();a.add_argument('--site',type=Path);a.add_argument('--results',type=Path);a.add_argument('--out',type=Path);a.add_argument('--test',action='store_true');q=a.parse_args()
    if q.test:selftest();return
    aux=read(q.site/'auxiliary/index.json');reg=read(q.site/'compact-catalogue/index.json')
    reports={}
    for f in q.results.rglob('order*-lane*.json'):
        r=read(f);reports.setdefault(r['order'],[]).append(r)
    expected={20,21,24,25,27,28,30,32,33,34,35,36,38,39,42,45}
    require(set(reports)==expected and sum(map(len,reports.values()))==27,'wrong recovered artifacts')
    q.out.mkdir(parents=True,exist_ok=False);summaries=[]
    for n in sorted(expected):
        o=next(x for x in aux['orders'] if x['order']==n);spec=reg['orders'][str(n)]
        require(spec['auxiliary']==o and o['source_sha256']==spec['source_sha256'] and o['records']==spec['records'],'wrong registry')
        m=o['shared_profiles'];require(m['source_sha256']==o['source_sha256'] and m['archive_manifest_sha256']==o['archive_manifest_sha256'],'wrong profile provenance')
        raw=gzip.decompress((q.site/'auxiliary'/f'order{n:02d}'/m['payload']['file']).read_bytes())
        require(sha(raw)==m['payload']['sha256'] and len(raw)==m['payload']['bytes'],'wrong compressed profile')
        data=json.loads(raw);del raw
        require(data['order']==n and data['source_sha256']==m['source_sha256'] and data['archive_manifest_sha256']==m['archive_manifest_sha256'],'payload provenance')
        summary=merge(data,reports[n],m)
        dest=q.out/f'order{n:02d}';dest.mkdir()
        new=dict(m)
        for k in ('coherenceHosts','maximalYes','maximalNo','maximalUnknown','positiveYes','positiveNo','positiveUnknown'):new[k]=summary['after'][k]
        new['coherenceComplete']=new['coherenceHosts']==new['records']
        new['payload']=emit(dest,'profiles.json.gz',data)
        projection={k:data[k] for k in ('schema','order','source_sha256','archive_manifest_sha256','semantic')}
        projection['actions']=[{k:x[k] for k in ('n','gs','mode')} for x in data['actions']]
        projection['profiles']=[{k:p[k] for k in ('id','action','maxima','maximal_statuses')} for p in data['profiles']]
        new['coherence_payload']=emit(dest,'coherence-statuses.json.gz',projection)
        # Existing locator and transport descriptors are copied verbatim.
        (dest/'manifest.json').write_text(json.dumps(new,indent=2)+'\n')
        summary.update(order=n,base_payload=m['payload']['sha256'],new_payload=new['payload']['sha256'])
        summaries.append(summary)
        print('RESIDUAL_MERGE',json.dumps(summary,separators=(',',':')),flush=True)
        del data,projection;gc.collect()
    (q.out/'report.json').write_text(json.dumps(summaries,indent=2)+'\n')
if __name__=='__main__':main()
