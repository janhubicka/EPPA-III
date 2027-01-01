#!/usr/bin/env python3
"""Install audited number tables only if the current ordinary and coherence sources match."""
import hashlib,json,shutil,sys
from pathlib import Path
site,audit=map(Path,sys.argv[1:])
read=lambda p:json.loads(p.read_text())
registry=read(site/'compact-catalogue/index.json')['orders']
ordinary=read(audit/'eppa-numbers-data.json');coherent=read(audit/'coherent-eppa-numbers-data.json')
assert coherent['schema']=='coherent-eppa-numbers-v2' and coherent['ordinarySource']==ordinary['sourcePagesCommit']
assert ordinary['publishedOrders']==sorted(map(int,registry))
for scan in ordinary['scannedOrders']+coherent['scannedOrders']:
    r=registry[str(scan['order'])]
    assert r['records']==scan['hosts'] and r['source_sha256']==scan['source_sha256']
    if 'profile_sha256' in scan:
        a=r.get('auxiliary',{})
        assert scan['profile_sha256']==a.get('shared_profiles',{}).get('payload',{}).get('sha256')
        cert=a.get('coherence_certificate')
        sha=hashlib.sha256(json.dumps(cert,ensure_ascii=False,separators=(',',':')).encode()).hexdigest() if cert else None
        assert scan['action_certificate_sha256']==sha
for name in ('eppa-numbers-data.json','coherent-eppa-numbers-data.json'):
    shutil.copyfile(audit/name,site/name)
for name in ('eppa-numbers.html','eppa-numbers.css','eppa-numbers.mjs','eppa-numbers-model.mjs','coherent-numbers-model.mjs'):
    shutil.copyfile(Path('webapp')/name,site/name)
assert sum(x.stat().st_size for x in site.rglob('*') if x.is_file())<800_000_000
