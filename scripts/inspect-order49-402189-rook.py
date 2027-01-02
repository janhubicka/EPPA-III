import json,gzip,zipfile,hashlib,collections,sys
z=zipfile.ZipFile(sys.argv[1])
g=json.loads(gzip.decompress(z.read('source-groups.jsonl.gz')))
s=g['rows'][0]['canonical']; assert len(s)==197 and ord(s[0])-63==49
bits=[(c>>i)&1 for c in [ord(x)-63 for x in s[1:]] for i in range(5,-1,-1)]
A=[set() for _ in range(49)];k=0
for j in range(1,49):
 for i in range(j):
  if bits[k]: A[i].add(j);A[j].add(i)
  k+=1
lines=set()
for v in range(49):
 rem=set(A[v]);cs=[]
 while rem:
  x=min(rem);c={x};q=[x];rem.remove(x)
  while q:
   for y in A[q.pop()]&rem:
    rem.remove(y);c.add(y);q.append(y)
  assert len(c)==6 and all(c-{u} <= A[u] for u in c)
  cs.append(frozenset(c|{v}))
 assert len(cs)==2
 lines.update(cs)
assert len(lines)==14
lines=sorted(lines,key=lambda c:tuple(sorted(c)))
assert all(sum(v in l for l in lines)==2 for v in range(49))
inter=lambda a,b:len(a&b)
parts=[{i for i in range(14) if i!=0 and not lines[i]&lines[0]}, {0}]
# identify bipartition from line intersection graph
parts=[{0},{i for i in range(14) if i!=0 and lines[i]&lines[0]}]
parts[0]|={i for i in range(14) if i!=0 and i not in parts[1]}
assert list(map(len,parts))==[7,7]
assert all(bool(lines[i]&lines[j])==( (i in parts[0]) != (j in parts[0]) ) for i in range(14) for j in range(i))
coords=[[[i for i in sorted(p) if v in lines[i]] for p in parts] for v in range(49)]
assert all(len(a)==len(b)==1 for a,b in coords)
coords=[(a[0],b[0]) for a,b in coords]
assert len(set(coords))==49
assert all((j in A[i])==(coords[i][0]==coords[j][0] or coords[i][1]==coords[j][1]) for i in range(49) for j in range(i))
out={'ordinal':g['ordinal'],'canonical_sha256':hashlib.sha256(s.encode()).hexdigest(),'recognized':'line graph of K7,7','lines':list(map(lambda x:sorted(x),lines)),'bipartition':list(map(sorted,parts)),'coordinates':coords,'verified_all_adjacencies':True,'complement_checked_by_transport':True}
print(json.dumps(out,separators=(',',':')))
