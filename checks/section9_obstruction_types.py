"""Verify that no subset of a maximal positive representative is isomorphic
to a minimal bad representative. Run with the output directory as argv[1].
Requires networkx; graph6 encodings are not assumed canonical.
"""
from pathlib import Path
from itertools import combinations
import networkx as nx
import sys
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
for kind in ['rook','clebsch','schlafli']:
    n=27 if kind=='schlafli' else 16
    pairs=list(combinations(range(6),2))
    def adj(i,j):
        if i==j:return False
        if kind=='rook':return i//4==j//4 or i%4==j%4
        if kind=='clebsch':return i^j in [1,2,4,8,15]
        if i<12 and j<12:return i//6==j//6 or i%6==j%6
        if i<12 or j<12:return min(i,j)%6 not in pairs[max(i,j)-12]
        return len(set(pairs[i-12])&set(pairs[j-12]))==1
    H=nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from((i,j) for i,j in combinations(range(n),2) if adj(i,j))
    lines=(base/f'eppa91_{kind}.txt').read_text().splitlines(); k=int(lines[0].split()[-1]); bad=[int(x.split()[0]) for x in lines[1:k+1]]; m=int(lines[k+1].split()[-1]); pos=[int(x.split()[0]) for x in lines[k+2:k+2+m]]
    vs=lambda mask:[i for i in range(n) if mask>>i&1]
    for b in bad:
        B=H.subgraph(vs(b)); ds=sorted(d for _,d in B.degree()); found=0; tested=0
        for s in pos:
            for T in combinations(vs(s), len(B)):
                tested+=1
                if sorted(sum(adj(x,y) for y in T) for x in T)!=ds:continue
                if nx.is_isomorphic(B,H.subgraph(T)):found+=1
        assert not found,(kind,b,found)
        print(kind,b,len(B),B.number_of_edges(),nx.to_graph6_bytes(nx.convert_node_labels_to_integers(B),header=False).decode().strip(), 'positive subsets checked:',tested, 'matching:',found)
