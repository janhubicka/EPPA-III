import itertools, subprocess, sys
import networkx as nx
binary=sys.argv[1]
for G in [nx.cycle_graph(6),nx.complete_graph(5),nx.path_graph(6),nx.complete_bipartite_graph(3,3),nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,2),(4,5)])]:
    n=len(G);code=nx.to_graph6_bytes(G,header=False).decode().strip()
    autos=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    expected=[min(sum(1<<g[v] for v in range(n) if S>>v&1) for g in autos) for S in range(1<<n)]
    p=subprocess.run([binary],input=''.join(f'{code} {S:x}\n' for S in range(1<<n)),text=True,capture_output=True,check=True)
    keys=p.stdout.splitlines();assert len(keys)==1<<n
    assert all((keys[i]==keys[j])==(expected[i]==expected[j]) for i,j in itertools.product(range(1<<n),repeat=2))
    # Repeat under a different labelling; canonical key must be unchanged.
    pmap={i:n-1-i for i in G};H=nx.relabel_nodes(G,pmap)
    H=nx.Graph();H.add_nodes_from(range(n));H.add_edges_from((pmap[u],pmap[v]) for u,v in G.edges)
    code2=nx.to_graph6_bytes(H,header=False).decode().strip()
    p=subprocess.run([binary],input=''.join(f'{code2} {sum(1<<pmap[v] for v in range(n) if S>>v&1):x}\n' for S in range(1<<n)),text=True,capture_output=True,check=True)
    assert p.stdout.splitlines()==keys
print('EXACT_COLOURED_SET_INDEX_VERIFIED')
