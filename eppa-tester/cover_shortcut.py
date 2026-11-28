"""Construct a half witness using the existing Case 3(b) classifier.

The certificate establishes existence, not exhaustion of all maximal EPPA
selections. Homogeneous clusters use the solver's separate exact fast path.
"""
import networkx as nx
import classify_eppa_witness as cew

def find_cover_certificate(H):
    if cew.equal_clique_parameters(H) or cew.equal_clique_parameters(nx.complement(H)):
        return None
    match = next(cew.iter_generalised_cover_matches(H),None)
    if match is None:
        return None
    S = sorted(match["model_to_host"][:match["s"]*match["t"]])
    # Explicit order: graph6 vertex i corresponds to S[i].
    B = nx.Graph()
    B.add_nodes_from(S)
    B.add_edges_from(H.subgraph(S).edges)
    return {"selected_vertices":S,"subgraph_graph6":cew.graph6(B),"cover":match}
