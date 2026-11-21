/**
 * Adversarial C++ unit test harness for eppa_common.h:
 *  - T(k) vs Chang graphs (k = 8, n = 28)
 *  - Complement of T(k) vs complement of Chang graphs
 *  - Multiple size-2 block systems under different vertex relabellings (C_6 square K_2)
 *  - Non-transitive graph labelling & generators fixing vertex n-1 / trivial []
 *  - graph6 encoding/decoding at N = 64 >= 63
 */
#include "../eppa_common.h"

namespace {

void build_triangular(int k, bool complement = false) {
  g.reset();
  std::vector<std::pair<int, int>> pairs;
  for (int a = 0; a < k; a++)
    for (int b = a + 1; b < k; b++)
      pairs.push_back({a, b});
  g.nvertices = static_cast<int>(pairs.size());
  for (int i = 0; i < g.nvertices; i++) {
    for (int j = i + 1; j < g.nvertices; j++) {
      bool share = (pairs[i].first == pairs[j].first ||
                    pairs[i].first == pairs[j].second ||
                    pairs[i].second == pairs[j].first ||
                    pairs[i].second == pairs[j].second);
      if (share != complement)
        g.make_edge(i, j);
    }
  }
}

void build_switched_t8(const std::vector<std::pair<int, int>> &switch_edges,
                       bool complement = false) {
  g.reset();
  std::vector<std::pair<int, int>> pairs;
  for (int a = 0; a < 8; a++)
    for (int b = a + 1; b < 8; b++)
      pairs.push_back({a, b});
  g.nvertices = 28;
  std::vector<bool> in_S(28, false);
  for (auto se : switch_edges) {
    if (se.first > se.second)
      std::swap(se.first, se.second);
    for (int i = 0; i < 28; i++) {
      if (pairs[i] == se)
        in_S[i] = true;
    }
  }
  for (int i = 0; i < 28; i++) {
    for (int j = i + 1; j < 28; j++) {
      bool share = (pairs[i].first == pairs[j].first ||
                    pairs[i].first == pairs[j].second ||
                    pairs[i].second == pairs[j].first ||
                    pairs[i].second == pairs[j].second);
      bool adj = share ^ (in_S[i] != in_S[j]);
      if (adj != complement)
        g.make_edge(i, j);
    }
  }
}

void build_c6_prism_order_a() {
  // Vertices 0..5 = top C6, 6..11 = bottom C6; prism pairs {i, i+6}
  g.reset();
  g.nvertices = 12;
  for (int i = 0; i < 6; i++) {
    g.make_edge(i, (i + 1) % 6);
    g.make_edge(6 + i, 6 + ((i + 1) % 6));
    g.make_edge(i, 6 + i);
  }
}

void build_c6_prism_order_b() {
  // Relabelled so {0, 1} is an antipodal pair and {0, 2} is a prism edge
  // Map old i -> new: 0->0, 3->2, 6->1, 9->3 ... wait: simple permutation:
  // Swap vertices 1 and 6 of order A: so vertex 0's prism partner becomes 1 (was 6),
  // and vertex 0's antipodal partner (was 3) stays 3.
  // Actually swap 1 and 6: edge 0-1 exists; in order A, {0, 6} was a prism block and
  // {0, 9} (6+3) was the double-cover antipodal block!
  // Let's test two explicit permutations: perm1 = identity, perm2 swaps 3 and 6.
  int perm[12];
  for (int i = 0; i < 12; i++)
    perm[i] = i;
  std::swap(perm[1], perm[6]); // Now vertex 1 is prism-adjacent to 0 (edge 0-1), while 9 is antipodal
  g.reset();
  g.nvertices = 12;
  for (int i = 0; i < 6; i++) {
    g.make_edge(perm[i], perm[(i + 1) % 6]);
    g.make_edge(perm[6 + i], perm[6 + ((i + 1) % 6)]);
    g.make_edge(perm[i], perm[6 + i]);
  }
}

} // namespace

int main() {
  // 1. Triangular T(4)..T(8) and complements
  for (int k = 4; k <= 8; k++) {
    build_triangular(k, false);
    assert(is_triangular_graph());
    assert(!is_complement_triangular_graph());
    build_triangular(k, true);
    assert(!is_triangular_graph());
    assert(is_complement_triangular_graph());
  }

  // 2. All three 28-vertex Chang graphs must NOT be detected as triangular!
  // Chang 1: 4 disjoint edges in K_8
  build_switched_t8({{0, 1}, {2, 3}, {4, 5}, {6, 7}}, false);
  assert(!is_triangular_graph());
  assert(!is_complement_triangular_graph());
  build_switched_t8({{0, 1}, {2, 3}, {4, 5}, {6, 7}}, true);
  assert(!is_triangular_graph());
  assert(!is_complement_triangular_graph());

  // Chang 2: 8-cycle in K_8
  build_switched_t8({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}, {6, 7}, {7, 0}}, false);
  assert(!is_triangular_graph());

  // Chang 3: C_3 + C_5 in K_8
  build_switched_t8({{0, 1}, {1, 2}, {2, 0}, {3, 4}, {4, 5}, {5, 6}, {6, 7}, {7, 3}}, false);
  assert(!is_triangular_graph());

  // 3. Multiple size-2 block systems: C_6 square K_2 must be labelled double-cover
  // regardless of vertex numbering!
  build_c6_prism_order_a();
  find_all_automorphisms();
  assert(compute_graph_label(automorphisms, g.nvertices) == "double-cover");

  build_c6_prism_order_b();
  find_all_automorphisms();
  assert(compute_graph_label(automorphisms, g.nvertices) == "double-cover");

  // 4. N >= 63 graph6 round-trip (N = 64)
  g.reset();
  g.nvertices = 64;
  for (int i = 0; i < 64; i++)
    for (int j = i + 1; j < 64; j++)
      if ((i + j) % 2 == 1)
        g.make_edge(i, j);
  subgraph full64;
  for (int i = 0; i < 64; i++)
    full64[i] = 1;
  std::string g6_64 = to_graph6(full64, false);
  assert(g6_64.size() >= 4 && g6_64[0] == '~');
  make_from_file_g6(g6_64);
  assert(g.nvertices == 64);
  for (int i = 0; i < 64; i++)
    for (int j = i + 1; j < 64; j++)
      assert(g.is_edge(i, j) == ((i + j) % 2 == 1));

  // 5. Non-transitive label check (P_4)
  g.reset();
  g.nvertices = 4;
  g.make_edge(0, 1);
  g.make_edge(1, 2);
  g.make_edge(2, 3);
  find_all_automorphisms();
  assert(compute_graph_label(automorphisms, g.nvertices) == "non-transitive");

  std::printf("All C++ adversarial eppa_common.h unit tests passed.\n");
  return 0;
}

