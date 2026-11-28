#ifndef EPPA_CLI_H
#define EPPA_CLI_H
#include "eppa_common.h"
#include "eppa_families.h"
#include <stdexcept>

#ifdef EPPA_WITH_NAUTY
std::vector<std::vector<int>> eppa_nauty_generators(
    int n, const std::vector<std::pair<int,int>>& edges);
#endif

struct Occupancy {
  long long numerator = 0, denominator = 1;
  void set(const std::string& value) {
    const auto slash = value.find('/');
    if (slash == std::string::npos || slash == 0 || slash + 1 == value.size())
      throw std::invalid_argument("threshold must be a fraction a/b");
    auto integer = [](const std::string& s) {
      if (s.empty() || s.size() > 9 ||
          s.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("invalid threshold integer");
      return std::stoll(s);
    };
    numerator = integer(value.substr(0, slash));
    denominator = integer(value.substr(slash + 1));
    if (numerator < 1 || denominator < numerator)
      throw std::invalid_argument("threshold must satisfy 0 < a/b <= 1");
  }
  int minimum() const {
    return std::max(1LL, (g.nvertices * numerator + denominator - 1) / denominator);
  }
};

inline subgraph all_vertices() {
  subgraph all;
  for (int i=0; i<g.nvertices; ++i) all.set(i);
  return all;
}

inline bool host_connected(bool complement = false) {
  if (!g.nvertices) return false;
  subgraph seen;
  std::vector<int> todo{0};
  seen.set(0);
  for (size_t i=0; i<todo.size(); ++i)
    for (int v=0; v<g.nvertices; ++v)
      if (!seen[v] && v != todo[i] && g.is_edge(todo[i],v) != complement) {
        seen.set(v);
        todo.push_back(v);
      }
  return seen.count() == static_cast<size_t>(g.nvertices);
}

// Disjoint union of equally sized cliques (or its complement).
// These graphs are homogeneous: partial maps permute occupied components,
// then extend arbitrarily to permutations of components and their vertices.
inline bool homogeneous_cluster(bool complement) {
  if (!g.nvertices) return false;
  subgraph seen;
  int size = 0;
  for (int u=0; u<g.nvertices; ++u) {
    if (seen[u]) continue;
    subgraph c;
    c.set(u);
    for (int v=0; v<g.nvertices; ++v)
      if (u != v && g.is_edge(u,v) != complement) c.set(v);
    if ((c & seen).any() || (size && c.count() != static_cast<size_t>(size))) return false;
    size = static_cast<int>(c.count());
    for (int v=0; v<g.nvertices; ++v) if (c[v])
      for (int w=0; w<g.nvertices; ++w) if (w != v)
        if ((g.is_edge(v,w) != complement) != c[w]) return false;
    seen |= c;
  }
  return true;
}

inline std::string init_solver_group(const char* supplied) {
  if (supplied) {
    read_generators(supplied);
    return "supplied-generators";
  }
#ifdef EPPA_WITH_NAUTY
  std::vector<std::pair<int,int>> edges;
  for (int i=0; i<g.nvertices; ++i)
    for (int j=i+1; j<g.nvertices; ++j)
      if (g.is_edge(i,j)) edges.emplace_back(i,j);
  generators.clear();
  automorphisms.clear();
  for (const auto& perm : eppa_nauty_generators(g.nvertices, edges)) {
    vertex_map m;
    for (int i=0; i<g.nvertices; ++i) {
      int v=perm.at(i);
      if (v<0 || v>=g.nvertices || m.used[v] || !m.can_extend(i,v))
        throw std::runtime_error("nauty returned invalid automorphism");
      m.add(i,v);
    }
    generators.push_back(m);
  }
  return "nauty";
#else
  find_all_automorphisms();
  return "enumerated-automorphisms";
#endif
}

// graph6 strings contain printable ASCII only; std::quoted escapes backslashes.
// The selection preserves the actual labelled embedding, not merely its type.
inline void write_witness_json(const std::string& path, const Occupancy& threshold,
    const std::string& status, const std::string& method, const std::string& backend,
    const std::vector<subgraph>& maximal) {
  if (path.empty()) return;
  std::ofstream out(path);
  if (!out) throw std::runtime_error("cannot open JSON output: " + path);
  out << "{\n  \"schema\": \"eppa-witnesses-v1\",\n"
      << "  \"host_graph6\": " << std::quoted(to_graph6(all_vertices(),false))
      << ",\n  \"threshold\": {\"numerator\": " << threshold.numerator
      << ", \"denominator\": " << threshold.denominator
      << ", \"minimum_vertices\": " << threshold.minimum() << "},\n"
      << "  \"status\": " << std::quoted(status)
      << ",\n  \"method\": " << std::quoted(method)
      << ",\n  \"automorphism_backend\": " << std::quoted(backend)
      << ",\n  \"witnesses\": [";
  bool first = true;
  for (const auto& S : maximal) {
    if (S.count() < static_cast<size_t>(threshold.minimum())) continue;
    if (!first) out << ",";
    first = false;
    out << "\n    {\"selected_vertices\": [";
    bool first_vertex = true;
    for (int i=0; i<g.nvertices; ++i) if (S[i]) {
      if (!first_vertex) out << ", ";
      first_vertex = false;
      out << i;
    }
    out << "], \"subgraph_graph6\": " << std::quoted(to_graph6(S,false)) << "}";
  }
  out << "\n  ]\n}\n";
  out.close();
  if (!out) throw std::runtime_error("failed writing JSON: " + path);
}
#endif
