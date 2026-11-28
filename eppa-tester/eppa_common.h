#pragma once

/**
 * @file eppa_common.h
 * @brief Shared graph data structures, symmetry/group algorithms, EPPA helpers,
 *        and SVG/graph6/metadata output routines for the EPPA-III C++ solvers.
 *
 * This header is the single source of truth shared by both solvers:
 *  - eppa.cpp             : Inductive BFS solver over Aut(G)-orbits of subsets.
 *  - eppa_transversal.cpp : CEGAR solver over minimal obstruction hypergraphs.
 *
 * Design notes:
 *  - Pure ISO C++17 with no external C++ libraries (Boost-free).
 *  - Supports simple undirected graphs up to max_vertices = 128 vertices.
 *  - Preserves exact candidate ordering, scoring heuristics, and output file
 *    naming (<base>_subgraph_NNN_vMMM.{svg,txt}) used to generate the paper
 *    figures and machine-readable certificates.
 */

#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <getopt.h>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
#include <stdexcept>
#include <iterator>
#include <limits>

/// Maximum number of vertices supported by fixed-size bitsets and adjacency matrices.
inline constexpr int max_vertices = 128;

// Essential safety checks must survive NDEBUG. Expensive internal
// cross-checks are opt-in, and their predicates are not evaluated otherwise.
[[noreturn]] inline void eppa_invariant_failure(const char *expr,
                                                 const char *file,int line) {
  std::fprintf(stderr,"EPPA invariant failure: %s at %s:%d\n",expr,file,line);
  std::abort();
}
#define EPPA_REQUIRE(expr) do { if (!(expr)) eppa_invariant_failure(#expr,__FILE__,__LINE__); } while(false)
#ifdef EPPA_SANITY
#define EPPA_CHECK(expr) EPPA_REQUIRE(expr)
#else
#define EPPA_CHECK(expr) do {} while(false)
#endif

inline constexpr double max_layout_coordinate = 1e12;
inline bool valid_coordinate(double x) {
  return std::isfinite(x) && std::abs(x)<=max_layout_coordinate;
}

// Strict scanner for the two historic bracketed formats. Never silently
// ignore punctuation, a failed conversion, or a partially consumed file.
class InputCursor {
  const std::string &s;
  size_t pos=0;
public:
  explicit InputCursor(const std::string &input):s(input) {}
  void space() {
    while(pos<s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
  }
  bool take(char c) { space(); if(pos<s.size()&&s[pos]==c){++pos;return true;} return false; }
  void expect(char c) {
    if(!take(c)) throw std::runtime_error(std::string("expected '")+c+"' at byte "+std::to_string(pos));
  }
  int vertex() {
    space();
    if(pos==s.size()||s[pos]<'0'||s[pos]>'9')
      throw std::runtime_error("expected nonnegative vertex index at byte "+std::to_string(pos));
    int v=0;
    while(pos<s.size()&&s[pos]>='0'&&s[pos]<='9') {
      v=10*v+(s[pos++]-'0');
      if(v>=max_vertices) throw std::runtime_error("vertex index exceeds supported range");
    }
    return v;
  }
  void finish() { space(); if(pos!=s.size()) throw std::runtime_error("unexpected trailing input at byte "+std::to_string(pos)); }
};
inline std::string read_input_file(const std::string &filename) {
  std::ifstream f(filename);
  if(!f) throw std::runtime_error("cannot open "+filename);
  std::string s((std::istreambuf_iterator<char>(f)),{});
  if(f.bad()) throw std::runtime_error("cannot read "+filename);
  return s;
}


/// Fixed-capacity stack-allocated vector (replaces boost::container::static_vector).
template <typename T, std::size_t Capacity>
class FixedVector {
public:
  using iterator = T *;
  using const_iterator = const T *;

  void push_back(const T &val) {
    EPPA_REQUIRE(count_ < Capacity);
    data_[count_++] = val;
  }

  void pop_back() {
    EPPA_REQUIRE(count_ > 0);
    --count_;
  }

  bool empty() const { return count_ == 0; }
  std::size_t size() const { return count_; }
  const T &back() const {
    EPPA_REQUIRE(count_ > 0);
    return data_[count_ - 1];
  }

  T &operator[](std::size_t idx) { EPPA_CHECK(idx<count_); return data_[idx]; }
  const T &operator[](std::size_t idx) const { EPPA_CHECK(idx<count_); return data_[idx]; }

  iterator begin() { return data_.data(); }
  iterator end() { return data_.data() + count_; }
  const_iterator begin() const { return data_.data(); }
  const_iterator end() const { return data_.data() + count_; }

private:
  std::array<T, Capacity> data_{};
  std::size_t count_ = 0;
};

/// Search pruning toggles (kept as named constants for transparency/auditing).
inline constexpr bool optimization_found = true;
inline constexpr bool optimization_found2 = true;
inline constexpr bool optimization_failed = true;
inline constexpr bool optimization_found_in_candidates = true;
inline constexpr bool optimization_willextend = true;
inline constexpr bool optimization_willextend2 = false;

/// Set to false via -n/--no-blocks to omit block-system overlays in SVG output.
inline bool show_blocks = true;

/// 2D Euclidean vertex coordinate for layout scoring and SVG rendering.
struct Point {
  double x = 0.0;
  double y = 0.0;
};

/// Simple undirected graph on {0, ..., nvertices - 1} with optional 2D layout.
class graph {
public:
  int nvertices = 0;
  std::vector<Point> coords;
  std::vector<double> goodness;
  bool has_coords = false;

  void reset() {
    nvertices = 0;
    coords.clear();
    goodness.clear();
    has_coords = false;
    edges_.fill(0);
    adjacency_.fill(0);
  }

  /// Adds undirected edge {v1, v2}; rejects out-of-range indices and self-loops.
  void make_edge(int v1, int v2) {
    if (v1 < 0 || v1 >= max_vertices || v2 < 0 || v2 >= max_vertices) {
      std::fprintf(stderr,
                   "Error: vertex index (%d, %d) out of bounds [0, %d)\n",
                   v1, v2, max_vertices);
      std::exit(1);
    }
    if (v1 == v2) {
      std::fprintf(stderr, "Error: self-loop on vertex %d is not allowed\n", v1);
      std::exit(1);
    }
    edges_[v1 * max_vertices + v2] = 1;
    edges_[v2 * max_vertices + v1] = 1;
    if (v1 < 64 && v2 < 64) {
      adjacency_[v1] |= uint64_t{1} << v2;
      adjacency_[v2] |= uint64_t{1} << v1;
    }
  }

  bool is_edge(int v1, int v2) const {
    EPPA_CHECK(v1>=0 && v1<max_vertices && v2>=0 && v2<max_vertices);
    return edges_[v1 * max_vertices + v2] != 0;
  }

  // The compact adjacency cache is used only for hosts of order <= 64.
  uint64_t adjacency64(int v) const {
    EPPA_CHECK(v >= 0 && v < 64);
    return adjacency_[v];
  }

private:
  std::array<uint64_t,64> adjacency_{};
  std::array<unsigned char, max_vertices * max_vertices> edges_{};
};

inline graph g;
using subgraph = std::bitset<max_vertices>;

/// Standard zero-allocation hash for std::bitset<max_vertices>.
struct SubgraphHash {
  std::size_t operator()(const subgraph &sg) const noexcept {
    return std::hash<subgraph>{}(sg);
  }
};

inline void report_subgraph(const subgraph &s, const char *str) {
  std::fprintf(stderr, "subgraph %s", str);
  for (int i = 0; i < g.nvertices; i++)
    if (s[i])
      std::fprintf(stderr, " %i", i);
  std::fprintf(stderr, "\n");
}

/**
 * @brief Partial or complete vertex injection/automorphism with O(1) lookup.
 *
 * Maintains both insertion-ordered pairs (for backtracking stack pop()) and an
 * O(1) lookup table image_of_[source] -> target (-1 if unmapped).
 */
class vertex_map {
public:
  FixedVector<std::pair<int, int>, max_vertices> mapping;
  std::bitset<max_vertices> used;   ///< Target vertices currently in image
  std::bitset<max_vertices> mapped; ///< Source vertices currently in domain

  vertex_map() { image_of_.fill(-1); }

  void add(int source, int target) {
    EPPA_CHECK(source >= 0 && source < g.nvertices);
    EPPA_CHECK(target >= 0 && target < g.nvertices);
    EPPA_CHECK(!mapped[source] && !used[target]);
    mapping.push_back({source, target});
    used[target] = 1;
    mapped[source] = 1;
    image_of_[source] = target;
  }

  void pop() {
    EPPA_REQUIRE(!mapping.empty());
    {
      auto last = mapping.back();
      mapping.pop_back();
      used[last.second] = 0;
      mapped[last.first] = 0;
      image_of_[last.first] = -1;
    }
  }

  /// Returns true iff mapping source -> target preserves all edges to already-mapped vertices.
  bool can_extend(int v1, int v2) const {
    for (const auto &e : mapping) {
      if (g.is_edge(e.first, v1) != g.is_edge(e.second, v2))
        return false;
    }
    return true;
  }

  /// Returns mapped image of v in O(1), or -1 if v is not in the domain.
  int image(int v) const {
    EPPA_CHECK(v >= 0 && v < max_vertices);
    return image_of_[v];
  }

  std::size_t size() const { return mapping.size(); }
  auto begin() const { return mapping.begin(); }
  auto end() const { return mapping.end(); }

  void report() const {
    for (auto e : mapping)
      std::fprintf(stderr, "%i -> %i\n", e.first, e.second);
    std::fprintf(stderr, "\n");
  }

private:
  std::array<int, max_vertices> image_of_{};
};

/// Populated when no generators file is passed (full Aut(G) enumeration).
inline std::vector<vertex_map> automorphisms;

/// Populated when a generators file is passed (e.g., from get_gens.py / Bliss).
inline std::vector<vertex_map> generators;

// ============================================================================
// Input Graph Parsers (gap, new coordinate-aware format, graph6)
// ============================================================================

/// Reads an edge-list file in GAP pair-list format: [(0,1), (1,2), ...].
inline void make_from_file_gap(const std::string &filename) {
  g.reset();
  const std::string input=read_input_file(filename);
  InputCursor p(input);
  p.expect('[');
  int max_v=-1;
  if(!p.take(']')) {
    do {
      p.expect('(');
      int u=p.vertex();p.expect(',');int v=p.vertex();p.expect(')');
      g.make_edge(u,v);max_v=std::max({max_v,u,v});
    } while(p.take(','));
    p.expect(']');
  }
  // GAP statements may have one terminal semicolon.
  p.take(';');p.finish();
  g.nvertices=max_v+1;
  std::fprintf(stderr,"Constructed graph from %s with %d vertices\n",
               filename.c_str(),g.nvertices);
}

/**
 * @brief Reads the coordinate-aware EPPA text format:
 *        `<x> <y> [goodness] [v1 v2 ...]`
 *
 * One line per vertex (0-indexed). Optional `goodness` defaults to 1.0.
 */
inline void make_from_file_new(const std::string &filename) {
  g.reset();
  std::ifstream inFile(filename);
  if(!inFile) throw std::runtime_error("cannot open "+filename);
  std::string line;
  int v_idx=0, max_neighbor=-1, line_number=0;
  while(std::getline(inFile,line)) {
    ++line_number;
    if(line.find_first_not_of(" \t\r\n")==std::string::npos) continue;
    try {
      if(v_idx>=max_vertices) throw std::runtime_error("too many vertices");
      const auto bracket=line.find('[');
      if(bracket==std::string::npos) throw std::runtime_error("missing neighbor list");
      std::istringstream layout(line.substr(0,bracket));
      double x,y,goodness=1.0;
      if(!(layout>>x>>y)||!valid_coordinate(x)||!valid_coordinate(y))
        throw std::runtime_error("invalid or out-of-range coordinates");
      layout>>std::ws;
      if(!layout.eof()) {
        if(!(layout>>goodness)||!std::isfinite(goodness)||goodness<=0)
          throw std::runtime_error("invalid goodness weight");
        layout>>std::ws;
        if(!layout.eof()) throw std::runtime_error("unexpected layout field");
      }
      g.coords.push_back({x,y});g.goodness.push_back(goodness);
      const std::string neighbors=line.substr(bracket);
      InputCursor p(neighbors);p.expect('[');
      while(!p.take(']')) {
        const int v=p.vertex();
        g.make_edge(v_idx,v);max_neighbor=std::max(max_neighbor,v);
      }
      p.finish();
      ++v_idx;
    } catch(const std::exception &e) {
      throw std::runtime_error(filename+":"+std::to_string(line_number)+": "+e.what());
    }
  }
  if(inFile.bad()) throw std::runtime_error("error reading "+filename);
  g.nvertices=v_idx;
  if(max_neighbor>=v_idx) throw std::runtime_error("neighbor index outside declared vertex rows");
  g.has_coords=true;
  std::fprintf(stderr,"Constructed graph from %s with %d vertices and coordinates\n",
               filename.c_str(),g.nvertices);
}

/**
 * @brief Reads a graph in graph6 format (either from a file or a raw g6 string)
 *        and assigns a uniform circular 2D layout.
 */
inline void make_from_file_g6(const std::string &input_or_file) {
  g.reset();
  std::string g6;

  auto looks_like_path = [](const std::string &s) {
    return s.find('/') != std::string::npos ||
           (s.size() >= 3 && s.substr(s.size() - 3) == ".g6") ||
           (s.size() >= 4 && s.substr(s.size() - 4) == ".txt");
  };

  std::ifstream inFile(input_or_file);
  if (inFile.good()) {
    std::string line;
    while (std::getline(inFile, line)) {
      while (!line.empty() &&
             std::isspace(static_cast<unsigned char>(line.back())))
        line.pop_back();
      std::size_t first = 0;
      while (first < line.size() &&
             std::isspace(static_cast<unsigned char>(line[first])))
        first++;
      if (first < line.size()) {
        std::string value=line.substr(first);
        if(value==">>graph6<<" && g6.empty()) continue;
        if(!g6.empty()) throw std::runtime_error("expected exactly one graph6 record");
        g6=std::move(value);
      }
    }
    if (inFile.bad()) throw std::runtime_error("graph6 read failed");
    if (g6.empty()) {
      std::fprintf(stderr, "Error: Empty graph6 file %s\n",
                   input_or_file.c_str());
      std::exit(1);
    }
  } else if (looks_like_path(input_or_file)) {
    std::fprintf(stderr, "Error: Could not open file %s\n",
                 input_or_file.c_str());
    std::exit(1);
  } else {
    g6 = input_or_file;
  }

  if (g6.rfind(">>graph6<<", 0) == 0) {
    g6 = g6.substr(10);
  }
  if (g6.empty() || g6[0] == ':') {
    std::fprintf(stderr, "Error: Invalid or unsupported (sparse6) graph6 input\n");
    std::exit(1);
  }

  std::size_t pos = 0;
  int n = 0;
  int b0 = static_cast<unsigned char>(g6[pos]) - 63;
  if (b0 < 63) {
    n = b0;
    pos = 1;
  } else if (b0 == 63) {
    if (g6.size() < 4) {
      std::fprintf(stderr, "Error: Truncated graph6 header\n");
      std::exit(1);
    }
    int b1 = static_cast<unsigned char>(g6[1]) - 63;
    int b2 = static_cast<unsigned char>(g6[2]) - 63;
    int b3 = static_cast<unsigned char>(g6[3]) - 63;
    if (b1 < 0 || b1 >= 63 || b2 < 0 || b2 > 63 || b3 < 0 || b3 > 63) {
      std::fprintf(stderr, "Error: Invalid extended graph6 header\n");
      std::exit(1);
    }
    n = (b1 << 12) | (b2 << 6) | b3;
    if(n<63) throw std::runtime_error("noncanonical extended graph6 header");
    pos = 4;
  } else {
    std::fprintf(stderr, "Error: Invalid graph6 header byte\n");
    std::exit(1);
  }

  if (n < 0 || n > max_vertices) {
    std::fprintf(stderr, "Error: graph6 vertex count %d out of bounds [0, %d]\n",
                 n, max_vertices);
    std::exit(1);
  }

  const std::size_t need_bits = static_cast<std::size_t>(n) * (n - 1) / 2;
  const std::size_t need_chars = (need_bits + 5) / 6;
  if (g6.size() - pos != need_chars)
    throw std::runtime_error("incorrect graph6 payload length");
  for(size_t i=pos;i<g6.size();++i) {
    unsigned c=static_cast<unsigned char>(g6[i]);
    if(c<63||c>126) throw std::runtime_error("invalid graph6 character");
  }
  if(need_bits%6 && ((static_cast<unsigned char>(g6.back())-63)&((1U<<(6-need_bits%6))-1U)))
    throw std::runtime_error("nonzero graph6 padding bits");

  g.nvertices = n;
  const double pi = std::acos(-1.0);
  for (int i = 0; i < n; i++) {
    double angle = -pi / 2.0 + 2.0 * pi * i / std::max(1, n);
    g.coords.push_back({100.0 + 50.0 * std::cos(angle),
                        100.0 + 50.0 * std::sin(angle)});
    g.goodness.push_back(1.0);
  }
  g.has_coords = true;

  std::size_t bit_idx = 0;
  for (int j = 1; j < n; j++) {
    for (int i = 0; i < j; i++) {
      std::size_t char_idx = pos + (bit_idx / 6);
      int val = static_cast<unsigned char>(g6[char_idx]) - 63;
      if (val < 0 || val > 63) {
        std::fprintf(stderr, "Error: Invalid graph6 character in payload\n");
        std::exit(1);
      }
      int shift = 5 - static_cast<int>(bit_idx % 6);
      if ((val >> shift) & 1) {
        g.make_edge(i, j);
      }
      bit_idx++;
    }
  }

  std::fprintf(stderr,
               "Constructed graph from graph6 (%s) with %d vertices\n",
               input_or_file.c_str(), g.nvertices);
}

// ============================================================================
// Automorphism Search, Extension Checking, and Orbit Expansion
// ============================================================================

inline bool extends_to_automorphism_rec(vertex_map &m, int next_vertex) {
  while (next_vertex < g.nvertices && m.mapped[next_vertex]) {
    next_vertex++;
  }
  if (next_vertex == g.nvertices) {
    return true;
  }

  for (int target = 0; target < g.nvertices; target++) {
    if (m.used[target])
      continue;
    if (m.can_extend(next_vertex, target)) {
      m.add(next_vertex, target);
      if (extends_to_automorphism_rec(m, next_vertex + 1)) {
        m.pop();
        return true;
      }
      m.pop();
    }
  }
  return false;
}

/// Returns true iff partial_map extends to an automorphism of the full graph g.
// Each domain consists of the currently unused images compatible with
// every assigned source-image pair. Branch on the smallest domain and
// refine all remaining domains using one adjacency mask intersection.
// Only entries indexed by 'left' are read. This is exhaustive search,
// not a relaxation or an assumption about the automorphism group.
#ifdef EPPA_PROFILE_SEARCH
inline uint64_t profile_extension_calls=0, profile_domain_nodes=0,
                profile_domain_overfull=0;
inline void profile_extension_snapshot() {
  std::fprintf(stderr,"EPPA_EXTENSION_PROFILE {\"extension_calls\":%llu,\"domain_nodes\":%llu,\"overfull_rejections\":%llu}\n",
    static_cast<unsigned long long>(profile_extension_calls),
    static_cast<unsigned long long>(profile_domain_nodes),
    static_cast<unsigned long long>(profile_domain_overfull));
}
#endif

inline bool extend_domains64(uint64_t left, uint64_t available,
                             const uint64_t *domains) {
  EPPA_CHECK(__builtin_popcountll(left)==__builtin_popcountll(available));
#ifdef EPPA_PROFILE_SEARCH
  if ((++profile_domain_nodes & ((uint64_t{1}<<20)-1))==0)
    profile_extension_snapshot();
#endif
  if (!left) return true;
#ifdef EPPA_EXPERIMENTAL_BALANCED_DOMAINS
  // These are exact adjacency-pattern domains. They are either equal
  // or disjoint: each assigned source/image pair determines a bit of
  // the pattern. Refining by another assigned pair preserves this.
  // If k sources have the same domain of size < k, no injection exists.
  // Use its least target to identify the class, without an extra search.
  uint64_t seen_classes=0;
  unsigned char capacity_left[64];
#endif
  int best = -1, minimum = 65;
  uint64_t choices = 0;
  for (uint64_t bits = left; bits; bits &= bits - 1) {
    const int u = __builtin_ctzll(bits);
    const uint64_t C = domains[u] & available;
    const int count = __builtin_popcountll(C);
    if (!count) return false;
#ifdef EPPA_EXPERIMENTAL_BALANCED_DOMAINS
    const int representative=__builtin_ctzll(C);
    const uint64_t key=uint64_t{1}<<representative;
    if (!(seen_classes&key)) {
      seen_classes|=key;
      capacity_left[representative]=static_cast<unsigned char>(count-1);
    } else {
      if (!capacity_left[representative]) {
#ifdef EPPA_PROFILE_SEARCH
        ++profile_domain_overfull;
#endif
        return false;
      }
      --capacity_left[representative];
    }
#endif
    if (count < minimum) {
      minimum = count;
      best = u;
      choices = C;
    }
  }
  // The last source has a nonempty domain, and exactly one image remains.
  left &= ~(uint64_t{1} << best);
  if (!left) { EPPA_CHECK(__builtin_popcountll(available)==1); return true; }
  const uint64_t neighbors = g.adjacency64(best);
  for (; choices; choices &= choices - 1) {
    const int v = __builtin_ctzll(choices);
    const uint64_t rest = available & ~(uint64_t{1} << v);
    const uint64_t adj = g.adjacency64(v);
    uint64_t next[64];
    bool ok = true;
    for (uint64_t bits = left; bits; bits &= bits - 1) {
      const int u = __builtin_ctzll(bits);
      next[u] = domains[u] & rest & (((neighbors >> u) & 1) ? adj : ~adj);
      if (!next[u]) {
        ok = false;
        break;
      }
    }
    if (ok && extend_domains64(left, rest, next)) return true;
  }
  return false;
}

#ifdef EPPA_SANITY
inline void validate_partial_map(const vertex_map &p) {
  subgraph dom,img;
  for(const auto &e:p.mapping) {
    EPPA_REQUIRE(e.first>=0&&e.first<g.nvertices&&e.second>=0&&e.second<g.nvertices);
    EPPA_REQUIRE(!dom[e.first]&&!img[e.second]);
    dom.set(e.first);img.set(e.second);
    EPPA_REQUIRE(p.image(e.first)==e.second);
    for(const auto &f:p.mapping)
      EPPA_REQUIRE(g.is_edge(e.first,f.first)==g.is_edge(e.second,f.second));
  }
  EPPA_REQUIRE(dom==p.mapped&&img==p.used);
  for(int i=0;i<g.nvertices;++i)if(!dom[i])EPPA_REQUIRE(p.image(i)==-1);
}
#endif

inline bool extension_decision(const vertex_map &partial_map) {
#ifdef EPPA_PROFILE_SEARCH
  ++profile_extension_calls;
#endif
#ifndef EPPA_LEGACY_EXTENSION
  if (g.nvertices <= 64) {
    const uint64_t full = g.nvertices == 64 ? ~uint64_t{0}
        : (uint64_t{1} << g.nvertices) - 1;
    const uint64_t left = full & ~partial_map.mapped.to_ullong();
    const uint64_t available = full & ~partial_map.used.to_ullong();
    if (!left) return true;
    uint64_t domains[64];
    for (uint64_t bits = left; bits; bits &= bits - 1) {
      const int u = __builtin_ctzll(bits);
      uint64_t C = available;
      const uint64_t adj = g.adjacency64(u);
      for (const auto &e : partial_map.mapping)
        C &= ((adj >> e.first) & 1) ? g.adjacency64(e.second)
                                   : ~g.adjacency64(e.second);
      if (!C) return false;
      domains[u] = C;
    }
    return extend_domains64(left, available, domains);
  }
#endif
  vertex_map current_map = partial_map;
  return extends_to_automorphism_rec(current_map, 0);
}

inline bool extends_to_automorphism(const vertex_map &partial_map) {
#ifdef EPPA_SANITY
  validate_partial_map(partial_map);
#endif
  bool answer=extension_decision(partial_map);
#ifdef EPPA_SANITY
  if(g.nvertices<=10) {
    vertex_map reference=partial_map;
    EPPA_REQUIRE(answer==extends_to_automorphism_rec(reference,0));
  }
#endif
  return answer;
}

inline void find_automorphisms_rec(vertex_map &m,
                                   std::vector<vertex_map> &results,
                                   int next_vertex) {
  if (next_vertex == g.nvertices) {
    results.push_back(m);
    return;
  }
  for (int target = 0; target < g.nvertices; target++) {
    if (m.used[target])
      continue;
    if (m.can_extend(next_vertex, target)) {
      m.add(next_vertex, target);
      find_automorphisms_rec(m, results, next_vertex + 1);
      m.pop();
    }
  }
}

/// Enumerates all automorphisms of g via backtracking (used if no generator file is given).
inline void find_all_automorphisms() {
  automorphisms.clear();
  vertex_map current_map;
  find_automorphisms_rec(current_map, automorphisms, 0);
}

/// Applies automorphism/generator aut to subset sg.
inline subgraph apply_automorphism(const subgraph &sg, const vertex_map &aut) {
  subgraph result;
  for (const auto &p : aut.mapping) {
    if (sg[p.first]) {
      result[p.second] = 1;
    }
  }
  return result;
}

/**
 * @brief Computes the full Aut(G)-orbit of subgraph sg.
 *
 * Uses the precomputed full group `automorphisms` when available, or BFS
 * closure under `generators` otherwise.
 */
inline std::vector<subgraph> expand_orbit(const subgraph &sg) {
  std::vector<subgraph> orbit;
  std::unordered_set<subgraph, SubgraphHash> seen;
  orbit.push_back(sg);
  seen.insert(sg);

  if (!automorphisms.empty()) {
    for (const auto &aut : automorphisms) {
      subgraph image = apply_automorphism(sg, aut);
      if (seen.insert(image).second) {
        orbit.push_back(image);
      }
    }
  } else {
    for (std::size_t i = 0; i < orbit.size(); i++) {
      for (const auto &gen : generators) {
        subgraph image = apply_automorphism(orbit[i], gen);
        if (seen.insert(image).second) {
          orbit.push_back(image);
        }
      }
    }
  }
  return orbit;
}

/// Returns true iff sg1 and sg2 lie in the same Aut(G)-orbit.
inline bool in_same_orbit(const subgraph &sg1, const subgraph &sg2) {
  if (sg1 == sg2)
    return true;
  if (sg1.count() != sg2.count())
    return false;
  if (!automorphisms.empty()) {
    for (const auto &aut : automorphisms) {
      if (apply_automorphism(sg1, aut) == sg2)
        return true;
    }
    return false;
  }
  std::vector<subgraph> orbit = {sg1};
  std::unordered_set<subgraph, SubgraphHash> seen = {sg1};
  for (std::size_t i = 0; i < orbit.size(); i++) {
    for (const auto &gen : generators) {
      subgraph img = apply_automorphism(orbit[i], gen);
      if (img == sg2)
        return true;
      if (seen.insert(img).second)
        orbit.push_back(img);
    }
  }
  return false;
}

/// Filters `candidates` to those inclusion-maximal up to Aut(G)-isomorphism.
inline std::vector<subgraph>
filter_maximal_up_to_automorphism(const std::vector<subgraph> &unique_maximal) {
  std::vector<subgraph> true_unique_maximal;
  for (const auto &sg : unique_maximal) {
    bool is_maximal = true;
    for (const auto &other : unique_maximal) {
      if (sg == other || sg.count() >= other.count())
        continue;

      bool found_proper_subset = false;
      if (!automorphisms.empty()) {
        for (const auto &aut : automorphisms) {
          subgraph image = apply_automorphism(sg, aut);
          if ((image & other) == image) {
            found_proper_subset = true;
            break;
          }
        }
      } else {
        std::vector<subgraph> orbit = {sg};
        std::unordered_set<subgraph, SubgraphHash> seen = {sg};
        for (std::size_t i = 0; i < orbit.size(); i++) {
          if ((orbit[i] & other) == orbit[i]) {
            found_proper_subset = true;
            break;
          }
          for (const auto &gen : generators) {
            subgraph image = apply_automorphism(orbit[i], gen);
            if (seen.insert(image).second) {
              orbit.push_back(image);
            }
          }
        }
      }
      if (found_proper_subset) {
        is_maximal = false;
        break;
      }
    }
    if (is_maximal) {
      true_unique_maximal.push_back(sg);
    }
  }
  return true_unique_maximal;
}

/// Recursively enumerates all induced embeddings of F into outer_g.
inline void find_isomorphic_embeddings_rec(
    int f_vertex_idx, const std::vector<int> &F_verts,
    std::vector<int> &current_mapping, std::bitset<max_vertices> &used,
    std::unordered_set<subgraph, SubgraphHash> &embeddings,
    const graph &outer_g) {
  if (f_vertex_idx == static_cast<int>(F_verts.size())) {
    subgraph img;
    for (int v : current_mapping)
      img[v] = 1;
    embeddings.insert(img);
    return;
  }

  int u = F_verts[f_vertex_idx];
  for (int v = 0; v < outer_g.nvertices; v++) {
    if (used[v])
      continue;
    bool ok = true;
    for (int i = 0; i < f_vertex_idx; i++) {
      if (outer_g.is_edge(u, F_verts[i]) !=
          outer_g.is_edge(v, current_mapping[i])) {
        ok = false;
        break;
      }
    }
    if (ok) {
      used[v] = 1;
      current_mapping.push_back(v);
      find_isomorphic_embeddings_rec(f_vertex_idx + 1, F_verts, current_mapping,
                                     used, embeddings, outer_g);
      current_mapping.pop_back();
      used[v] = 0;
    }
  }
}

inline std::unordered_set<subgraph, SubgraphHash>
find_isomorphic_embeddings(const subgraph &F, const graph &outer_g) {
  std::vector<int> F_verts;
  for (int i = 0; i < outer_g.nvertices; i++) {
    if (F[i])
      F_verts.push_back(i);
  }
  std::vector<int> current_mapping;
  std::bitset<max_vertices> used;
  std::unordered_set<subgraph, SubgraphHash> embeddings;
  find_isomorphic_embeddings_rec(0, F_verts, current_mapping, used, embeddings,
                                 outer_g);
  return embeddings;
}

// ============================================================================
// Generator File Parser
// ============================================================================

// Parse disjoint cycle notation, e.g. [(0,1,2)(3,4), (1,3)].
// Explicit () is the identity permutation, and [] is the empty list.
inline int read_generators(const char *name) {
  generators.clear();
  const std::string input=read_input_file(name);
  InputCursor p(input);p.expect('[');
  const int N=g.nvertices;
  if(!p.take(']')) {
    do {
      std::vector<int> perm(N);
      for(int i=0;i<N;++i)perm[i]=i;
      subgraph seen;
      p.expect('(');
      do {
        std::vector<int> cycle;
        if(!p.take(')')) {
          do {
            const int v=p.vertex();
            if(v>=N||seen[v]) throw std::runtime_error("repeated or out-of-range generator cycle vertex");
            seen.set(v);cycle.push_back(v);
          } while(p.take(','));
          p.expect(')');
        }
        for(size_t i=0;i<cycle.size();++i)
          perm[cycle[i]]=cycle[(i+1)%cycle.size()];
      } while(p.take('('));
      vertex_map m;
      for(int i=0;i<N;++i) {
        const int v=perm[i];
        if(v<0||v>=N||m.used[v]||!m.can_extend(i,v))
          throw std::runtime_error("supplied permutation is not a host automorphism");
        m.add(i,v);
      }
      generators.push_back(m);
    } while(p.take(','));
    p.expect(']');
  }
  p.take(';');p.finish();
  std::fprintf(stderr,"Successfully parsed %zu generators (size %d) from '%s'.\n",
               generators.size(),N,name);
  return 0;
}

// ============================================================================
// Group Symmetry, Double-Cover, Triangular, and Homogeneity Classification
// ============================================================================

/// Returns vertex orbit representatives of <gens> on {0, ..., n - 1}.
inline std::vector<int> compute_vertex_orbits(const std::vector<vertex_map> &gens,
                                              int n) {
  std::vector<int> reps;
  std::vector<bool> visited(n, false);
  for (int start = 0; start < n; start++) {
    if (visited[start])
      continue;
    reps.push_back(start);
    std::vector<int> queue = {start};
    visited[start] = true;
    for (std::size_t qi = 0; qi < queue.size(); qi++) {
      int u = queue[qi];
      for (const auto &a : gens) {
        int img = a.image(u);
        if (img >= 0 && !visited[img]) {
          visited[img] = true;
          queue.push_back(img);
        }
      }
    }
  }
  return reps;
}

inline bool is_group_transitive(const std::vector<vertex_map> &gens, int n) {
  if (n <= 1)
    return true;
  if (gens.empty())
    return false;
  std::vector<bool> in_orbit(n, false);
  std::vector<int> orbit = {0};
  in_orbit[0] = true;
  for (std::size_t i = 0; i < orbit.size(); i++) {
    int v = orbit[i];
    for (const auto &a : gens) {
      int target = a.image(v);
      if (target >= 0 && !in_orbit[target]) {
        in_orbit[target] = true;
        orbit.push_back(target);
      }
    }
  }
  return static_cast<int>(orbit.size()) == n;
}

inline bool is_group_primitive(const std::vector<vertex_map> &gens, int n) {
  if (n <= 1)
    return true;
  if (gens.empty())
    return false;

  std::vector<vertex_map> small_gens;
  small_gens.push_back(gens[0]);

  std::vector<bool> in_orbit(n, false);
  std::vector<int> orbit;
  in_orbit[0] = true;
  orbit.push_back(0);
  for (std::size_t i = 0; i < orbit.size(); i++) {
    int v = orbit[i];
    for (const auto &a : gens) {
      int target = a.image(v);
      if (target >= 0 && !in_orbit[target]) {
        in_orbit[target] = true;
        orbit.push_back(target);
        small_gens.push_back(a);
      }
    }
  }
  if (static_cast<int>(orbit.size()) != n)
    return false;

  for (int v = 1; v < n; v++) {
    std::vector<bool> in_B(n, false);
    std::vector<int> B;

    while (true) {
      in_B.assign(n, false);
      B.clear();
      in_B[0] = true;
      B.push_back(0);
      in_B[v] = true;
      B.push_back(v);

      bool changed = true;
      while (changed) {
        changed = false;
        for (const auto &a : small_gens) {
          bool any_in = false;
          for (int x : B) {
            int target = a.image(x);
            if (target >= 0 && in_B[target]) {
              any_in = true;
              break;
            }
          }
          if (any_in) {
            int current_size = static_cast<int>(B.size());
            for (int i = 0; i < current_size; i++) {
              int x = B[i];
              int target = a.image(x);
              if (target >= 0 && !in_B[target]) {
                in_B[target] = true;
                B.push_back(target);
                changed = true;
              }
            }
          }
        }
      }

      int bsz = static_cast<int>(B.size());
      if (bsz == n)
        break;

      bool B_is_block = true;
      for (const auto &a : gens) {
        int count_in = 0;
        for (int x : B) {
          int target = a.image(x);
          if (target >= 0 && in_B[target]) {
            count_in++;
          }
        }
        if (count_in > 0 && count_in < bsz) {
          B_is_block = false;
          small_gens.push_back(a);
          break;
        }
      }

      if (B_is_block) {
        if (bsz > 1 && bsz < n && n % bsz == 0)
          return false;
        break;
      }
    }
  }
  return true;
}

/**
 * @brief Finds ALL invariant block systems of size 2 for a transitive group.
 *
 * Returning all size-2 block systems (rather than stopping at the first v)
 * prevents vertex-numbering dependence when a graph admits multiple size-2
 * block systems (e.g., prism edges vs. antipodal pairs).
 */
inline std::vector<std::vector<int>>
find_all_antipodal_pairings(const std::vector<vertex_map> &gens, int n) {
  std::vector<std::vector<int>> pairings;
  if (n < 2 || n % 2 != 0 || !is_group_transitive(gens, n))
    return pairings;

  std::vector<vertex_map> small_gens;
  small_gens.push_back(gens[0]);

  for (int v = 1; v < n; v++) {
    std::vector<bool> in_B(n, false);
    std::vector<int> B;

    while (true) {
      in_B.assign(n, false);
      B.clear();
      in_B[0] = true;
      B.push_back(0);
      in_B[v] = true;
      B.push_back(v);

      bool changed = true;
      while (changed) {
        changed = false;
        for (const auto &a : small_gens) {
          bool any_in = false;
          for (int x : B) {
            int target = a.image(x);
            if (target >= 0 && in_B[target]) {
              any_in = true;
              break;
            }
          }
          if (any_in) {
            int current_size = static_cast<int>(B.size());
            for (int i = 0; i < current_size; i++) {
              int x = B[i];
              int target = a.image(x);
              if (target >= 0 && !in_B[target]) {
                in_B[target] = true;
                B.push_back(target);
                changed = true;
              }
            }
          }
        }
      }

      int bsz = static_cast<int>(B.size());
      if (bsz > 2)
        break;

      bool B_is_block = true;
      for (const auto &a : gens) {
        int count_in = 0;
        for (int x : B) {
          int target = a.image(x);
          if (target >= 0 && in_B[target]) {
            count_in++;
          }
        }
        if (count_in > 0 && count_in < bsz) {
          B_is_block = false;
          small_gens.push_back(a);
          break;
        }
      }

      if (B_is_block) {
        if (bsz == 2) {
          std::vector<int> partner(n, -1);
          partner[0] = v;
          partner[v] = 0;
          std::vector<int> queue = {0, v};
          bool ok = true;
          for (std::size_t qi = 0; qi < queue.size() && ok; qi++) {
            int u = queue[qi];
            for (const auto &gen : gens) {
              int gu = gen.image(u);
              int gpart = gen.image(partner[u]);
              if (gu < 0 || gpart < 0) {
                ok = false;
                break;
              }
              if (partner[gu] == -1 && partner[gpart] == -1) {
                partner[gu] = gpart;
                partner[gpart] = gu;
                queue.push_back(gu);
                queue.push_back(gpart);
              } else if (partner[gu] != gpart || partner[gpart] != gu) {
                ok = false;
                break;
              }
            }
          }
          if (ok && std::all_of(partner.begin(), partner.end(),
                                [](int p) { return p >= 0; })) {
            pairings.push_back(std::move(partner));
          }
        }
        break;
      }
    }
  }
  return pairings;
}

/// Checks whether `partner` gives a (combinatorial) double cover of g (or ~g).
inline bool is_double_cover(const std::vector<int> &partner,
                            bool complement = false) {
  int n = static_cast<int>(partner.size());
  for (int v = 0; v < n; v++) {
    bool has_edge = g.is_edge(v, partner[v]);
    if (complement)
      has_edge = !has_edge;
    if (has_edge)
      return false;
  }

  for (int v = 0; v < n; v++) {
    if (partner[v] < v)
      continue;
    int pv = partner[v];
    for (int u = v + 1; u < n; u++) {
      if (partner[u] < u)
        continue;
      int pu = partner[u];
      bool e1 = g.is_edge(v, u) ^ complement;
      bool e2 = g.is_edge(v, pu) ^ complement;
      bool e3 = g.is_edge(pv, u) ^ complement;
      bool e4 = g.is_edge(pv, pu) ^ complement;

      int e = (e1 ? 1 : 0) + (e2 ? 1 : 0) + (e3 ? 1 : 0) + (e4 ? 1 : 0);
      if (e == 0)
        continue;
      if (e != 2)
        return false;
      if (!(e1 && e4) && !(e2 && e3))
        return false;
    }
  }
  return true;
}

/**
 * @brief Finds a minimal non-trivial block system of <gens> for SVG overlay.
 *
 * Prefers a size-2 double-cover pairing if one exists, otherwise picks the
 * smallest non-trivial block containing vertex 0. Returns empty if primitive
 * or non-transitive.
 */
inline std::vector<int> find_block_system(const std::vector<vertex_map> &gens,
                                          int n) {
  if (n <= 1 || !is_group_transitive(gens, n))
    return {};

  auto pairings = find_all_antipodal_pairings(gens, n);
  for (bool comp : {false, true}) {
    for (const auto &partner : pairings) {
      if (is_double_cover(partner, comp)) {
        std::vector<int> block_id(n, -1);
        int next_id = 0;
        for (int v = 0; v < n; v++) {
          if (block_id[v] < 0) {
            block_id[v] = next_id;
            block_id[partner[v]] = next_id;
            next_id++;
          }
        }
        return block_id;
      }
    }
  }

  int min_bsz = n;
  std::vector<bool> best_in_B(n, false);

  for (int v = 1; v < n; v++) {
    std::vector<bool> in_B(n, false);
    std::vector<int> B;
    in_B[0] = true;
    B.push_back(0);
    in_B[v] = true;
    B.push_back(v);
    bool ch = true;
    while (ch) {
      ch = false;
      for (const auto &a : gens) {
        bool any_in = false;
        for (int x : B) {
          int target = a.image(x);
          if (target >= 0 && in_B[target]) {
            any_in = true;
            break;
          }
        }
        if (any_in) {
          int cur_sz = static_cast<int>(B.size());
          for (int i = 0; i < cur_sz; i++) {
            int target = a.image(B[i]);
            if (target >= 0 && !in_B[target]) {
              in_B[target] = true;
              B.push_back(target);
              ch = true;
            }
          }
        }
      }
    }
    int bsz = static_cast<int>(B.size());
    if (bsz > 1 && bsz < n && n % bsz == 0 && bsz < min_bsz) {
      min_bsz = bsz;
      best_in_B = in_B;
    }
  }
  if (min_bsz == n)
    return {};

  std::vector<int> b0;
  for (int v = 0; v < n; v++)
    if (best_in_B[v])
      b0.push_back(v);

  std::vector<int> block_id(n, -1);
  for (int v : b0)
    block_id[v] = 0;

  std::vector<std::vector<int>> blocks = {b0};
  for (std::size_t qi = 0; qi < blocks.size(); qi++) {
    for (const auto &gen : gens) {
      std::vector<int> img;
      for (int v : blocks[qi]) {
        int target = gen.image(v);
        if (target >= 0)
          img.push_back(target);
      }
      if (static_cast<int>(img.size()) != min_bsz)
        continue;
      if (block_id[img[0]] >= 0)
        continue;
      int new_id = static_cast<int>(blocks.size());
      for (int u : img)
        block_id[u] = new_id;
      blocks.push_back(img);
    }
  }
  for (int v = 0; v < n; v++)
    if (block_id[v] < 0)
      return {};
  return block_id;
}

/**
 * @brief Exact check for T(k) = L(K_k) (or its complement when `complement` is true).
 *
 * First verifies the strongly regular parameters of T(k):
 *   srg(k(k-1)/2, 2(k-2), k-2, 4) for k >= 4.
 * For k >= 5, additionally checks that every vertex neighborhood induces
 * K_{k-2} square K_2 (two disjoint (k-2)-cliques joined by a perfect matching),
 * which excludes the three 28-vertex Chang graphs that share the SRG
 * parameters of T(8).
 */
inline bool is_triangular_graph_impl(bool complement) {
  int n = g.nvertices;
  if (n < 6)
    return false;
  double sq = std::sqrt(1.0 + 8.0 * n);
  int k = static_cast<int>(std::round((1.0 + sq) / 2.0));
  if (k < 4 || k * (k - 1) / 2 != n)
    return false;

  auto adj = [complement](int u, int v) -> bool {
    return u != v && (g.is_edge(u, v) ^ complement);
  };

  int exp_deg = 2 * (k - 2);
  int lambda = k - 2;
  int mu = 4;
  for (int v = 0; v < n; v++) {
    int deg = 0;
    for (int u = 0; u < n; u++)
      if (adj(v, u))
        deg++;
    if (deg != exp_deg)
      return false;
  }
  for (int v = 0; v < n; v++) {
    for (int u = v + 1; u < n; u++) {
      int cn = 0;
      for (int w = 0; w < n; w++)
        if (adj(v, w) && adj(u, w))
          cn++;
      int expected = adj(v, u) ? lambda : mu;
      if (cn != expected)
        return false;
    }
  }

  if (k == 4)
    return true; // srg(6, 4, 2, 4) uniquely determines T(4) = K_{2,2,2}

  int m = k - 2; // m >= 3
  std::vector<int> nbrs;
  nbrs.reserve(2 * m);
  for (int v = 0; v < n; v++) {
    nbrs.clear();
    for (int u = 0; u < n; u++) {
      if (adj(v, u))
        nbrs.push_back(u);
    }
    if (static_cast<int>(nbrs.size()) != 2 * m)
      return false;

    for (int i = 0; i < 2 * m; i++) {
      int zero_cn_edges = 0;
      int clique_cn_edges = 0;
      for (int j = 0; j < 2 * m; j++) {
        if (i == j || !adj(nbrs[i], nbrs[j]))
          continue;
        int cn_nv = 0;
        for (int w = 0; w < 2 * m; w++) {
          if (w != i && w != j && adj(nbrs[i], nbrs[w]) &&
              adj(nbrs[j], nbrs[w])) {
            cn_nv++;
          }
        }
        if (cn_nv == 0)
          zero_cn_edges++;
        else if (cn_nv == m - 2)
          clique_cn_edges++;
        else
          return false;
      }
      if (zero_cn_edges != 1 || clique_cn_edges != m - 1)
        return false;
    }
  }
  return true;
}

inline bool is_triangular_graph() { return is_triangular_graph_impl(false); }
inline bool is_complement_triangular_graph() {
  return is_triangular_graph_impl(true);
}

inline std::string compute_graph_label(const std::vector<vertex_map> &gens,
                                       int n) {
  std::string label;
  if (!is_group_transitive(gens, n)) {
    label = "non-transitive";
  } else if (is_group_primitive(gens, n)) {
    label = "primitive";
  } else {
    auto pairings = find_all_antipodal_pairings(gens, n);
    bool dc = false, dc_comp = false;
    for (const auto &partner : pairings) {
      if (is_double_cover(partner, false))
        dc = true;
      if (is_double_cover(partner, true))
        dc_comp = true;
    }
    if (dc)
      label = "double-cover";
    else if (dc_comp)
      label = "double-cover-complement";
    else
      label = "imprimitive";
  }

  if (is_triangular_graph())
    label += ", triangular";
  else if (is_complement_triangular_graph())
    label += ", complement-triangular";
  return label;
}

/// Gardiner's classification check for an induced subgraph H.
inline bool is_cluster_subgraph(const subgraph &H, bool complement) {
  std::vector<int> verts;
  for (int i = 0; i < g.nvertices; i++)
    if (H[i])
      verts.push_back(i);
  int n = static_cast<int>(verts.size());
  if (n <= 1)
    return true;
  auto adj = [complement](int u, int v) -> bool {
    return g.is_edge(u, v) ^ complement;
  };
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < n; j++) {
      if (i == j || !adj(verts[i], verts[j]))
        continue;
      for (int k = 0; k < n; k++) {
        if (i == k || j == k)
          continue;
        if (adj(verts[j], verts[k]) && !adj(verts[i], verts[k]))
          return false;
      }
    }
  }
  return true;
}

inline bool is_homogeneous_subgraph(const subgraph &H) {
  std::vector<int> verts;
  for (int i = 0; i < g.nvertices; i++)
    if (H[i])
      verts.push_back(i);
  int n = static_cast<int>(verts.size());
  if (n <= 1)
    return true;

  std::vector<int> deg(n, 0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (i != j && g.is_edge(verts[i], verts[j]))
        deg[i]++;

  bool regular = true;
  for (int i = 1; i < n; i++) {
    if (deg[i] != deg[0]) {
      regular = false;
      break;
    }
  }
  if (!regular)
    return false;

  if (is_cluster_subgraph(H, false) || is_cluster_subgraph(H, true))
    return true;

  int k = deg[0];
  if (n == 5 && k == 2)
    return true; // C_5

  if (n == 9 && k == 4) { // R_3 = srg(9, 4, 1, 2)
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        int cn = 0;
        for (int w = 0; w < n; w++) {
          if (w != i && w != j && g.is_edge(verts[i], verts[w]) &&
              g.is_edge(verts[j], verts[w])) {
            cn++;
          }
        }
        int expected = g.is_edge(verts[i], verts[j]) ? 1 : 2;
        if (cn != expected)
          return false;
      }
    }
    return true;
  }
  return false;
}

inline std::string build_subgraph_label(const subgraph &H,
                                        const std::string &graph_label) {
  std::string final_label = graph_label;
  if (is_homogeneous_subgraph(H)) {
    if (!final_label.empty())
      final_label += ", ";
    final_label += "homogeneous-subgraph";
  } else if (H.count() > 1) {
    if (is_cluster_subgraph(H, false)) {
      if (!final_label.empty())
        final_label += ", ";
      final_label += "disjoin-union-of-cliques-subgraph";
    } else if (is_cluster_subgraph(H, true)) {
      if (!final_label.empty())
        final_label += ", ";
      final_label += "complement-disjoint-uni-of-cliques-subgraph";
    }
  }
  return final_label;
}

// ============================================================================
// Geometry Scoring & SVG / DOT / Graph6 Output
// ============================================================================

inline std::string to_graph6(const subgraph &H, bool complement) {
  std::string res;
  std::vector<int> nodes;
  for (int i = 0; i < g.nvertices; i++)
    if (H[i])
      nodes.push_back(i);

  int N = static_cast<int>(nodes.size());
  if (N <= 62) {
    res += static_cast<char>(N + 63);
  } else if (N <= 258047) {
    res += static_cast<char>(126);
    res += static_cast<char>((N >> 12) + 63);
    res += static_cast<char>(((N >> 6) & 63) + 63);
    res += static_cast<char>((N & 63) + 63);
  } else {
    return "TOO_LARGE";
  }

  int bit_buffer = 0;
  int bit_count = 0;
  for (int i = 0; i < N; i++) {
    for (int j = 0; j < i; j++) {
      bool edge = g.is_edge(nodes[i], nodes[j]) == !complement;
      bit_buffer = (bit_buffer << 1) | (edge ? 1 : 0);
      bit_count++;
      if (bit_count == 6) {
        res += static_cast<char>(bit_buffer + 63);
        bit_buffer = 0;
        bit_count = 0;
      }
    }
  }
  if (bit_count > 0) {
    bit_buffer <<= (6 - bit_count);
    res += static_cast<char>(bit_buffer + 63);
  }
  return res;
}

inline void output_graph6(FILE *out, const subgraph &H, bool complement) {
  std::vector<int> nodes;
  for (int i = 0; i < g.nvertices; i++)
    if (H[i])
      nodes.push_back(i);
  int edge_count = 0;
  for (std::size_t i = 0; i < nodes.size(); i++)
    for (std::size_t j = 0; j < i; j++)
      if (g.is_edge(nodes[i], nodes[j]) == !complement)
        edge_count++;
  std::string g6 = to_graph6(H, complement);
  std::fprintf(out, "%s %i edges\n", g6.c_str(), edge_count);
}

inline int orientation(Point p, Point q, Point r) {
  double val = (q.y - p.y) * (r.x - q.x) - (q.x - p.x) * (r.y - q.y);
  if (std::abs(val) < 1e-9)
    return 0;
  return (val > 0) ? 1 : 2;
}

inline bool doIntersect(Point p1, Point q1, Point p2, Point q2) {
  int o1 = orientation(p1, q1, p2);
  int o2 = orientation(p1, q1, q2);
  int o3 = orientation(p2, q2, p1);
  int o4 = orientation(p2, q2, q1);
  return (o1 != o2 && o3 != o4);
}

inline double point_segment_distance(const Point &P, const Point &A,
                                     const Point &B) {
  double dx = B.x - A.x;
  double dy = B.y - A.y;
  double l2 = dx * dx + dy * dy;
  if (l2 == 0.0)
    return std::sqrt((P.x - A.x) * (P.x - A.x) + (P.y - A.y) * (P.y - A.y));
  double t = std::max(0.0, std::min(1.0, ((P.x - A.x) * dx + (P.y - A.y) * dy) / l2));
  double proj_x = A.x + t * dx;
  double proj_y = A.y + t * dy;
  return std::sqrt((P.x - proj_x) * (P.x - proj_x) +
                   (P.y - proj_y) * (P.y - proj_y));
}

/// Aesthetic drawing penalty score (lower is better) used to rank orbit variants.
inline double calculate_score(const subgraph &H) {
  if (!g.has_coords)
    return 0;

  int intersections = 0;
  int hv_count = 0;
  bool used_duplicate = false;
  bool used_non_first_duplicate = false;
  std::vector<std::pair<int, int>> sub_edges;
  for (int i = 0; i < g.nvertices; i++) {
    if (!H[i])
      continue;

    int first_idx = -1;
    bool has_others = false;
    for (int j = 0; j < g.nvertices; j++) {
      if (std::abs(g.coords[i].x - g.coords[j].x) < 1e-6 &&
          std::abs(g.coords[i].y - g.coords[j].y) < 1e-6) {
        if (first_idx == -1)
          first_idx = j;
        if (i != j)
          has_others = true;
      }
    }
    if (has_others) {
      used_duplicate = true;
      if (i != first_idx)
        used_non_first_duplicate = true;
    }

    for (int j = i + 1; j < g.nvertices; j++)
      if (H[j] && g.is_edge(i, j))
        sub_edges.push_back({i, j});
  }

  for (std::size_t i = 0; i < sub_edges.size(); i++) {
    for (std::size_t j = i + 1; j < sub_edges.size(); j++) {
      int u1 = sub_edges[i].first, v1 = sub_edges[i].second;
      int u2 = sub_edges[j].first, v2 = sub_edges[j].second;
      if (u1 != u2 && u1 != v2 && v1 != u2 && v1 != v2) {
        if (doIntersect(g.coords[u1], g.coords[v1], g.coords[u2], g.coords[v2]))
          intersections++;
      }
    }
  }

  int close_points = 0;
  for (const auto &e : sub_edges) {
    for (int p = 0; p < g.nvertices; p++) {
      if (p == e.first || p == e.second)
        continue;
      double dist = point_segment_distance(g.coords[p], g.coords[e.first],
                                           g.coords[e.second]);
      if (dist < 12.0) {
        close_points++;
      }
    }
  }

  std::set<long long> lengths;
  for (const auto &e : sub_edges) {
    double dx = g.coords[e.first].x - g.coords[e.second].x;
    double dy = g.coords[e.first].y - g.coords[e.second].y;
    if (std::abs(dx) < 1e-6 || std::abs(dy) < 1e-6)
      hv_count++;
    double len = std::sqrt(dx * dx + dy * dy);
    lengths.insert(static_cast<long long>(std::round(len * 1000)));
  }

  std::set<long long> unique_angles;
  const double pi = std::acos(-1.0);
  for (int i = 0; i < g.nvertices; i++) {
    if (!H[i])
      continue;
    std::vector<double> v_angles;
    for (int j = 0; j < g.nvertices; j++) {
      if (H[j] && g.is_edge(i, j)) {
        double dx = g.coords[j].x - g.coords[i].x;
        double dy = g.coords[j].y - g.coords[i].y;
        v_angles.push_back(std::atan2(dy, dx));
      }
    }
    if (v_angles.size() > 1) {
      std::sort(v_angles.begin(), v_angles.end());
      for (std::size_t k = 0; k < v_angles.size(); k++) {
        double diff = (k + 1 < v_angles.size())
                          ? (v_angles[k + 1] - v_angles[k])
                          : (v_angles[0] + 2 * pi - v_angles[k]);
        unique_angles.insert(static_cast<long long>(std::round(diff * 1000)));
      }
    }
  }

  double score = intersections * 100.0 + static_cast<double>(lengths.size()) +
                 static_cast<double>(unique_angles.size()) +
                 static_cast<double>(close_points) * 2.0;
  if (!sub_edges.empty()) {
    score *= (1.0 - 0.1 * hv_count / static_cast<double>(sub_edges.size()));
  }

  if (used_non_first_duplicate)
    score *= 8.0;
  else if (used_duplicate)
    score *= 4.0;

  double max_y_in_H = -1e18;
  for (int i = 0; i < g.nvertices; i++) {
    if (H[i]) {
      max_y_in_H = std::max(max_y_in_H, g.coords[i].y);
    }
  }

  bool bottommost_is_horizontal = false;
  for (const auto &e : sub_edges) {
    double y1 = g.coords[e.first].y;
    double y2 = g.coords[e.second].y;
    if (std::abs(y1 - max_y_in_H) < 1e-6 &&
        std::abs(y2 - max_y_in_H) < 1e-6) {
      bottommost_is_horizontal = true;
      break;
    }
  }
  if (bottommost_is_horizontal) {
    score /= 8.0;
  }

  for (int i = 0; i < g.nvertices; i++) {
    if (H[i] && i < static_cast<int>(g.goodness.size())) {
      const double before=score;
      score /= g.goodness[i];
      if(!std::isfinite(score)||(before!=0&&score==0))
        throw std::runtime_error("layout score overflow/underflow; adjust vertex weights");
    }
  }
  return score;
}

inline void output_dot(const subgraph &H, int subgraph_num, int mode) {
  std::cout << "graph G" << subgraph_num << "_" << mode << " {\n";
  if (mode == 2)
    std::cout << "  layout=circo;\n";
  else
    std::cout << "  layout=neato;\n";
  std::cout << "  node [fontsize=12];\n";
  std::cout << "  label=\"";
  if (mode != 1)
    std::cout << "Maximal subgraph ";
  else
    std::cout << "Complement of maximal subgraph ";
  std::cout << subgraph_num << ", " << H.count() << " vertices\";\n";
  std::cout << "  labelloc=t;\n";
  std::cout << "  fontsize=12;\n\n";

  for (int i = 0; i < g.nvertices; i++) {
    if (H[i] != 0) {
      std::cout << "  " << i
                << " [shape=box, style=filled, fillcolor=lightblue, label=\""
                << i << "\", width=0.4, height=0.4];";
    } else if (mode == 2) {
      std::cout << "  " << i << " [shape=circle, label=\"" << i
                << "\", width=0.4, height=0.4];";
    }
    std::cout << "\n";
  }
  std::cout << "\n";

  for (int i = 0; i < g.nvertices; i++) {
    for (int j = i + 1; j < g.nvertices; j++) {
      if (g.is_edge(i, j) == (mode != 1) && (mode == 2 || (H[i] && H[j]))) {
        std::cout << "  " << i << " -- " << j << ";\n";
      }
    }
  }
  std::cout << "}\n";
}

inline void output_svg(const subgraph &H, int subgraph_num,
                       const std::string &base_filename,
                       const std::string & /*graph_label*/,
                       const std::vector<int> &block_system,
                       const std::string &suffix = "") {
  if (!g.has_coords || g.coords.empty())
    return;
  char num_buf[32];
  std::snprintf(num_buf, sizeof(num_buf), "%03d", subgraph_num);
  std::string filename = base_filename + "_" + num_buf + suffix + ".svg";
  std::ofstream out(filename);
  if (!out) throw std::runtime_error("cannot write "+filename);

  double min_x = 1e18, min_y = 1e18, max_x = -1e18, max_y = -1e18;
  for (const auto &p : g.coords) {
    min_x = std::min(min_x, p.x);
    max_x = std::max(max_x, p.x);
    min_y = std::min(min_y, p.y);
    max_y = std::max(max_y, p.y);
  }

  double width = max_x - min_x + 40, height = max_y - min_y + 40;
  out << "<svg width=\"" << width << "\" height=\"" << height
      << "\" xmlns=\"http://www.w3.org/2000/svg\">\n";

  auto transform = [&](double x, double y) {
    return std::make_pair(x - min_x + 20, y - min_y + 20);
  };

  std::map<std::pair<long long, long long>, std::vector<int>> pos_groups;
  for (int i = 0; i < g.nvertices; i++) {
    long long lx = static_cast<long long>(std::round(g.coords[i].x * 1000));
    long long ly = static_cast<long long>(std::round(g.coords[i].y * 1000));
    pos_groups[{lx, ly}].push_back(i);
  }

  std::vector<double> vertex_radius(g.nvertices, 0.0);
  for (auto const &[pos, members] : pos_groups) {
    (void)pos;
    for (std::size_t j = 0; j < members.size(); j++) {
      int v = members[j];
      vertex_radius[v] = (j == 0) ? 0.0 : (3.0 + j * 3.0);
    }
  }

  auto get_line_endpoints = [&](int u, int v) {
    auto p1 = transform(g.coords[u].x, g.coords[u].y);
    auto p2 = transform(g.coords[v].x, g.coords[v].y);
    double dx = p2.first - p1.first;
    double dy = p2.second - p1.second;
    double d = std::sqrt(dx * dx + dy * dy);
    double r1 = vertex_radius[u];
    double r2 = vertex_radius[v];
    if (d > r1 + r2) {
      p1.first += (dx / d) * r1;
      p1.second += (dy / d) * r1;
      p2.first -= (dx / d) * r2;
      p2.second -= (dy / d) * r2;
    }
    return std::make_pair(p1, p2);
  };

  // Layer 0 (optional): block-system dashed lines for size-2 blocks
  if (show_blocks && !block_system.empty()) {
    int n_blocks =
        *std::max_element(block_system.begin(), block_system.end()) + 1;
    int block_sz = g.nvertices / n_blocks;
    if (block_sz == 2) {
      for (int v = 0; v < g.nvertices; v++) {
        int partner = -1;
        for (int u = v + 1; u < g.nvertices; u++) {
          if (block_system[u] == block_system[v]) {
            partner = u;
            break;
          }
        }
        if (partner < 0 || g.is_edge(v, partner))
          continue;
        auto pts = get_line_endpoints(v, partner);
        out << "  <line x1=\"" << pts.first.first << "\" y1=\""
            << pts.first.second << "\" x2=\"" << pts.second.first << "\" y2=\""
            << pts.second.second
            << "\" stroke=\"red\" stroke-width=\"0.7\""
               " stroke-dasharray=\"3,2\" opacity=\"0.7\" />\n";
      }
    }
  }

  // Layer 1: Gray edges outside subgraph
  for (int i = 0; i < g.nvertices; i++) {
    for (int j = i + 1; j < g.nvertices; j++) {
      if (g.is_edge(i, j) && !(H[i] && H[j])) {
        auto pts = get_line_endpoints(i, j);
        out << "  <line x1=\"" << pts.first.first << "\" y1=\""
            << pts.first.second << "\" x2=\"" << pts.second.first << "\" y2=\""
            << pts.second.second
            << "\" stroke=\"#D3D3D3\" stroke-width=\"0.5\" />\n";
      }
    }
  }

  auto block_color = [&](int bid, bool in_H) -> std::string {
    if (!show_blocks || block_system.empty())
      return in_H ? "black" : "#D3D3D3";
    int nb = *std::max_element(block_system.begin(), block_system.end()) + 1;
    if (g.nvertices / nb == 2)
      return in_H ? "black" : "#D3D3D3";
    int hue = (nb > 1) ? (bid * 360 / nb) : 0;
    return in_H ? ("hsl(" + std::to_string(hue) + ",80%,35%)")
                : ("hsl(" + std::to_string(hue) + ",35%,75%)");
  };

  // Layer 2: Non-subgraph vertices
  for (auto const &[pos, members] : pos_groups) {
    (void)pos;
    for (std::size_t j = 0; j < members.size(); j++) {
      int v = members[j];
      if (!H[v]) {
        auto p = transform(g.coords[v].x, g.coords[v].y);
        double r = vertex_radius[v];
        int bid = block_system.empty() ? 0 : block_system[v];
        std::string col = block_color(bid, false);
        if (j == 0) {
          out << "  <circle cx=\"" << p.first << "\" cy=\"" << p.second
              << "\" r=\"2.5\" fill=\"" << col << "\" />\n";
        } else {
          out << "  <circle cx=\"" << p.first << "\" cy=\"" << p.second
              << "\" r=\"" << r << "\" fill=\"none\" stroke=\"" << col
              << "\" stroke-width=\"2.0\" />\n";
        }
      }
    }
  }

  // Layer 3: Black edges within subgraph
  for (int i = 0; i < g.nvertices; i++) {
    for (int j = i + 1; j < g.nvertices; j++) {
      if (g.is_edge(i, j) && H[i] && H[j]) {
        auto pts = get_line_endpoints(i, j);
        out << "  <line x1=\"" << pts.first.first << "\" y1=\""
            << pts.first.second << "\" x2=\"" << pts.second.first << "\" y2=\""
            << pts.second.second
            << "\" stroke=\"black\" stroke-width=\"1.0\" />\n";
      }
    }
  }

  // Layer 4: Subgraph vertices
  for (auto const &[pos, members] : pos_groups) {
    (void)pos;
    for (std::size_t j = 0; j < members.size(); j++) {
      int v = members[j];
      if (H[v]) {
        auto p = transform(g.coords[v].x, g.coords[v].y);
        double r = vertex_radius[v];
        int bid = block_system.empty() ? 0 : block_system[v];
        std::string col = block_color(bid, true);
        if (j == 0) {
          out << "  <circle cx=\"" << p.first << "\" cy=\"" << p.second
              << "\" r=\"3.0\" fill=\"" << col << "\" />\n";
        } else {
          out << "  <circle cx=\"" << p.first << "\" cy=\"" << p.second
              << "\" r=\"" << r << "\" fill=\"none\" stroke=\"" << col
              << "\" stroke-width=\"3.0\" />\n";
        }
      }
    }
  }
  out << "</svg>\n";
  out.close();
  if(!out) throw std::runtime_error("failed writing "+filename);
}

/// Rescales 2D coordinates to span `target_width` horizontally while preserving aspect ratio.
inline void rescale_coords_to_width(double target_width) {
  if (target_width <= 0.0 || !g.has_coords || g.coords.empty())
    return;
  double min_x = 1e18, max_x = -1e18;
  for (const auto &p : g.coords) {
    min_x = std::min(min_x, p.x);
    max_x = std::max(max_x, p.x);
  }
  double current_width = max_x - min_x;
  if (current_width > 1e-6) {
    double scale = target_width / current_width;
    for (auto &p : g.coords) {
      p.x *= scale;
      p.y *= scale;
      if(!valid_coordinate(p.x)||!valid_coordinate(p.y))
        throw std::runtime_error("rescaled coordinates out of range");
    }
    std::fprintf(stderr,
                 "Rescaled coordinates to span width %.2f (scale factor: %.4f)\n",
                 target_width, scale);
  }
}

/// Prints full-graph degree sequence, graph6 code, and automorphism classification to stderr.
inline void report_host_summary(const std::string &graph_label) {
  subgraph full_graph;
  for (int i = 0; i < g.nvertices; i++)
    full_graph[i] = 1;
  std::vector<int> gdeg;
  int gedges = 0;
  for (int i = 0; i < g.nvertices; i++) {
    int d = 0;
    for (int j = 0; j < g.nvertices; j++) {
      if (g.is_edge(i, j)) {
        d++;
        if (j > i)
          gedges++;
      }
    }
    gdeg.push_back(d);
  }
  std::sort(gdeg.rbegin(), gdeg.rend());
  std::fprintf(stderr, "Graph: %i vertices, %i edges, degrees:", g.nvertices,
               gedges);
  for (int d : gdeg)
    std::fprintf(stderr, " %i", d);
  std::fprintf(stderr, "\n");
  std::fprintf(stderr, "Graph graph6: %s\n",
               to_graph6(full_graph, false).c_str());
  std::fprintf(stderr, "Automorphism group: %s\n", graph_label.c_str());
}

/// Writes metadata `.txt` certificate for an EPPA subgraph variant.
inline void write_subgraph_metadata(const subgraph &H, int output_count,
                                    const std::string &base_filename,
                                    const std::string &final_label,
                                    const std::string &suffix) {
  char num_buf[32];
  std::snprintf(num_buf, sizeof(num_buf), "%03d", output_count);
  std::string meta_filename =
      base_filename + "_subgraph_" + num_buf + suffix + ".txt";
  std::ofstream meta_out(meta_filename);
  if (!meta_out) throw std::runtime_error("cannot write "+meta_filename);

  int edge_count = 0;
  std::vector<int> degrees;
  std::vector<int> nodes;
  for (int v = 0; v < g.nvertices; v++)
    if (H[v])
      nodes.push_back(v);
  for (int u : nodes) {
    int deg = 0;
    for (int v : nodes) {
      if (g.is_edge(u, v)) {
        deg++;
        if (u < v)
          edge_count++;
      }
    }
    degrees.push_back(deg);
  }
  std::sort(degrees.rbegin(), degrees.rend());

  meta_out << "Label: " << final_label << "\n";
  meta_out << "Edges: " << edge_count << "\n";
  meta_out << "Degrees:";
  for (int d : degrees)
    meta_out << " " << d;
  meta_out << "\n";
  meta_out << "Graph6: " << to_graph6(H, false) << "\n";

  subgraph full_graph;
  for (int i = 0; i < g.nvertices; i++)
    full_graph[i] = 1;
  int g_edges = 0;
  std::vector<int> g_deg;
  for (int i = 0; i < g.nvertices; i++) {
    int d = 0;
    for (int j = 0; j < g.nvertices; j++) {
      if (g.is_edge(i, j)) {
        d++;
        if (j > i)
          g_edges++;
      }
    }
    g_deg.push_back(d);
  }
  std::sort(g_deg.rbegin(), g_deg.rend());
  meta_out << "GraphEdges: " << g_edges << "\n";
  meta_out << "GraphDegrees:";
  for (int d : g_deg)
    meta_out << " " << d;
  meta_out << "\n";
  meta_out << "GraphGraph6: " << to_graph6(full_graph, false) << "\n";
  meta_out.close();
  if(!meta_out) throw std::runtime_error("failed writing "+meta_filename);
}

/// Scores all Aut(G)-orbit variants of maximal EPPA subgraphs and writes outputs.
inline void emit_maximal_subgraphs(
    const std::vector<subgraph> &maximal_subgraphs,
    const std::string &base_filename, const std::string &graph_label,
    const std::vector<int> &block_system, bool only_half, int best_n,
    bool emit_dot) {
  int output_count = 0;
  for (std::size_t i = 0; i < maximal_subgraphs.size(); i++) {
    if (only_half && maximal_subgraphs[i].count() * 2 < static_cast<std::size_t>(g.nvertices))
      continue;
    output_count++;

    std::vector<subgraph> variants = expand_orbit(maximal_subgraphs[i]);

    struct VariantScore {
      subgraph sg;
      double score;
    };
    std::vector<VariantScore> scored_variants;
    scored_variants.reserve(variants.size());
    for (const auto &v : variants) {
      scored_variants.push_back({v, calculate_score(v)});
    }
    std::sort(scored_variants.begin(), scored_variants.end(),
              [](const VariantScore &a, const VariantScore &b) {
                return a.score < b.score;
              });

    int limit = std::min(static_cast<int>(scored_variants.size()), best_n);
    for (int n = 0; n < limit; n++) {
      const subgraph &H = scored_variants[n].sg;
      char suffix_buf[32];
      std::snprintf(suffix_buf, sizeof(suffix_buf), "_v%03d", n + 1);
      std::string suffix(suffix_buf);

      std::fprintf(stderr, "Subgraph %i (variant %d, score %.1f), size %i ",
                   output_count, n + 1, scored_variants[n].score,
                   static_cast<int>(H.count()));
      output_graph6(stderr, H, false);
      std::fprintf(stderr, " complement ");
      output_graph6(stderr, H, true);
      std::fprintf(stderr, "\n");

      if (emit_dot) {
        output_dot(H, output_count, 0);
        output_dot(H, output_count, 1);
        output_dot(H, output_count, 2);
      }

      std::string final_label = build_subgraph_label(H, graph_label);
      output_svg(H, output_count, base_filename + "_subgraph", final_label,
                 block_system, suffix);
      write_subgraph_metadata(H, output_count, base_filename, final_label,
                              suffix);
    }
    if (emit_dot && i + 1 < maximal_subgraphs.size()) {
      std::cout << "\n";
    }
  }
}

