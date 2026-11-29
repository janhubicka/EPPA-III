/**
 * @file eppa.cpp
 * @brief Exact inductive BFS solver for finding all inclusion-maximal induced
 *        subgraphs H of a graph G such that G is an EPPA witness for H.
 *
 * Algorithm overview:
 *  1. Start with single-vertex seeds (just {0} when Aut(G) is transitive; one
 *     representative per vertex orbit otherwise), which trivially satisfy EPPA.
 *  2. Explore subgraphs in non-decreasing order of cardinality (BFS). Whenever
 *     considering H = S union {v} (where S is already verified to have EPPA):
 *       - Skip if H contains any already-known failed subset (monotonicity of
 *         EPPA obstruction: non-extendible partial automorphisms remain
 *         non-extendible in any superset).
 *       - Skip if an Aut(G)-equivalent copy of H is already verified.
 *       - Otherwise test check_extension_property(H, v):
 *         Inductive completeness proof: Let f : A -> B be any partial
 *         automorphism of H with A, B <= H.
 *           * If v not in A and v not in B, then A, B <= S, which extends by
 *             the BFS induction hypothesis on S.
 *           * If v in A, check_extension_property_rec maps v first (for every
 *             valid target in H), enumerates all maximal extensions within H,
 *             and verifies extends_to_automorphism(m) in Aut(G).
 *           * If v in B \ A, then v in dom(f^{-1}), and f extends to phi in
 *             Aut(G) iff f^{-1} extends to phi^{-1} in Aut(G).
 *         Hence checking only partial automorphisms mapping v is both sound
 *         and complete.
 *  3. Collect all inclusion-maximal verified subgraphs up to Aut(G)-orbit,
 *     rank all orbit embeddings by layout penalty score, and emit SVG + txt
 *     certificates, together with minimal failure / strict forbidden subgraph
 *     analysis.
 */

#include "eppa_cli.h"
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
#include "eppa_mask_cache.h"
#endif
#ifdef EPPA_EXPERIMENTAL_SMALL_GROUP
#include "eppa_small_group.h"
#endif
#ifdef EPPA_PROFILE_SEARCH
#include <chrono>
#endif

namespace {

// Exact cache of already verified selections. For n <= 28 the entire
// Boolean lattice fits in at most 32 MiB of membership bits. For larger
// hosts retain the original sparse representation. All keys are subsets
// of the current host, so to_ullong() is safe in the dense branch.
class FoundSubgraphs {
  std::vector<uint64_t> dense;
  std::unordered_set<subgraph, SubgraphHash> sparse;
  size_t nseen = 0;
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
  bool use_compact32=false;
  CompactMaskSet<uint32_t> compact32;
#endif

public:
  explicit FoundSubgraphs(int n) {
    EPPA_REQUIRE(n>=1&&n<=max_vertices);
    if (n <= 28)
      dense.resize(((1ULL << n) + 63) / 64);
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
    use_compact32=(n>28 && n<=32);
#endif
  }
  bool contains(const subgraph &S) const {
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
    if(use_compact32) {
      EPPA_CHECK((S&all_vertices())==S);
      return compact32.contains(static_cast<uint32_t>(S.to_ullong()));
    }
#endif
    if (dense.empty())
      return sparse.find(S) != sparse.end();
    uint64_t m = S.to_ullong();
    EPPA_CHECK((S&all_vertices())==S && (m>>6)<dense.size());
    return (dense[m >> 6] >> (m & 63)) & 1ULL;
  }
  bool insert(const subgraph &S) {
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
    if(use_compact32) {
      EPPA_CHECK((S&all_vertices())==S);
      return compact32.insert(static_cast<uint32_t>(S.to_ullong()));
    }
#endif
    if (dense.empty())
      return sparse.insert(S).second;
    uint64_t m = S.to_ullong(), mask = 1ULL << (m & 63);
    EPPA_CHECK((S&all_vertices())==S && (m>>6)<dense.size());
    uint64_t &word = dense[m >> 6];
    if (word & mask)
      return false;
    word |= mask;
    ++nseen;
    return true;
  }
  size_t size() const {
#ifdef EPPA_EXPERIMENTAL_COMPACT_CACHE
    if(use_compact32)return compact32.size();
#endif
    return dense.empty() ? sparse.size() : nseen;
  }
};


size_t nwill_extend = 0;
size_t nfailed = 0;
size_t skip1 = 0;
size_t skip2 = 0;
std::vector<subgraph> raw_failures;
bool collect_obstacles=false;
std::vector<std::pair<int,int>> failing_map;
std::vector<std::vector<std::pair<int,int>>> raw_failure_maps;

#ifdef EPPA_PROFILE_SEARCH
using ProfileClock=std::chrono::steady_clock;
const auto profile_started=ProfileClock::now();
auto profile_last=profile_started;
std::array<double,4> profile_seconds{};
std::array<uint64_t,4> profile_calls{};
size_t profile_found=0,profile_candidates=0;
uint64_t profile_partial_nodes=0, profile_support_pruned=0, profile_support_leaves=0;
void report_search_profile(bool force=false) {
  const auto now=ProfileClock::now();
  if(!force && std::chrono::duration<double>(now-profile_last).count()<0.75)return;
  profile_last=now;
  std::fprintf(stderr,
    "EPPA_SEARCH_PROFILE {\"elapsed_seconds\":%.6f,\"check_seconds\":%.6f,\"failed_subset_seconds\":%.6f,\"positive_orbit_seconds\":%.6f,\"negative_orbit_seconds\":%.6f,\"checks\":%llu,\"subset_checks\":%llu,\"positive_calls\":%llu,\"negative_calls\":%llu,\"partial_nodes\":%llu,\"support_pruned\":%llu,\"support_leaves\":%llu,\"found\":%zu,\"candidates\":%zu,\"failed_orbits\":%zu,\"cache_hits\":%zu}\n",
    std::chrono::duration<double>(now-profile_started).count(),
    profile_seconds[0],profile_seconds[1],profile_seconds[2],profile_seconds[3],
    static_cast<unsigned long long>(profile_calls[0]),
    static_cast<unsigned long long>(profile_calls[1]),
    static_cast<unsigned long long>(profile_calls[2]),
    static_cast<unsigned long long>(profile_calls[3]),
    static_cast<unsigned long long>(profile_partial_nodes),
    static_cast<unsigned long long>(profile_support_pruned),
    static_cast<unsigned long long>(profile_support_leaves),
    profile_found,profile_candidates,nfailed,nwill_extend);
  profile_extension_snapshot();
}
struct ProfileScope {
  int phase;
  ProfileClock::time_point start;
  explicit ProfileScope(int p):phase(p),start(ProfileClock::now()){++profile_calls[p];}
  ~ProfileScope(){
    profile_seconds[phase]+=std::chrono::duration<double>(ProfileClock::now()-start).count();
    report_search_profile();
  }
};
#define EPPA_MEASURE(phase) ProfileScope phase_timer(phase)
#else
#define EPPA_MEASURE(phase) ((void)0)
#endif

#ifdef EPPA_EXPERIMENTAL_SMALL_GROUP
SmallAutomorphismIndex small_group_index;
void init_small_group_index() {
  // init_solver_group has already supplied the FULL ambient group,
  // not an unverified subgroup supplied by the user.
  if(g.nvertices>64)return;
  const auto& gens=!automorphisms.empty()?automorphisms:generators;
#ifndef EPPA_SMALL_GROUP_CAP
#define EPPA_SMALL_GROUP_CAP 512
#endif
  constexpr size_t cap=EPPA_SMALL_GROUP_CAP;
  static_assert(cap>=1&&cap<=4096,"unsupported small group index cap");
  if(!automorphisms.empty()&&automorphisms.size()>cap)return;
  std::vector<std::vector<int>> perms;
  for(const auto& gen:gens) {
    std::vector<int> p;
    for(int u=0;u<g.nvertices;++u)p.push_back(gen.image(u));
    perms.push_back(std::move(p));
  }
  const bool ok=small_group_index.build(g.nvertices,perms,cap);
  std::fprintf(stderr,"EPPA_SMALL_GROUP_INDEX {\"active\":%s,\"order\":%zu,\"cap\":%zu}\n",
    ok?"true":"false",small_group_index.order(),cap);
}
#endif

inline bool check_ambient_extension(const vertex_map& m) {
#ifdef EPPA_EXPERIMENTAL_SMALL_GROUP
  if(small_group_index.ready()) {
    const bool result=small_group_index.extends(m);
#ifdef EPPA_PROFILE_SEARCH
    ++profile_extension_calls;
#endif
#ifdef EPPA_SANITY
    if(g.nvertices<=12)EPPA_REQUIRE(result==extends_to_automorphism(m));
#endif
    return result;
  }
#endif
  return extends_to_automorphism(m);
}

template <bool prune>
bool check_extension_property_rec(
    const subgraph &H, FixedVector<int, max_vertices> &H_vertices,
    vertex_map &m, int idx,
    const FoundSubgraphs &found,
    const std::array<int,max_vertices> &classes) {
#ifdef EPPA_PROFILE_SEARCH
  if ((++profile_partial_nodes & ((uint64_t{1}<<18)-1))==0) report_search_profile();
#endif
  bool extends = false;
  for (int i = idx - 1; i >= 0; i--) {
    int v = H_vertices[i];
    if (m.mapped[v])
      continue;
    subgraph tried;
    for (int target : H_vertices) {
      if (m.used[target])
        continue;
      // Every transposition within a class extends to an ambient
      // automorphism fixing all other vertices of H. Two still-unused
      // targets in the class are interchangeable in the entire subtree.
      if constexpr (prune) {
        const int c = classes[target];
        if (tried[c]) continue;
        tried.set(c);
      }
      if (m.can_extend(v, target)) {
        m.add(v, target);
        extends = check_extension_property_rec<prune>(H, H_vertices, m, i, found, classes);
        m.pop();
        if (!extends)
          return false;
      }
    }
    // Partial automorphisms avoiding H_vertices.back() already extend by the
    // BFS induction hypothesis; at the root we must force mapping new_vertex.
    if (idx == static_cast<int>(H_vertices.size()))
      break;
  }

  if (!extends) {
    subgraph combined = m.mapped | m.used;
    // In transitive mode all verified candidates in `found` contain vertex 0
    // (or are stored via optimization_willextend2), so only canonicalize to
    // vertex 0 when H itself contains 0.
    if (H[0])
      combined[0] = 1;
    bool ok = false;
    if (optimization_willextend && found.contains(combined)) {
      ok = true;
      nwill_extend++;
    } else {
      ok = check_ambient_extension(m);
    }
    if (!ok && !optimization_willextend &&
        found.contains(combined)) {
      std::abort();
    }
    if(!ok&&collect_obstacles)failing_map.assign(m.begin(),m.end());
    return ok;
  }
  return true;
}

#ifdef EPPA_EXPERIMENTAL_COVER_SUPPORT
// Only used by the exact BFS, after rejecting every known failed subset.
// At this stage each proper subset of H is EPPA: H-v was verified;
// smaller negative subsets containing v contain a recorded minimal
// obstruction, which the breadth-first level invariant has already
// discovered (with all ambient images).
//
// Thus a nonextendible partial isomorphism of H MUST have union of
// domain and image equal to H. By inversion it can be assumed to map
// the new vertex. Enumerate in decreasing source order as before,
// but skip branches which cannot cover H and test only full-support
// leaves. A full-support map extends iff all of its maximal extensions
// in this search tree do. For a skipped source not yet in the support,
// a distinct remaining source must map to it: the cardinality test is
// a necessary condition for any full-support descendant.
//
// The existing target symmetry remains safe: postcompose with a
// verified ambient transposition fixing used targets. A hypothetical
// bad map stays bad, so its support in H must still be full.
static_assert(optimization_failed && optimization_found &&
              optimization_found2 && optimization_found_in_candidates,
              "support pruning requires the exact level-ordered BFS");
template <bool prune>
bool check_cover_rec(uint64_t H, uint64_t sources, vertex_map &m,
                     int forced, const std::array<int,max_vertices>& classes) {
#ifdef EPPA_PROFILE_SEARCH
  if ((++profile_partial_nodes & ((uint64_t{1}<<18)-1))==0) report_search_profile();
#endif
  const uint64_t used=m.used.to_ullong();
  const uint64_t missing=H&~(m.mapped.to_ullong()|used);
  const uint64_t targets=H&~used;
  bool child=false;
  while(sources) {
    if (__builtin_popcountll(missing&~sources)>__builtin_popcountll(sources)) {
#ifdef EPPA_PROFILE_SEARCH
      ++profile_support_pruned;
#endif
      break;
    }
    const int v=forced>=0?forced:63-__builtin_clzll(sources);
    const uint64_t bit=uint64_t{1}<<v;
    EPPA_CHECK(sources&bit);
    sources&=~bit;
    uint64_t allowed=targets;
    const uint64_t adj=g.adjacency64(v);
    for(const auto &e:m)
      allowed&=((adj>>e.first)&1)?g.adjacency64(e.second):~g.adjacency64(e.second);
    uint64_t tried=0;
    while(allowed) {
      const int t=__builtin_ctzll(allowed);
      allowed&=allowed-1;
      if constexpr(prune) {
        const uint64_t cls=uint64_t{1}<<classes[t];
        if(tried&cls)continue;
        tried|=cls;
      }
      // A skipped source that is not covered must still be an image.
      const uint64_t must_image=missing&~(sources|bit|(uint64_t{1}<<t));
      if(__builtin_popcountll(must_image)>__builtin_popcountll(sources)) {
#ifdef EPPA_PROFILE_SEARCH
        ++profile_support_pruned;
#endif
        continue;
      }
      m.add(v,t);child=true;
      const bool ok=check_cover_rec<prune>(H,sources,m,-1,classes);
      m.pop();
      if(!ok)return false;
    }
    if(forced>=0)break;
  }
  if(child||missing)return true;
#ifdef EPPA_PROFILE_SEARCH
  ++profile_support_leaves;
#endif
  const bool ok=check_ambient_extension(m);
  if(!ok&&collect_obstacles)failing_map.assign(m.begin(),m.end());
  return ok;
}

template<bool prune>
bool check_cover(const subgraph &H, int new_vertex,
                 FixedVector<int,max_vertices>& H_vertices,
                 vertex_map& m, const FoundSubgraphs& found,
                 const std::array<int,max_vertices>& classes) {
  const bool answer=check_cover_rec<prune>(H.to_ullong(),H.to_ullong(),m,new_vertex,classes);
#ifdef EPPA_SANITY
  EPPA_REQUIRE(m.size()==0);
  if(g.nvertices<=10) {
    auto saved_failure=failing_map;
    auto old_count=nwill_extend;
    EPPA_REQUIRE(answer==check_extension_property_rec<false>(
        H,H_vertices,m,static_cast<int>(H_vertices.size()),found,classes));
    nwill_extend=old_count;
    failing_map=std::move(saved_failure);
  }
#else
  (void)H_vertices;(void)found;
#endif
  return answer;
}
#endif

bool check_extension_property(
    const subgraph &H, int new_vertex,
    const FoundSubgraphs &found) {
  EPPA_MEASURE(0);
  FixedVector<int, max_vertices> H_vertices;
  bool seen = false;
  for (int i = 0; i < g.nvertices; i++) {
    if (i != new_vertex && H[i]) {
      H_vertices.push_back(i);
      seen = true;
    }
  }
  EPPA_REQUIRE(seen && H[new_vertex]);
  H_vertices.push_back(new_vertex);

  vertex_map current_map;
  // Twin vertices in the candidate need not be twins in the host.
  // Only merge them after an exact test that their transposition fixing
  // the remaining selected vertices extends to a host automorphism.
  // Transpositions along a connected class generate its full symmetric
  // group, so the relation is transitive and representative tests suffice.
  std::array<int,max_vertices> classes{};
#ifndef EPPA_NO_TARGET_SYMMETRY
  bool pruning = false;
  if (g.nvertices <= 64 && H_vertices.size() >= 6) {
    const uint64_t S = H.to_ullong();
    for (int u : H_vertices) classes[u] = u;
    for (int u : H_vertices) {
      if (classes[u] != u) continue;
      for (int v : H_vertices) {
        if (u == v || classes[v] != v) continue;
        const uint64_t endpoints = (uint64_t{1} << u) | (uint64_t{1} << v);
        if ((g.adjacency64(u) ^ g.adjacency64(v)) & S & ~endpoints)
          continue;
        vertex_map p;
        for (int x : H_vertices) p.add(x, x == u ? v : (x == v ? u : x));
        if (check_ambient_extension(p)) {
          classes[v] = u;
          pruning = true;
        }
      }
    }
  }
  if (pruning) {
#ifdef EPPA_EXPERIMENTAL_COVER_SUPPORT
    if(g.nvertices<=64)return check_cover<true>(H,new_vertex,H_vertices,current_map,found,classes);
#endif
    bool answer=check_extension_property_rec<true>(H,H_vertices,current_map,
        static_cast<int>(H_vertices.size()),found,classes);
#ifdef EPPA_SANITY
    EPPA_REQUIRE(current_map.size()==0);
    if(g.nvertices<=12) {
      auto old_count=nwill_extend;
      EPPA_REQUIRE(answer==check_extension_property_rec<false>(H,H_vertices,current_map,
        static_cast<int>(H_vertices.size()),found,classes));
      nwill_extend=old_count;
    }
#endif
    return answer;
  }
#endif
#ifdef EPPA_EXPERIMENTAL_COVER_SUPPORT
  if(g.nvertices<=64)return check_cover<false>(H,new_vertex,H_vertices,current_map,found,classes);
#endif
  return check_extension_property_rec<false>(H, H_vertices, current_map,
      static_cast<int>(H_vertices.size()), found, classes);
}

void add_candidate(std::vector<subgraph> &candidates, const subgraph &sg,
                   FoundSubgraphs &found, size_t idx,
                   bool transitive) {
  EPPA_MEASURE(2);
  bool exists = !found.insert(sg);
  if (optimization_found_in_candidates && exists)
    return;
  candidates.push_back(sg);
  std::fprintf(
      stderr,
      "Adding candidate with %zu vertices (overall %zu, extends %zu; failed "
      "%zu; skipped because subset failed %zu+%zu, will_extend %zu found size "
      "%zu)\n",
      sg.count(), candidates.size(), idx, nfailed, skip1, skip2,
      nwill_extend, found.size());

  if (!automorphisms.empty()) {
    for (const auto &aut : automorphisms) {
      subgraph image = apply_automorphism(sg, aut);
      if (!transitive || image[0] || optimization_willextend2)
        found.insert(image);
    }
  } else {
    std::vector<subgraph> sg_maps = expand_orbit(sg);
    for (const auto &image : sg_maps) {
      if (!transitive || image[0] || optimization_willextend2)
        found.insert(image);
    }
    std::fprintf(stderr, "%i images\n", static_cast<int>(sg_maps.size()));
  }
#ifdef EPPA_PROFILE_SEARCH
  profile_found=found.size();profile_candidates=candidates.size();
#endif
}

void record_failure(const subgraph &current,
                    std::unordered_set<subgraph, SubgraphHash> &failed,
                    std::array<std::vector<subgraph>, max_vertices> &failed_by_vertex) {
  EPPA_MEASURE(3);
  EPPA_REQUIRE(current.count()>=2);
  nfailed++;
  std::fprintf(stderr, "New failed subgraph: ");
  for (int j = 0; j < g.nvertices; j++)
    if (current[j])
      std::fprintf(stderr, " %i", j);
  std::fprintf(stderr, "\n");

  raw_failures.push_back(current);
  if(collect_obstacles) {
    subgraph support;
    for(const auto &p:failing_map){support.set(p.first);support.set(p.second);}
    EPPA_REQUIRE(support==current);
    raw_failure_maps.push_back(failing_map);
  }

  if (failed.find(current) == failed.end()) {
    int nnew = 0;
    std::vector<subgraph> orbit = expand_orbit(current);
    for (const auto &img : orbit) {
      if (failed.insert(img).second) {
        nnew++;
        for (int u = 0; u < g.nvertices; u++) {
          if (img[u])
            failed_by_vertex[u].push_back(img);
        }
      }
    }
    std::fprintf(stderr, "Inserted %i duplicates\n", nnew);
  } else if (optimization_failed) {
    std::abort();
  }
}

bool contains_failed_subset(
    const subgraph &current, int new_v,
    const std::array<char, max_vertices> &vertices, int nv,
    const std::unordered_set<subgraph, SubgraphHash> &failed,
    const std::array<std::vector<subgraph>, max_vertices> &failed_by_vertex) {
  EPPA_MEASURE(1);
  if (failed.empty() || failed_by_vertex[new_v].empty())
    return false;

  // Use subset bitmask hash lookups when 2^nv is small relative to failed_by_vertex[new_v],
  // and switch cleanly to bitwise containment scan for larger nv (avoids any nv < 63 limit).
  if (nv <= 12 && (1ULL << nv) < failed_by_vertex[new_v].size()) {
    for (uint64_t m = 1; m < (1ULL << nv); m++) {
      subgraph s;
      s[new_v] = 1;
      for (int b = 0; b < nv; b++) {
        if (m & (1ULL << b))
          s[vertices[b]] = 1;
      }
      if (failed.find(s) != failed.end()) {
        return true;
      }
    }
    return false;
  }

  for (const auto &f : failed_by_vertex[new_v]) {
    if ((f & current) == f) {
      return true;
    }
  }
  return false;
}

void find_subgraphs_bfs(
    std::vector<subgraph> &candidates,
    std::unordered_set<subgraph, SubgraphHash> &failed,
    std::array<std::vector<subgraph>, max_vertices> &failed_by_vertex,
    FoundSubgraphs &found, bool transitive) {
  for (std::size_t i = 0; i < candidates.size(); i++) {
    subgraph current = candidates[i];
    int v = 0;
    std::array<char, max_vertices> vertices{};
    int nv = 0;

    for (int j = 0; j < g.nvertices; j++) {
      if (current[j]) {
        if (!optimization_found_in_candidates)
          v = j + 1;
        vertices[nv++] = static_cast<char>(j);
      }
    }

    for (; v < g.nvertices; v++) {
      if (optimization_found_in_candidates && current[v])
        continue;

      current[v] = 1;

      bool skip_failed =
          (optimization_failed && failed.find(current) != failed.end());
      bool skip_found =
          (optimization_found && found.contains(current));

      EPPA_REQUIRE(!skip_failed || !skip_found);
      if (!skip_failed && !skip_found && !failed.empty()) {
        if (contains_failed_subset(current, v, vertices, nv, failed,
                                   failed_by_vertex)) {
          skip_failed = true;
          skip2++;
        }
      } else {
        skip1++;
      }

      if (optimization_failed && skip_failed)
        ;
      else if (optimization_found2 && skip_found)
        ;
      else if ((optimization_found && skip_found) ||
               check_extension_property(current, v, found)) {
        if (skip_failed)
          std::abort();
        add_candidate(candidates, current, found, i,
                      transitive);
      } else {
        if (skip_found)
          std::abort();
        record_failure(current, failed, failed_by_vertex);
      }
      current[v] = 0;
    }
  }
}

// Every positive ambient orbit is represented among the BFS candidates.
// A type is strict iff no positive selection has that abstract type.
std::vector<int> selection_degrees(const subgraph&S) {
  std::vector<int> ds;
  for(int i=0;i<g.nvertices;++i)if(S[i]){
    int d=0;for(int j=0;j<g.nvertices;++j)if(S[j]&&g.is_edge(i,j))++d;
    ds.push_back(d);
  }
  std::sort(ds.begin(),ds.end());return ds;
}
#ifdef EPPA_WITH_NAUTY
std::string canonical_selection(const subgraph&S) {
  std::vector<int> v;
  for(int i=0;i<g.nvertices;++i)if(S[i])v.push_back(i);
  const int n=static_cast<int>(v.size());
  std::vector<std::pair<int,int>> edges;
  for(int i=0;i<n;++i)for(int j=0;j<i;++j)
    if(g.is_edge(v[i],v[j]))edges.emplace_back(j,i);
  const auto result=eppa_nauty_info(n,edges);
  EPPA_REQUIRE(!result.empty()&&result[0].size()==v.size());
  const auto&p=result[0];std::vector<bool>seen(n);
  for(int i:p){EPPA_REQUIRE(i>=0&&i<n&&!seen[i]);seen[i]=true;}
  std::string s;
  if(n<=62)s+=char(n+63);
  else {s+='~';s+=char(63+(n>>12));s+=char(63+((n>>6)&63));s+=char(63+(n&63));}
  int bits=0,acc=0;
  for(int j=1;j<n;++j)for(int i=0;i<j;++i){
    acc=2*acc+g.is_edge(v[p[i]],v[p[j]]);
    if(++bits==6){s+=char(acc+63);bits=acc=0;}
  }
  if(bits)s+=char(63+(acc<<(6-bits)));
  return s;
}
#else
bool abstract_iso_rec(const std::vector<int>&A,const std::vector<int>&B,
                      const std::vector<int>&da,const std::vector<int>&db,
                      size_t k,std::vector<int>&p,subgraph used) {
  if(k==A.size())return true;
  for(size_t i=0;i<B.size();++i)if(!used[i]&&da[k]==db[i]){
    bool ok=true;
    for(size_t j=0;j<k;++j)if(g.is_edge(A[k],A[j])!=g.is_edge(B[i],B[p[j]])){ok=false;break;}
    if(ok){p[k]=static_cast<int>(i);used.set(i);
      if(abstract_iso_rec(A,B,da,db,k+1,p,used))return true;
      used.reset(i);
    }
  }
  return false;
}
bool abstract_iso(const subgraph&A,const subgraph&B) {
  std::vector<int>X,Y,dx,dy;
  for(int i=0;i<g.nvertices;++i){if(A[i])X.push_back(i);if(B[i])Y.push_back(i);}
  if(X.size()!=Y.size())return false;
  for(int u:X){int d=0;for(int v:X)if(g.is_edge(u,v))++d;dx.push_back(d);}
  for(int u:Y){int d=0;for(int v:Y)if(g.is_edge(u,v))++d;dy.push_back(d);}
  std::vector<int> p(X.size(),-1);return abstract_iso_rec(X,Y,dx,dy,0,p,{});
}
#endif
std::vector<ObstacleRecord> collect_minimal_obstacles(const std::vector<subgraph>&candidates) {
  EPPA_REQUIRE(raw_failures.size()==raw_failure_maps.size());
  std::vector<ObstacleRecord> result;
  std::map<std::vector<int>,std::vector<size_t>> targets;
  std::set<size_t> sizes;
  for(size_t i=0;i<raw_failures.size();++i) {
    ObstacleRecord o;o.selection=raw_failures[i];o.partial=raw_failure_maps[i];
#ifdef EPPA_WITH_NAUTY
    o.canonical_graph6=canonical_selection(o.selection);
#endif
    targets[selection_degrees(o.selection)].push_back(result.size());
    sizes.insert(o.selection.count());result.push_back(std::move(o));
  }
  for(const auto&S:candidates) {
    if(!sizes.count(S.count()))continue;
    auto it=targets.find(selection_degrees(S));if(it==targets.end())continue;
    bool unresolved=false;
    for(size_t i:it->second)if(result[i].strict)unresolved=true;
    if(!unresolved)continue;
#ifdef EPPA_WITH_NAUTY
    const auto type=canonical_selection(S);
#endif
    for(size_t i:it->second) {
      auto&o=result[i];if(!o.strict)continue;
#ifdef EPPA_WITH_NAUTY
      const bool equal=type==o.canonical_graph6;
#else
      const bool equal=abstract_iso(S,o.selection);
#endif
      if(equal){o.strict=false;o.positive_copy=S;}
    }
  }
  return result;
}

std::vector<subgraph> find_maximal_extension_subgraphs(
    std::unordered_set<subgraph, SubgraphHash> *failed_out = nullptr,
    std::vector<ObstacleRecord>* obstacles_out=nullptr) {
  std::vector<subgraph> candidates;
  std::unordered_set<subgraph, SubgraphHash> failed;
  std::array<std::vector<subgraph>, max_vertices> failed_by_vertex;
  FoundSubgraphs found(g.nvertices);

  const std::vector<vertex_map> &gens_ref =
      !automorphisms.empty() ? automorphisms : generators;
  bool transitive = is_group_transitive(gens_ref, g.nvertices);
  if (transitive) {
    subgraph initial;
    initial[0] = 1;
    add_candidate(candidates, initial, found, 0, true);
  } else {
    std::vector<int> orbit_reps = compute_vertex_orbits(gens_ref, g.nvertices);
    std::fprintf(stderr,
                 "Warning: graph is non-transitive (%zu vertex orbits); "
                 "seeding all orbit representatives.\n",
                 orbit_reps.size());
    for (int rep : orbit_reps) {
      subgraph initial;
      initial[rep] = 1;
      add_candidate(candidates, initial, found, 0, false);
    }
  }

  find_subgraphs_bfs(candidates, failed, failed_by_vertex, found, transitive);
#ifdef EPPA_PROFILE_SEARCH
  report_search_profile(true);
#endif

  // EPPA is hereditary. Consequently S is inclusion-maximal iff no
  // one-vertex extension is EPPA. The completed BFS cache contains every
  // such verified extension of each candidate: in transitive mode all
  // candidates contain 0, and add_candidate inserts every orbit image
  // containing 0; in non-transitive mode all orbit images are stored.
  // Every candidate is already an ambient orbit representative, by the
  // found-cache test before insertion. No repeated orbit traversal or
  // pairwise maximality filter is necessary. Preserve candidate order
  // for the existing manuscript figure scripts.
  static_assert(optimization_found && optimization_found2 &&
                optimization_found_in_candidates,
                "direct maximality requires orbit-pruned exhaustive BFS");
  std::vector<subgraph> unique_maximal;
  for (const auto &sg : candidates) {
    bool is_maximal = true;
    for (int v = 0; v < g.nvertices; ++v) {
      if (sg[v])
        continue;
      subgraph next = sg;
      next.set(v);
      if (found.contains(next)) {
        is_maximal = false;
        break;
      }
    }
    if (is_maximal)
      unique_maximal.push_back(sg);
  }
  std::fprintf(stderr,
               "%i true unique maximal subgraphs found (up to automorphism)\n",
               static_cast<int>(unique_maximal.size()));

  if(obstacles_out)*obstacles_out=collect_minimal_obstacles(candidates);
  if (failed_out)
    *failed_out = std::move(failed);
  return unique_maximal;
}

void emit_failure_analysis(
    const std::unordered_set<subgraph, SubgraphHash> &failed_set,
    const std::string &base_filename, const std::string &graph_label,
    const std::vector<int> &block_system, int best_n) {
  if (raw_failures.empty())
    return;

  std::fprintf(stderr, "\n--- Failure analysis ---\n");
  std::fprintf(stderr, "%i raw failure representatives collected\n",
               static_cast<int>(raw_failures.size()));

  // 1. Minimal failures: no proper subset of size >= 2 lies in failed_set
  std::vector<subgraph> minimal_failures;
  for (const auto &F : raw_failures) {
    bool is_minimal = true;
    std::vector<int> fverts;
    for (int j = 0; j < g.nvertices; j++)
      if (F[j])
        fverts.push_back(j);

    for (int r = 0; r < static_cast<int>(fverts.size()) && is_minimal; r++) {
      subgraph sub = F;
      sub[fverts[r]] = 0;
      if (sub.count() >= 2 && failed_set.count(sub)) {
        is_minimal = false;
      }
    }
    if (is_minimal)
      minimal_failures.push_back(F);
  }
  std::fprintf(stderr, "%i minimal failures (before dedup)\n",
               static_cast<int>(minimal_failures.size()));

  // 2. Deduplicate minimal failures up to Aut(G)
  std::vector<subgraph> unique_failures;
  for (const auto &F : minimal_failures) {
    bool is_dup = false;
    for (const auto &existing : unique_failures) {
      if (in_same_orbit(existing, F)) {
        is_dup = true;
        break;
      }
    }
    if (!is_dup)
      unique_failures.push_back(F);
  }
  std::fprintf(stderr, "%i unique minimal failure classes\n",
               static_cast<int>(unique_failures.size()));

  // 3. Emit SVG + metadata + strict-forbidden-subgraph analysis
  int fail_count = 0;
  for (const auto &F : unique_failures) {
    fail_count++;
    std::vector<int> fnodes;
    for (int j = 0; j < g.nvertices; j++)
      if (F[j])
        fnodes.push_back(j);

    std::fprintf(stderr, "Failure %i: %i vertices [", fail_count,
                 static_cast<int>(fnodes.size()));
    for (int j : fnodes)
      std::fprintf(stderr, " %i", j);
    std::fprintf(stderr, " ]\n");
    std::fprintf(stderr, "  graph6: ");
    output_graph6(stderr, F, false);

    auto embeddings = find_isomorphic_embeddings(F, g);
    size_t failed_embeddings = 0;
    for (const auto &emb : embeddings) {
      // A different embedding can contain a smaller minimal obstruction.
      if (failed_set.count(emb) ||
          std::any_of(failed_set.begin(),failed_set.end(),
                      [&](const subgraph &F){return (F&emb)==F;}))
        ++failed_embeddings;
    }
    bool is_forbidden = !embeddings.empty() && failed_embeddings==embeddings.size();
    std::fprintf(stderr, "  Forbidden Subgraph Analysis:\n");
    std::fprintf(stderr,
                 "    - Found %zu isomorphic embeddings in the whole graph.\n",
                 embeddings.size());
    std::fprintf(stderr, "    - %zu/%zu embeddings fail EPPA.\n",
                 failed_embeddings, embeddings.size());
    std::fprintf(stderr,
                 is_forbidden
                     ? "    - RESULT: This is a strict forbidden subgraph.\n"
                     : "    - RESULT: Not a strict forbidden subgraph.\n");

    std::vector<subgraph> variants = expand_orbit(F);
    struct VariantScore {
      subgraph sg;
      double score;
    };
    std::vector<VariantScore> scored;
    scored.reserve(variants.size());
    for (const auto &v : variants)
      scored.push_back({v, calculate_score(v)});
    std::sort(scored.begin(), scored.end(),
              [](const VariantScore &a, const VariantScore &b) {
                return a.score < b.score;
              });

    int limit = std::min(static_cast<int>(scored.size()), best_n);
    for (int n = 0; n < limit; n++) {
      const subgraph &H = scored[n].sg;
      char suffix_buf[32];
      std::snprintf(suffix_buf, sizeof(suffix_buf), "_v%03d", n + 1);
      std::string suffix(suffix_buf);

      output_svg(H, fail_count, base_filename + "_failure", graph_label,
                 block_system, suffix);

      char num_buf[32];
      std::snprintf(num_buf, sizeof(num_buf), "%03d", fail_count);
      std::string meta_filename =
          base_filename + "_failure_" + num_buf + suffix + ".txt";
      std::ofstream meta_out(meta_filename);
      if (!meta_out) throw std::runtime_error("cannot write "+meta_filename);
      {
        std::vector<int> nodes;
        for (int v = 0; v < g.nvertices; v++)
          if (H[v])
            nodes.push_back(v);
        int edge_count = 0;
        std::vector<int> degrees;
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

        meta_out << "Label: failure, minimal\n";
        meta_out << "Type: minimal-failure\n";
        meta_out << "Vertices: " << nodes.size() << "\n";
        meta_out << "Edges: " << edge_count << "\n";
        meta_out << "Degrees:";
        for (int d : degrees)
          meta_out << " " << d;
        meta_out << "\n";
        meta_out << "Graph6: " << to_graph6(H, false) << "\n";
        meta_out << "ComplementGraph6: " << to_graph6(H, true) << "\n";
        meta_out << "VertexSet:";
        for (int v : nodes)
          meta_out << " " << v;
        meta_out << "\n";
        meta_out << "NumVariants: " << variants.size() << "\n";
        meta_out << "ForbiddenEmbeddings: " << embeddings.size() << "\n";
        meta_out << "ForbiddenFailed: " << failed_embeddings << "\n";
        meta_out << "IsStrictForbidden: " << (is_forbidden ? "true" : "false")
                 << "\n";

        subgraph full_graph;
        for (int i = 0; i < g.nvertices; i++)
          full_graph[i] = 1;
        int g_edges = 0;
        for (int i = 0; i < g.nvertices; i++)
          for (int j = i + 1; j < g.nvertices; j++)
            if (g.is_edge(i, j))
              g_edges++;
        meta_out << "GraphEdges: " << g_edges << "\n";
        meta_out << "GraphGraph6: " << to_graph6(full_graph, false) << "\n";
        meta_out.close();
        if(!meta_out)throw std::runtime_error("failed writing "+meta_filename);
      }
    }
  }
}

void print_help(const char *progname) {
  std::printf("Usage: %s [options] <graph_file_or_g6> [<generators_file>]\n",
              progname);
  std::printf("Options:\n");
  std::printf("  --format gap|new|g6  Input format (default: gap)\n");
  std::printf("  --base <name>        Base filename for output files (default: "
              "subgraph)\n");
  std::printf("  --half               Only output subgraphs with at least n/2 "
              "vertices\n");
  std::printf("  --best <n>           Output top n variants for each subgraph "
              "based on score\n");
  std::printf("  --width <w>          Rescale coordinates so graph spans "
              "width w\n");
  std::printf("  -n, --no-blocks      Disable block-system visualization in "
              "SVG output\n");
  std::printf("  --threshold a/b      Require at least ceil(a*n/b) vertices\n");
  std::printf("  --json FILE          Write labelled maximal witness selections; no drawings by default\n");
  std::printf("  --svg                Also render legacy SVG and metadata with --json\n");
  std::printf("  --obstacles          Include all minimal EPPA obstacles and failing partial maps in JSON\n");
  std::printf("  --include-disconnected  Solve disconnected hosts (default in legacy mode)\n");
  std::printf("  --skip-disconnected     Skip disconnected hosts before group computation\n");
  std::printf("  --no-family-shortcuts  Use generic search instead of exact crown/C5-blowup rules\n");
  std::printf("  --help               Show this help\n");
}

} // namespace

int main(int argc, char **argv) try {
  std::string format = "gap";
  std::string base_filename = "subgraph";
  Occupancy occupancy;
  std::string json_path;
  bool draw = false, allow_disconnected = false, skip_disconnected = false;
  bool family_shortcuts = true;
  int best_n = 1;
  double target_width = 0.0;

  static struct option long_options[] = {
      {"format", required_argument, 0, 'f'},
      {"base", required_argument, 0, 'b'},
      {"half", no_argument, 0, 'H'},
      {"threshold", required_argument, 0, 'T'},
      {"json", required_argument, 0, 'J'},
      {"svg", no_argument, 0, 'S'},
      {"obstacles", no_argument, 0, 'O'},
      {"no-family-shortcuts", no_argument, 0, 'F'},
      {"include-disconnected", no_argument, 0, 'D'},
      {"skip-disconnected", no_argument, 0, 'd'},
      {"best", required_argument, 0, 'B'},
      {"width", required_argument, 0, 'w'},
      {"no-blocks", no_argument, 0, 'n'},
      {"help", no_argument, 0, 'h'},
      {0, 0, 0, 0}};

  int opt = 0;
  while ((opt = getopt_long(argc, argv, "f:b:HT:J:SOFDdB:w:nh", long_options, nullptr)) !=
         -1) {
    switch (opt) {
    case 'f':
      format = optarg;
      break;
    case 'b':
      base_filename = optarg;
      break;
    case 'H':
      occupancy.set("1/2");
      break;
    case 'T':
      try { occupancy.set(optarg); }
      catch (const std::exception& e) {
        std::cerr << e.what() << "\n"; return 1;
      }
      break;
    case 'J': json_path = optarg; if(json_path.empty())throw std::runtime_error("empty JSON output path"); break;
    case 'S': draw = true; break;
    case 'O': collect_obstacles = true; break;
    case 'F': family_shortcuts = false; break;
    case 'D': allow_disconnected = true; break;
    case 'd': skip_disconnected = true; break;
    case 'B':
      { size_t end=0; best_n=std::stoi(optarg,&end);
        if(end!=std::string(optarg).size()||best_n<=0)throw std::runtime_error("--best requires a positive integer"); }
      break;
    case 'w':
      { size_t end=0; target_width=std::stod(optarg,&end);
        if(end!=std::string(optarg).size()||!valid_coordinate(target_width)||target_width<=0)
          throw std::runtime_error("--width requires a positive finite coordinate range"); }
      break;
    case 'n':
      show_blocks = false;
      break;
    case 'h':
      print_help(argv[0]);
      return 0;
    default:
      print_help(argv[0]);
      return 1;
    }
  }

  if (optind >= argc) {
    print_help(argv[0]);
    return 1;
  }

  std::string graph_input = argv[optind++];
  if (format == "new")
    make_from_file_new(graph_input);
  else if (format == "g6")
    make_from_file_g6(graph_input);
  else if (format == "gap")
    make_from_file_gap(graph_input);
  else {
    std::fprintf(stderr, "Error: unknown --format '%s' (expected gap|new|g6)\n",
                 format.c_str());
    return 1;
  }

  if(argc-optind>1)throw std::runtime_error("unexpected positional arguments");
  if(skip_disconnected&&allow_disconnected)throw std::runtime_error("conflicting disconnected-host options");
  if(draw&&json_path.empty())throw std::runtime_error("--svg requires --json (legacy mode already draws)");
  if(collect_obstacles&&json_path.empty())throw std::runtime_error("--obstacles requires --json");
  validate_host();
  if(draw&&!g.has_coords)throw std::runtime_error("SVG requires vertex coordinates (use new or g6 format)");
  rescale_coords_to_width(target_width);
  validate_host();
  const bool supplied=optind<argc;
  if(supplied) read_generators(argv[optind]);

  if (g.nvertices == 0) {
    std::cerr << "Empty host is not supported\n"; return 1;
  }
  std::vector<ObstacleRecord> obstacles;
  auto *obstacle_output=collect_obstacles?&obstacles:nullptr;
  if ((skip_disconnected || (!json_path.empty() && !allow_disconnected)) &&
      !host_connected()) {
    write_witness_json(json_path, occupancy, "skipped_disconnected", "none", "none", {}, obstacle_output);
    std::cerr << "Disconnected host skipped\n";
    return 0;
  }
  if (!json_path.empty() && !draw &&
      (homogeneous_cluster(false) || homogeneous_cluster(true))) {
    write_witness_json(json_path, occupancy, "complete", "homogeneous-cluster", "none", {all_vertices()}, obstacle_output);
    return 0;
  }
  // The family formulas give all maximal orbits, not just a half witness.
  // Leave legacy figure/failure generation and explicit generator files alone.
  if (family_shortcuts && !collect_obstacles && !json_path.empty() && !draw && optind == argc) {
    if (auto result = exact_family_maxima()) {
      write_witness_json(json_path, occupancy, "complete", result->method,
                         "constructive", result->maximal);
      return 0;
    }
  }
  const std::string backend = init_solver_group(supplied);
#ifdef EPPA_EXPERIMENTAL_SMALL_GROUP
  init_small_group_index();
#endif

  std::unordered_set<subgraph, SubgraphHash> failed_set;
  auto maximal_subgraphs = find_maximal_extension_subgraphs(&failed_set,obstacle_output);

  write_witness_json(json_path, occupancy, "complete", "exact-bfs", backend, maximal_subgraphs, obstacle_output);
  if (!json_path.empty() && !draw) return 0;
  maximal_subgraphs.erase(std::remove_if(maximal_subgraphs.begin(), maximal_subgraphs.end(),
    [&](const subgraph& S){ return S.count() < static_cast<size_t>(occupancy.minimum()); }), maximal_subgraphs.end());
  const std::vector<vertex_map> &gens_for_label =
      !automorphisms.empty() ? automorphisms : generators;
  std::string graph_label = compute_graph_label(gens_for_label, g.nvertices);
  std::vector<int> block_system =
      find_block_system(gens_for_label, g.nvertices);

  report_host_summary(graph_label);
  emit_maximal_subgraphs(maximal_subgraphs, base_filename, graph_label,
                         block_system, false, best_n, /*emit_dot=*/json_path.empty());
  emit_failure_analysis(failed_set, base_filename, graph_label, block_system,
                        best_n);

  return 0;
} catch(const std::exception &e) {
  std::fprintf(stderr,"EPPA error: %s\n",e.what());
  return 1;
}
