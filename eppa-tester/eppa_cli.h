#ifndef EPPA_CLI_H
#define EPPA_CLI_H
#include "eppa_common.h"
#include "eppa_families.h"
#include <stdexcept>
#include <unistd.h>
#include <cerrno>
#include <sys/stat.h>

#ifdef EPPA_WITH_NAUTY
std::vector<std::vector<int>> eppa_nauty_generators(
    int n, const std::vector<std::pair<int,int>>& edges);
std::vector<std::vector<int>> eppa_nauty_info(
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

// A positive bounded membership test certifies the supplied group:
// every visited permutation is a product of validated supplied generators.
// On failure supplement by authoritative generators, never assume equality.
inline bool supplied_group_contains(const std::vector<vertex_map>& wanted) {
  const int n=g.nvertices;
  auto key=[&](const vertex_map &p) {
    std::string s(n,'\0');
    for(int i=0;i<n;++i)s[i]=static_cast<char>(p.image(i));
    return s;
  };
  std::unordered_set<std::string> missing;
  for(const auto &p:wanted)missing.insert(key(p));
  std::string identity(n,'\0');
  for(int i=0;i<n;++i)identity[i]=static_cast<char>(i);
  missing.erase(identity);
  std::vector<std::string> gens;
  for(const auto &p:generators) {
    auto s=key(p);missing.erase(s);gens.push_back(std::move(s));
  }
  if(missing.empty())return true;
  if(gens.empty())return false;
  constexpr size_t limit=100000;
  std::vector<std::string> todo{identity};
  std::unordered_set<std::string> seen{identity};
  for(size_t i=0;i<todo.size();++i)for(const auto &gen:gens) {
    std::string p(n,'\0');
    for(int j=0;j<n;++j)p[j]=gen[static_cast<unsigned char>(todo[i][j])];
    if(missing.erase(p)&&missing.empty())return true;
    if(seen.insert(p).second) {
      if(todo.size()>=limit)return false;
      todo.push_back(std::move(p));
    }
  }
  return false;
}

inline std::string init_solver_group(bool supplied) {
  automorphisms.clear();
  if(!supplied) generators.clear();
#ifdef EPPA_WITH_NAUTY
  std::vector<std::pair<int,int>> edges;
  for(int i=0;i<g.nvertices;++i)
    for(int j=i+1;j<g.nvertices;++j)
      if(g.is_edge(i,j))edges.emplace_back(i,j);
  std::vector<vertex_map> native;
  for(const auto &perm:eppa_nauty_generators(g.nvertices,edges)) {
    if(perm.size()!=static_cast<size_t>(g.nvertices))
      throw std::runtime_error("nauty permutation has wrong order");
    vertex_map m;
    for(int i=0;i<g.nvertices;++i) {
      int v=perm[i];
      if(v<0||v>=g.nvertices||m.used[v]||!m.can_extend(i,v))
        throw std::runtime_error("nauty returned invalid automorphism");
      m.add(i,v);
    }
    native.push_back(m);
  }
  if(supplied&&supplied_group_contains(native))return "nauty-verified-supplied";
  for(const auto &m:native) {
    bool duplicate=false;
    for(const auto &p:generators) {
      bool equal=true;
      for(int i=0;i<g.nvertices;++i) if(p.image(i)!=m.image(i)) {equal=false;break;}
      if(equal){duplicate=true;break;}
    }
    if(!duplicate)generators.push_back(m);
  }
  return supplied?"nauty-with-validated-hints":"nauty";
#else
  // A proper subgroup cannot certify completeness of the ambient orbit
  // list. Without nauty, recompute the full group; never silently trust [].
  find_all_automorphisms();
  EPPA_REQUIRE(!automorphisms.empty());
  if(supplied&&supplied_group_contains(automorphisms)) {
    automorphisms.clear();
    return "enumerated-verified-supplied";
  }
  generators.clear();
  return "enumerated-automorphisms";
#endif
}

inline void validate_host() {
  if(g.nvertices<1||g.nvertices>max_vertices)
    throw std::runtime_error("unsupported host order");
  if(g.has_coords) {
    EPPA_REQUIRE(g.coords.size()==static_cast<size_t>(g.nvertices));
    EPPA_REQUIRE(g.goodness.size()==g.coords.size());
    for(size_t i=0;i<g.coords.size();++i)
      if(!valid_coordinate(g.coords[i].x)||!valid_coordinate(g.coords[i].y)
         ||!std::isfinite(g.goodness[i])||g.goodness[i]<=0)
        throw std::runtime_error("invalid layout");
  }
#ifdef EPPA_SANITY
  for(int i=0;i<max_vertices;++i)for(int j=0;j<max_vertices;++j) {
    EPPA_REQUIRE(g.is_edge(i,j)==g.is_edge(j,i));
    if(i==j||i>=g.nvertices||j>=g.nvertices)EPPA_REQUIRE(!g.is_edge(i,j));
    if(i<64&&j<64) EPPA_REQUIRE(g.is_edge(i,j)==bool((g.adjacency64(i)>>j)&1));
  }
#endif
}

// An independent exhaustive oracle for the complete output, on small hosts.
// Enumerate all partial induced maps, and mark their domain/image unions
// whenever the *legacy* exact extension search says no. Then derive all
// literal maximal sets and independently quotient by the full group.
#ifdef EPPA_SANITY
inline void oracle_bad_sets(int u,vertex_map &p,std::vector<bool> &bad) {
  if(u==g.nvertices) {
    const auto S=(p.mapped|p.used).to_ullong();
    if(!bad[S]) {
      vertex_map ref=p;
      if(!extends_to_automorphism_rec(ref,0)) bad[S]=true;
    }
    return;
  }
  oracle_bad_sets(u+1,p,bad);
  for(int v=0;v<g.nvertices;++v) if(!p.used[v]&&p.can_extend(u,v)) {
    p.add(u,v);oracle_bad_sets(u+1,p,bad);p.pop();
  }
}
inline void audit_small_output(const std::vector<subgraph>&maximal,const Occupancy&threshold) {
  if(g.nvertices>7)return;
  const unsigned limit=1U<<g.nvertices;
  std::vector<bool> bad(limit,false);
  vertex_map p;oracle_bad_sets(0,p,bad);
  for(int i=0;i<g.nvertices;++i)
    for(unsigned S=1;S<limit;++S)if(S&(1U<<i)) bad[S]=bad[S]||bad[S^(1U<<i)];
  std::vector<vertex_map> full_group;
  find_automorphisms_rec(p,full_group,0);
  EPPA_REQUIRE(!full_group.empty());
  auto canonical=[&](const subgraph &S) {
    auto best=S.to_ullong();
    for(const auto &a:full_group)best=std::min(best,apply_automorphism(S,a).to_ullong());
    return best;
  };
  std::set<unsigned long long> expected,actual;
  for(unsigned S=1;S<limit;++S) {
    if(bad[S]||__builtin_popcount(S)<threshold.minimum())continue;
    bool max=true;
    for(int i=0;i<g.nvertices;++i)if(!(S&(1U<<i))&&!bad[S|(1U<<i)]){max=false;break;}
    if(max)expected.insert(canonical(subgraph(S)));
  }
  for(const auto &S:maximal)if(S.count()>=static_cast<size_t>(threshold.minimum()))
    EPPA_REQUIRE(actual.insert(canonical(S)).second);
  EPPA_REQUIRE(actual==expected);
}
#endif

// Publish JSON atomically: no successful-looking partial record on an I/O
// error, signal, or crash. An existing destination survives a failed run.
// The sibling temporary path is unique even with concurrent solver invocations.
class AtomicJSON {
  std::string temporary,target;
public:
  std::ofstream out;
  explicit AtomicJSON(const std::string &path):target(path) {
    std::string pattern=path+".tmp.XXXXXX";
    std::vector<char> buf(pattern.begin(),pattern.end());buf.push_back('\0');
    int fd=mkstemp(buf.data());
    if(fd<0)throw std::runtime_error("cannot create temporary output for "+path);
    temporary=buf.data();
    if(close(fd)!=0){std::remove(temporary.c_str());throw std::runtime_error("cannot close temporary output");}
    out.open(temporary,std::ios::binary|std::ios::trunc);
    if(!out){std::remove(temporary.c_str());throw std::runtime_error("cannot open temporary output");}
  }
  ~AtomicJSON(){if(!temporary.empty())std::remove(temporary.c_str());}
  void commit() {
    out.close();
    if(!out)throw std::runtime_error("failed writing "+target);
    if(std::rename(temporary.c_str(),target.c_str())!=0)
      throw std::runtime_error("cannot publish "+target);
    temporary.clear();
  }
};

// graph6 strings contain printable ASCII only; std::quoted escapes backslashes.
// The selection preserves the actual labelled embedding, not merely its type.
struct ObstacleRecord {
  subgraph selection;
  std::string canonical_graph6; // absent without canonical-label backend
  std::vector<std::pair<int,int>> partial;
  bool strict=true;
  subgraph positive_copy;
};
inline void json_vertices(std::ostream&out,const subgraph&S) {
  out<<"[";bool first=true;
  for(int i=0;i<g.nvertices;++i)if(S[i]){
    if(!first)out<<", ";first=false;out<<i;
  }
  out<<"]";
}

inline void write_witness_json(const std::string& path, const Occupancy& threshold,
    const std::string& status, const std::string& method, const std::string& backend,
    const std::vector<subgraph>& maximal,
    const std::vector<ObstacleRecord>* obstacles=nullptr) {
  if (path.empty()) return;
  if(status=="complete") {
    const subgraph full=all_vertices();
    std::unordered_set<subgraph,SubgraphHash> unique;
    for(const auto &S:maximal) {
      EPPA_REQUIRE(S.any() && (S&full)==S);
      EPPA_REQUIRE(unique.insert(S).second);
    }
    if(threshold.minimum()==1) EPPA_REQUIRE(!maximal.empty());
#ifdef EPPA_SANITY
    audit_small_output(maximal,threshold);
#endif
  } else {
    EPPA_REQUIRE(status=="skipped_disconnected" && maximal.empty());
  }
  // Never overwrite a directory, device, FIFO or symlink. In particular
  // /dev/full must fail, not be replaced by an ordinary file.
  struct stat st{};
  if(lstat(path.c_str(),&st)==0) {
    if(!S_ISREG(st.st_mode))throw std::runtime_error("JSON output must be a regular file");
  } else if(errno!=ENOENT)throw std::runtime_error("cannot inspect JSON destination");
  AtomicJSON writer(path);
  auto &out=writer.out;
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
  out << "\n  ]";
  if(obstacles) {
    out << ",\n  \"obstacles_status\": " << std::quoted(status)
        << ",\n  \"obstacles\": [";
    bool first_obstacle=true;
    std::unordered_set<subgraph,SubgraphHash> unique_obstacles;
    for(const auto&o:*obstacles) {
      const subgraph full=all_vertices();
      EPPA_REQUIRE(status=="complete" && o.selection.count()>=2 &&
                   (o.selection&full)==o.selection && unique_obstacles.insert(o.selection).second);
      subgraph dom,img;vertex_map p;
      for(const auto &e:o.partial) {
        EPPA_REQUIRE(e.first>=0&&e.first<g.nvertices&&e.second>=0&&e.second<g.nvertices);
        EPPA_REQUIRE(!dom[e.first]&&!img[e.second]&&p.can_extend(e.first,e.second));
        dom.set(e.first);img.set(e.second);p.add(e.first,e.second);
      }
      EPPA_REQUIRE((dom|img)==o.selection);
      EPPA_CHECK(!extends_to_automorphism(p));
      EPPA_REQUIRE(o.strict ? o.positive_copy.none() :
                   ((o.positive_copy&full)==o.positive_copy && o.positive_copy.count()==o.selection.count()));
      if(!first_obstacle)out<<",";
      first_obstacle=false;
      out<<"\n    {\"selected_vertices\": ";json_vertices(out,o.selection);
      out<<", \"subgraph_graph6\": "<<std::quoted(to_graph6(o.selection,false));
      if(!o.canonical_graph6.empty())out<<", \"canonical_graph6\": "<<std::quoted(o.canonical_graph6);
      out<<", \"strict\": "<<(o.strict?"true":"false")<<", \"partial_automorphism\": [";
      for(size_t i=0;i<o.partial.size();++i) {
        if(i)out<<", ";
        out<<"["<<o.partial[i].first<<", "<<o.partial[i].second<<"]";
      }
      out<<"]";
      if(!o.strict){out<<", \"positive_vertices\": ";json_vertices(out,o.positive_copy);}
      out<<"}";
    }
    out<<"\n  ]";
  }
  out<<"\n}\n";
  writer.commit();
}
#endif
