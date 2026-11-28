#ifndef EPPA_FAMILIES_H
#define EPPA_FAMILIES_H
#include "eppa_common.h"
#include <optional>

struct FamilyMaxima {
  std::string method;
  std::vector<subgraph> maximal;
};

inline bool family_edge(int u, int v, bool comp) {
  return u != v && (g.is_edge(u,v) != comp);
}

// K_{m,m} minus a perfect matching, m >= 3, in either orientation.
// The full proof, including exhaustiveness and orbit representatives,
// is in benchmarks/exact-family-shortcuts.md.
inline std::optional<FamilyMaxima> crown_maxima(bool comp) {
  const int n=g.nvertices;
  if (n<6 || n%2) return std::nullopt;
  const int m=n/2;
  std::vector<int> side(n,-1), todo{0}, A, B;
  side[0]=0;
  for (size_t i=0;i<todo.size();++i)
    for (int v=0;v<n;++v) if (family_edge(todo[i],v,comp)) {
      if (side[v]<0) { side[v]=1-side[todo[i]]; todo.push_back(v); }
      else if (side[v]==side[todo[i]]) return std::nullopt;
    }
  if (todo.size()!=static_cast<size_t>(n)) return std::nullopt;
  for (int v=0;v<n;++v) (side[v]==0?A:B).push_back(v);
  if (A.size()!=static_cast<size_t>(m)||B.size()!=static_cast<size_t>(m))
    return std::nullopt;
  std::vector<int> partner;
  subgraph used;
  for (int a:A) {
    int b=-1;
    for (int v:B) if (!family_edge(a,v,comp)) {
      if (b!=-1) return std::nullopt;
      b=v;
    }
    if (b<0||used[b]) return std::nullopt;
    used.set(b);
    partner.push_back(b);
  }
  FamilyMaxima result{"exact-crown-family",{}};
  // Full transversals of the missing matching; the global side swap
  // identifies the distributions k and m-k.
  for (int k=0;k<=m/2;++k) {
    subgraph S;
    for (int i=0;i<m;++i) S.set(i<k?A[i]:partner[i]);
    result.maximal.push_back(S);
  }
  // The exceptional cross-side nonedge (the two matched endpoints).
  subgraph pair;
  pair.set(A[0]); pair.set(partner[0]);
  result.maximal.push_back(pair);
  return result;
}

// Independent uniform blow-up of C5, t >= 2, or its complement.
// Equality of open neighborhoods is an invariant of the whole graph;
// checking the entire quotient avoids merely matching degree parameters.
inline std::optional<FamilyMaxima> pentagon_blowup_maxima(bool comp) {
  const int n=g.nvertices;
  if (n<10||n%5) return std::nullopt;
  const int t=n/5;
  std::vector<subgraph> neighborhoods(n);
  for (int u=0;u<n;++u)
    for (int v=0;v<n;++v)
      if (family_edge(u,v,comp)) neighborhoods[u].set(v);
  std::vector<std::vector<int>> classes;
  std::vector<int> label(n,-1);
  for (int u=0;u<n;++u) {
    if (label[u]>=0) continue;
    const int i=static_cast<int>(classes.size());
    if (i==5) return std::nullopt;
    classes.emplace_back();
    for (int v=u;v<n;++v) if (neighborhoods[u]==neighborhoods[v]) {
      if (label[v]>=0) return std::nullopt;
      label[v]=i; classes.back().push_back(v);
    }
    if (classes.back().size()!=static_cast<size_t>(t)) return std::nullopt;
  }
  if (classes.size()!=5) return std::nullopt;
  // Explicitly check all entries of the blow-up and the quotient.
  std::array<subgraph,5> quotient{};
  for (int i=0;i<5;++i)
    for (int j=0;j<5;++j) {
      bool adjacent=(i!=j)&&family_edge(classes[i][0],classes[j][0],comp);
      if (adjacent) quotient[i].set(j);
      for (int u:classes[i]) for (int v:classes[j])
        if (family_edge(u,v,comp)!=adjacent) return std::nullopt;
    }
  for (const auto &row:quotient) if (row.count()!=2) return std::nullopt;
  // A simple 2-regular graph on exactly five vertices is necessarily C5.
  int j=1;
  while (j<5&&!quotient[0][j]) ++j;
  if (j==5) return std::nullopt;
  subgraph biclique, pentagon;
  for (int u:classes[0]) biclique.set(u);
  for (int u:classes[j]) biclique.set(u);
  for (const auto &block:classes) pentagon.set(block[0]);
  return FamilyMaxima{"exact-pentagon-blowup",{biclique,pentagon}};
}

inline std::optional<FamilyMaxima> exact_family_maxima() {
  for (bool comp:{false,true}) {
    if (auto r=crown_maxima(comp)) return r;
    if (auto r=pentagon_blowup_maxima(comp)) return r;
  }
  return std::nullopt;
}

#endif
