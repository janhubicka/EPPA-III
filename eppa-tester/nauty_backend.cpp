// Separate translation unit: nauty's graph typedef clashes with EPPA's class.
#include <vector>
#include <cstddef>
#include <utility>
#include <stdexcept>
#if __has_include(<nauty/nauty.h>)
#include <nauty/nauty.h>
#else
#include <nauty.h>
#endif
namespace {
std::vector<std::vector<int>> result;
void collect(int, int* perm, int*, int, int, int n) {
  result.emplace_back(perm, perm+n);
}
}
std::vector<std::vector<int>> eppa_nauty_generators(
    int n, const std::vector<std::pair<int,int>>& edges) {
  result.clear();
  if (!n) return {};
  const int m=SETWORDSNEEDED(n);
  nauty_check(WORDSIZE,m,n,NAUTYVERSIONID);
  std::vector<graph> G(static_cast<std::size_t>(m)*n);
  std::vector<int> lab(n), ptn(n), orbits(n);
  EMPTYGRAPH(G.data(),m,n);
  for (const auto& edge: edges)
    ADDONEEDGE(G.data(),edge.first,edge.second,m);
  DEFAULTOPTIONS_GRAPH(options);
  options.userautomproc=collect;
  statsblk stats{};
  densenauty(G.data(),lab.data(),ptn.data(),orbits.data(),&options,&stats,m,n,nullptr);
  if (stats.errstatus) throw std::runtime_error("nauty failed");
  return std::move(result);
}
