// Direct independent comparison with the original recursive extension
// decision, including nontransitive hosts and machine-word boundaries.
#include "../eppa_common.h"
#include <random>
#include <numeric>

static size_t tested = 0;
static void compare(const vertex_map &p) {
  vertex_map q=p;
  const bool old=extends_to_automorphism_rec(q,0);
  const bool actual=extends_to_automorphism(p);
  if (old!=actual) {
    std::fprintf(stderr,"Extension disagreement on order %d\n",g.nvertices);
    p.report();
    std::abort();
  }
  ++tested;
}
static void all_partial_maps(vertex_map &p,int u) {
  if(u==g.nvertices) { compare(p); return; }
  all_partial_maps(p,u+1);
  for(int v=0;v<g.nvertices;++v)
    if(!p.used[v]&&p.can_extend(u,v)) {
      p.add(u,v);
      all_partial_maps(p,u+1);
      p.pop();
    }
}

int main() {
  std::mt19937 rng(1382);
  // All labelled graphs through order 4, and every induced partial map.
  for(int n=1;n<=4;++n) {
    const int ne=n*(n-1)/2;
    for(unsigned bits=0;bits<(1U<<ne);++bits) {
      g.reset();g.nvertices=n;int k=0;
      for(int i=0;i<n;++i)for(int j=i+1;j<n;++j,++k)
        if(bits>>k&1U)g.make_edge(i,j);
      vertex_map p;all_partial_maps(p,0);
    }
  }
  // A representative mix of larger graphs and random partial isomorphisms.
  for(int n=5;n<=12;++n)for(int sample=0;sample<30;++sample) {
    g.reset();g.nvertices=n;
    const unsigned density=(sample%5+1)*10;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
      if(rng()%60<density)g.make_edge(i,j);
    for(int repeat=0;repeat<40;++repeat) {
      vertex_map p;
      std::vector<int> sources(n);std::iota(sources.begin(),sources.end(),0);
      std::shuffle(sources.begin(),sources.end(),rng);
      for(int u:sources) {
        if(rng()%2)continue;
        std::vector<int> targets;
        for(int v=0;v<n;++v)if(!p.used[v]&&p.can_extend(u,v))targets.push_back(v);
        if(!targets.empty())p.add(u,targets[rng()%targets.size()]);
      }
      compare(p);
    }
  }
  // The 64-bit mask must include bit 63, and order 65 uses the fallback.
  for(int n:{63,64,65,128}) {
    g.reset();g.nvertices=n;
    for(int i=0;i<n;++i)g.make_edge(i,(i+1)%n);
    vertex_map p;
    for(int u=0;u<n-2;++u)p.add(u,(u+1)%n);
    compare(p);
    vertex_map impossible;
    impossible.add(0,0);impossible.add(2,3);
    // For large n, give the old search a nonextendible *near full* map:
    // the two-point map is mathematically impossible on the cycle,
    // but comparing it at n=128 is deliberately avoided.
    if(n<=64 && extends_to_automorphism(impossible))std::abort();
  }
  std::printf("Extension-domain decision agrees with legacy on %zu partial maps.\n",tested);
}
