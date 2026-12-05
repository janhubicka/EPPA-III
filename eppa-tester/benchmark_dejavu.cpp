// Read-only benchmark: identical coloured graph input for both solvers.
// Times include graph setup, callback generator collection and solver calls;
// graph/generator validation and JSON output are outside timed intervals.
#include <algorithm>
#include <chrono>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <set>
#include <utility>
#include "dejavu.h"
#ifndef DEJAVU_ONLY
#if __has_include(<nauty/nauty.h>)
#include <nauty/nauty.h>
#else
#include <nauty.h>
#endif
#endif
using Perm=std::vector<int>;
using Gens=std::vector<Perm>;
using Clock=std::chrono::steady_clock;
static void req(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
struct Input{int n,p;std::vector<int> colour,deg;std::vector<std::pair<int,int>> edges;std::vector<std::set<int>> adj;};
struct Result{double us;Gens gs;bool det,limited;};
static void validate(const Input& g,const Gens& gs){
  for(const auto& p:gs){
    req(int(p.size())==g.n,"wrong generator degree");
    auto sorted=p;std::sort(sorted.begin(),sorted.end());
    for(int i=0;i<g.n;++i){req(sorted[i]==i,"nonpermutation");req(g.colour[i]==g.colour[p[i]],"colour violation");}
    for(auto [u,v]:g.edges)req(g.adj[p[u]].count(p[v]),"edge violation");
    for(int i=0;i<g.p;++i)req(p[i]<g.p,"invalid projected permutation");
  }
}
static Result dej(const Input& g,int seed,bool strong){
  const auto start=Clock::now();Gens gs;
  dejavu::static_graph h(g.n,g.edges.size());
  for(int i=0;i<g.n;++i)h.add_vertex(g.colour[i],g.deg[i]);
  for(auto [u,v]:g.edges)h.add_edge(u,v);
  dejavu::solver s;s.set_print(false);s.set_seed(seed);s.set_error_bound(40);s.set_strong_certification(strong);
  dejavu_hook hook=[&](int n,const int* p,int,const int*){gs.emplace_back(p,p+n);};
  s.automorphisms(&h,hook);
  const double us=std::chrono::duration<double,std::micro>(Clock::now()-start).count();
  return {us,std::move(gs),s.get_deterministic_termination(),s.get_reached_limit()};
}
#ifndef DEJAVU_ONLY
static Gens collected;static int N;
static void collect(int,int* p,int*,int,int,int){collected.emplace_back(p,p+N);}
static Result nau(const Input& g,bool canonical){
  const auto start=Clock::now();N=g.n;const int m=SETWORDSNEEDED(N);collected.clear();
  nauty_check(WORDSIZE,m,N,NAUTYVERSIONID);
  std::vector<graph> G(std::size_t(m)*N),canon(canonical?G.size():0);
  EMPTYGRAPH(G.data(),m,N);for(auto [u,v]:g.edges)ADDONEEDGE(G.data(),u,v,m);
  std::vector<int> lab(N),ptn(N,1),orbits(N);std::iota(lab.begin(),lab.end(),0);
  std::stable_sort(lab.begin(),lab.end(),[&](int a,int b){return g.colour[a]<g.colour[b];});
  for(int i=0;i<N;++i)if(i+1==N||g.colour[lab[i]]!=g.colour[lab[i+1]])ptn[i]=0;
  DEFAULTOPTIONS_GRAPH(options);options.getcanon=canonical;options.defaultptn=FALSE;options.userautomproc=collect;
  statsblk stats{};densenauty(G.data(),lab.data(),ptn.data(),orbits.data(),&options,&stats,m,N,canonical?canon.data():nullptr);
  req(!stats.errstatus,"nauty failure");
  double us=std::chrono::duration<double,std::micro>(Clock::now()-start).count();
  return {us,std::move(collected),true,false};
}
#endif
static void output(const char* label,const Result& r,int p){
  std::cout<<"\""<<label<<"\":{\"us\":"<<r.us<<",\"det\":"<<(r.det?"true":"false")<<",\"limited\":"<<(r.limited?"true":"false")<<",\"gens\":[";
  for(std::size_t i=0;i<r.gs.size();++i){if(i)std::cout<<",";std::cout<<"[";for(int j=0;j<p;++j){if(j)std::cout<<",";std::cout<<r.gs[i][j];}std::cout<<"]";}std::cout<<"]}";
}
int main(){try{
  std::string id;int n,p,m;
  while(std::cin>>id>>n>>p>>m){
    req(n>=2&&n<=1500&&p>=2&&p<=n&&m>=0&&m<=n*(n-1)/2,"invalid test dimensions");
    Input g{n,p,std::vector<int>(n),std::vector<int>(n),{},std::vector<std::set<int>>(n)};
    for(auto& c:g.colour)req(bool(std::cin>>c),"short colour list");
    for(int i=0;i<m;++i){int u,v;req(bool(std::cin>>u>>v)&&u>=0&&u<v&&v<n&&!g.adj[u].count(v),"invalid edge");g.edges.emplace_back(u,v);g.adj[u].insert(v);g.adj[v].insert(u);++g.deg[u];++g.deg[v];}
    // Three repeats, with alternating timing order and fixed reproducible seeds.
    for(int rep=0;rep<3;++rep){
      Result d{},s{};
#ifndef DEJAVU_ONLY
      Result a{},c{};
      if(rep%2){d=dej(g,rep,false);s=dej(g,rep,true);a=nau(g,false);c=nau(g,true);}
      else{a=nau(g,false);c=nau(g,true);d=dej(g,rep,false);s=dej(g,rep,true);}
      validate(g,a.gs);validate(g,c.gs);
#else
      d=dej(g,rep,false);s=dej(g,rep,true);
#endif
      validate(g,d.gs);validate(g,s.gs);
      std::cout<<"{\"id\":\""<<id<<"\",\"repeat\":"<<rep<<",\"projected\":"<<p<<",";
#ifndef DEJAVU_ONLY
      output("nauty",a,p);std::cout<<",";output("nautyCanon",c,p);std::cout<<",";
#endif
      output("dejavu",d,p);std::cout<<",";output("dejavuStrong",s,p);std::cout<<"}\n";
    }
  }
  req(std::cin.eof()&&!std::cin.bad(),"input error");
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}return 0;}
