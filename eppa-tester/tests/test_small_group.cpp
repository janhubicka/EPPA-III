#include "../eppa_small_group.h"
#include <cassert>
#include <cstdio>
#include <numeric>
#include <random>
#include <utility>
#include <set>
using Perm=std::vector<int>;
using Map=std::vector<std::pair<int,int>>;
static size_t tests=0;
Perm identity(int n){Perm p(n);std::iota(p.begin(),p.end(),0);return p;}
bool automorphism(const Perm& p,const std::vector<std::vector<bool>>& A){
 for(size_t i=0;i<p.size();++i)for(size_t j=0;j<i;++j)
  if(A[i][j]!=A[p[i]][p[j]])return false;
 return true;
}
bool oracle(const std::vector<Perm>& group,const Map& m){
 for(const auto& p:group){bool ok=true;for(auto [u,v]:m)if(p[u]!=v){ok=false;break;}if(ok)return true;}return false;
}
void check_maps(const SmallAutomorphismIndex& idx,const std::vector<Perm>& group,Map& m,int n,int u,unsigned used){
 if(u==n){assert(idx.extends(m)==oracle(group,m));++tests;return;}
 check_maps(idx,group,m,n,u+1,used);
 for(int v=0;v<n;++v)if(!(used&(1u<<v))){m.emplace_back(u,v);check_maps(idx,group,m,n,u+1,used|(1u<<v));m.pop_back();}
}
int main(){
 for(int n=1;n<=5;++n){
  int ne=n*(n-1)/2;
  for(unsigned bits=0;bits<(1u<<ne);++bits){
   std::vector<std::vector<bool>> A(n,std::vector<bool>(n));int k=0;
   for(int i=0;i<n;++i)for(int j=0;j<i;++j,++k)A[i][j]=A[j][i]=(bits>>k)&1;
   std::vector<Perm> group;auto p=identity(n);do{if(automorphism(p,A))group.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
   // Derive a generating set by adding only permutations that the current
   // exact subgroup does not contain. This exercises nontrivial closure.
   SmallAutomorphismIndex idx;std::vector<Perm> gens;assert(idx.build(n,gens));
   for(const auto& q:group){Map full;for(int u=0;u<n;++u)full.emplace_back(u,q[u]);if(!idx.extends(full)){gens.push_back(q);assert(idx.build(n,gens));}}
   assert(idx.order()==group.size());Map m;check_maps(idx,group,m,n,0,0);
   if(group.size()>1){assert(!idx.build(n,gens,group.size()-1));assert(!idx.ready());bool threw=false;try{idx.extends(m);}catch(const std::logic_error&){threw=true;}assert(threw);}
  }
 }
 // Cycle D_32: exactly 64 elements, and a 64-vertex cycle gives 128.
 std::mt19937 rng(791);
 for(int n:{32,64,128}){
  Perm rot(n),ref(n);std::vector<Perm> group;
  for(int i=0;i<n;++i){rot[i]=(i+1)%n;ref[i]=(n-i)%n;}
  for(int i=0;i<n;++i){Perm a(n),b(n);for(int j=0;j<n;++j){a[j]=(i+j)%n;b[j]=(i+n-j)%n;}group.push_back(a);group.push_back(b);}
  SmallAutomorphismIndex idx;assert(idx.build(n,{rot,ref},2*n));assert(idx.order()==group.size());
  for(int k=0;k<10000;++k){Map m;auto sources=identity(n),targets=identity(n);std::shuffle(sources.begin(),sources.end(),rng);std::shuffle(targets.begin(),targets.end(),rng);int len=rng()%(n+1);const auto& aut=group[rng()%group.size()];for(int j=0;j<len;++j)m.emplace_back(sources[j],k%2?aut[sources[j]]:targets[j]);assert(idx.extends(m)==oracle(group,m));++tests;}
  assert(!idx.build(n,{rot,ref},2*n-1));assert(!idx.ready());
 }
 // Nontransitive trivial group, reset after exceeding cap, malformed input.
 SmallAutomorphismIndex idx;assert(idx.build(32,{}));assert(idx.extends(Map{{2,2}}));assert(!idx.extends(Map{{2,3}}));assert(idx.extends(Map{}));
 bool threw=false;try{idx.build(3,{{0,0,2}});}catch(const std::invalid_argument&){threw=true;}assert(threw&&!idx.ready());
 std::printf("Exact small-group extension oracle: %zu partial-map comparisons passed.\n",tests);
}
