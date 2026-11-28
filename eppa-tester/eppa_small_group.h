#pragma once
// A bounded, exact index of a fully generated finite permutation group.
// The caller supplies generators of the FULL ambient automorphism group.
// A cap overflow disables the index; a truncated group is never queried.
#include <algorithm>
#include <cstdint>
#include <cstddef>
#include <string>
#include <unordered_set>
#include <vector>
#include <stdexcept>
#include <utility>

class SmallAutomorphismIndex {
  int n_=0;
  size_t words_=0, order_=0;
  bool ready_=false;
  std::vector<uint64_t> images_;
  static std::string checked_perm(const std::vector<int>& p,int n) {
    if(p.size()!=static_cast<size_t>(n))throw std::invalid_argument("wrong permutation order");
    std::string q(n,'\0');std::vector<bool> seen(n,false);
    for(int u=0;u<n;++u){
      int v=p[u];
      if(v<0||v>=n||seen[v])throw std::invalid_argument("invalid permutation");
      q[u]=static_cast<char>(v);seen[v]=true;
    }
    return q;
  }
  const uint64_t* image(int u,int v) const {
    return images_.data()+(static_cast<size_t>(u)*n_+v)*words_;
  }
public:
  bool build(int n,const std::vector<std::vector<int>>& generators,size_t cap=512) {
    ready_=false;images_.clear();words_=order_=0;n_=n;
    if(n<1||n>128||cap<1||cap>4096)throw std::invalid_argument("invalid index bounds");
    std::string id(n,'\0');for(int i=0;i<n;++i)id[i]=static_cast<char>(i);
    std::vector<std::string> gens;gens.reserve(generators.size());
    for(const auto& p:generators)gens.push_back(checked_perm(p,n));
    std::vector<std::string> group{id};std::unordered_set<std::string> seen{id};
    for(size_t i=0;i<group.size();++i){
      for(const auto& gen:gens){
        std::string p(n,'\0');
        for(int u=0;u<n;++u)p[u]=gen[static_cast<unsigned char>(group[i][u])];
        if(seen.find(p)!=seen.end())continue;
        if(group.size()>=cap)return false;
        seen.insert(p);group.push_back(std::move(p));
      }
    }
    // Closure under generators of a finite group contains their inverses,
    // so the completed positive-word traversal is the entire group.
    order_=group.size();words_=(order_+63)/64;
    images_.assign(static_cast<size_t>(n)*n*words_,0);
    for(size_t i=0;i<order_;++i)for(int u=0;u<n;++u){
      int v=static_cast<unsigned char>(group[i][u]);
      images_[(static_cast<size_t>(u)*n+v)*words_+i/64]|=uint64_t{1}<<(i%64);
    }
    ready_=true;return true;
  }
  bool ready()const{return ready_;}
  size_t order()const{return order_;}
  // Each pair in the map contributes the exact set of ambient group
  // elements realizing that image. Their intersection is nonempty iff
  // the partial map extends. Only a complete index may be used.
  template<class PartialMap> bool extends(const PartialMap& p) const {
    if(!ready_)throw std::logic_error("incomplete automorphism index");
    for(const auto& e:p)if(e.first<0||e.first>=n_||e.second<0||e.second>=n_)
      throw std::invalid_argument("partial map vertex outside index");
    for(size_t w=0;w<words_;++w){
      uint64_t possible=~uint64_t{0};
      for(const auto& e:p){possible&=image(e.first,e.second)[w];if(!possible)break;}
      if(possible)return true;
    }
    return false;
  }
};
