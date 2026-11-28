#include "../eppa_mask_cache.h"
#include <random>
#include <unordered_set>
#include <cassert>
#include <cstdio>

template<class Mask> void test() {
  CompactMaskSet<Mask> actual;
  std::unordered_set<Mask> reference;
  auto insert=[&](Mask x) {
    assert(actual.insert(x)==reference.insert(x).second);
    assert(actual.size()==reference.size());
    assert(actual.contains(x));
  };
  assert(!actual.contains(0));
  insert(0);insert(0);
  insert(std::numeric_limits<Mask>::max());
  insert(Mask(1)<<(sizeof(Mask)*8-1));
  std::mt19937_64 rng(2941);
  for(unsigned i=0;i<180000;++i) {
    Mask x=static_cast<Mask>(rng());
    if(i%3==0)x=static_cast<Mask>(i&1023);
    if(i%5==0)x=static_cast<Mask>(i)<< (sizeof(Mask)*8-16);
    if(i%7==0)assert(actual.contains(x)==(reference.count(x)!=0));
    insert(x);
    if(i%9==0)insert(x);
  }
  for(Mask x:reference)assert(actual.contains(x));
  for(unsigned i=0;i<100000;++i) {
    Mask x=static_cast<Mask>(rng());
    assert(actual.contains(x)==(reference.count(x)!=0));
  }
  std::printf("Exact compact %zu-bit membership table: %zu members, %zu slots.\n",
              sizeof(Mask)*8,actual.size(),actual.capacity());
}
int main(){test<std::uint32_t>();test<std::uint64_t>();}
