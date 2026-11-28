#pragma once
// Exact, compact open-addressed membership set. Zero is stored separately;
// collisions are resolved by equality, never treated as membership.
#include <cstdint>
#include <cstddef>
#include <vector>
#include <limits>
#include <stdexcept>
#include <type_traits>

template<class Mask>
class CompactMaskSet {
  static_assert(std::is_unsigned<Mask>::value && sizeof(Mask)<=8,
                "unsigned machine-word masks required");
  std::vector<Mask> slots_;
  std::size_t nonzero_=0;
  bool zero_=false;
  static std::uint64_t hash(Mask x) {
    std::uint64_t z=static_cast<std::uint64_t>(x);
    z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);
    return z^(z>>31);
  }
  std::size_t locate(Mask x) const {
    const auto mask=slots_.size()-1;
    std::size_t i=static_cast<std::size_t>(hash(x))&mask;
    while(slots_[i]!=0 && slots_[i]!=x) i=(i+1)&mask;
    return i;
  }
  void grow() {
    if(slots_.size()>slots_.max_size()/2)
      throw std::length_error("compact EPPA membership table too large");
    const std::size_t n=slots_.empty()?256:slots_.size()*2;
    std::vector<Mask> next(n,0);
    const auto mask=n-1;
    for(Mask x:slots_) if(x!=0) {
      std::size_t i=static_cast<std::size_t>(hash(x))&mask;
      while(next[i]!=0) i=(i+1)&mask;
      next[i]=x;
    }
    slots_.swap(next);
  }
public:
  bool contains(Mask x) const {
    if(x==0)return zero_;
    return !slots_.empty() && slots_[locate(x)]==x;
  }
  bool insert(Mask x) {
    if(x==0){bool fresh=!zero_;zero_=true;return fresh;}
    if(slots_.empty())grow();
    auto i=locate(x);
    if(slots_[i]==x)return false;
    // Keep a free slot at all times; grow only for a new member.
    if(nonzero_>=slots_.size()-slots_.size()/4) {
      grow();i=locate(x);
    }
    slots_[i]=x;++nonzero_;return true;
  }
  std::size_t size() const {return nonzero_+static_cast<std::size_t>(zero_);}
  std::size_t capacity() const {return slots_.size();}
};
