// Batch graph6 indexing, including extended graph6 orders through 128.
// Output canonical position -> original label maps and full group generators.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
#include <stdexcept>
#include <iomanip>
using Perm = std::vector<int>;
using Edges = std::vector<std::pair<int,int>>;
std::vector<Perm> eppa_nauty_info(int n, const Edges& edges);

static void array(const Perm& p) {
  std::cout << "[";
  for (size_t i=0;i<p.size();++i) {
    if (i) std::cout << ",";
    std::cout << p[i];
  }
  std::cout << "]";
}

static std::string code(const std::vector<std::vector<bool>>& a, const Perm& order, bool comp) {
  int n=static_cast<int>(a.size());
  std::string s;
  if(n<=62)s+=static_cast<char>(n+63);
  else {s+='~';s+=static_cast<char>(63+(n>>12));s+=static_cast<char>(63+((n>>6)&63));s+=static_cast<char>(63+(n&63));}
  int bits=0,value=0;
  for (int j=1;j<n;++j) for (int i=0;i<j;++i) {
    value=2*value+(a[order[i]][order[j]]!=comp);
    if (++bits==6) { s+=static_cast<char>(value+63); bits=value=0; }
  }
  if (bits) s+=static_cast<char>((value<<(6-bits))+63);
  return s;
}

int main() {
  try {
    std::string s;
    while (std::getline(std::cin,s)) {
      if (s.empty()) continue;
      for(unsigned char ch:s)if(ch<63||ch>126)throw std::runtime_error("invalid graph6 byte");
      int n=static_cast<unsigned char>(s[0])-63;size_t offset=1;
      if(n==63) {
        if(s.size()<4||s[1]=='~')throw std::runtime_error("unsupported graph6 header");
        n=((s[1]-63)<<12)|((s[2]-63)<<6)|(s[3]-63);offset=4;
        if(n<63)throw std::runtime_error("noncanonical graph6 header");
      }
      if(n<1||n>128||s.size()!=offset+static_cast<size_t>((n*(n-1)/2+5)/6))
        throw std::runtime_error("invalid graph6 order or length");
      const int bits=n*(n-1)/2;
      if(bits%6 && ((s.back()-63)&((1<<(6-bits%6))-1)))
        throw std::runtime_error("nonzero graph6 padding");
      std::vector<std::vector<bool>> a(n,std::vector<bool>(n));
      Edges e,c;
      int k=0;
      for (int j=1;j<n;++j) for (int i=0;i<j;++i,++k) {
        int v=static_cast<unsigned char>(s[offset+k/6])-63;
        if (v<0 || v>63) throw std::runtime_error("invalid graph6 character");
        a[i][j]=a[j][i]=(v>>(5-k%6))&1;
        (a[i][j]?e:c).emplace_back(i,j);
      }
      const auto h=eppa_nauty_info(n,e), hc=eppa_nauty_info(n,c);
      if (h.empty() || hc.empty()) throw std::runtime_error("missing canonical labelling");
      for(const auto *info:{&h,&hc}) {
        for(size_t p=0;p<info->size();++p) {
          const auto &perm=(*info)[p];
          if(perm.size()!=static_cast<size_t>(n))throw std::runtime_error("bad nauty permutation length");
          std::vector<bool> seen(n,false);
          for(int v:perm) {
            if(v<0||v>=n||seen[v])throw std::runtime_error("bad nauty permutation");
            seen[v]=true;
          }
          if(p)for(int i=0;i<n;++i)for(int j=0;j<i;++j)
            if(a[i][j]!=a[perm[i]][perm[j]])throw std::runtime_error("bad nauty generator");
        }
      }
      std::cout << "{\"graph6\":" << std::quoted(s)
        << ",\"canonical\":" << std::quoted(code(a,h[0],false))
        << ",\"complement_canonical\":" << std::quoted(code(a,hc[0],true))
        << ",\"edges\":" << e.size() << ",\"lab\":";
      array(h[0]); std::cout << ",\"complement_lab\":"; array(hc[0]);
      std::cout << ",\"generators\":[";
      for(size_t i=1;i<h.size();++i) { if(i>1) std::cout << ","; array(h[i]); }
      std::cout << "]}\n";
    }
    if(std::cin.bad()||!std::cout.flush())throw std::runtime_error("graph-index I/O failure");
  } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
