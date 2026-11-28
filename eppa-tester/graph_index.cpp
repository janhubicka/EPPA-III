// Batch graph6 indexing for the catalogue (orders <= 62).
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
  std::string s(1,static_cast<char>(n+63));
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
      int n=static_cast<unsigned char>(s[0])-63;
      if (n<1 || n>62 || s.size()!=1+static_cast<size_t>((n*(n-1)/2+5)/6))
        throw std::runtime_error("invalid small graph6");
      std::vector<std::vector<bool>> a(n,std::vector<bool>(n));
      Edges e,c;
      int k=0;
      for (int j=1;j<n;++j) for (int i=0;i<j;++i,++k) {
        int v=static_cast<unsigned char>(s[1+k/6])-63;
        if (v<0 || v>63) throw std::runtime_error("invalid graph6 character");
        a[i][j]=a[j][i]=(v>>(5-k%6))&1;
        (a[i][j]?e:c).emplace_back(i,j);
      }
      const auto h=eppa_nauty_info(n,e), hc=eppa_nauty_info(n,c);
      if (h.empty() || hc.empty()) throw std::runtime_error("missing canonical labelling");
      std::cout << "{\"graph6\":" << std::quoted(s)
        << ",\"canonical\":" << std::quoted(code(a,h[0],false))
        << ",\"complement_canonical\":" << std::quoted(code(a,hc[0],true))
        << ",\"edges\":" << e.size() << ",\"lab\":";
      array(h[0]); std::cout << ",\"complement_lab\":"; array(hc[0]);
      std::cout << ",\"generators\":[";
      for(size_t i=1;i<h.size();++i) { if(i>1) std::cout << ","; array(h[i]); }
      std::cout << "]}\n";
    }
  } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
