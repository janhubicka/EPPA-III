// Browser bridge; deliberately reuses the exact native canonicalizer.
// The exported functions return JSON in a buffer valid until the next call.
#include <sstream>
#include <emscripten/emscripten.h>
#define main eppa_action_index_main
#include "action_index.cpp"
#undef main
std::vector<std::vector<int>> eppa_nauty_generators(int,const std::vector<std::pair<int,int>>&);
namespace {
std::string output;
struct Redirect {
  std::streambuf* old;
  explicit Redirect(std::ostream& s):old(std::cout.rdbuf(s.rdbuf())){}
  ~Redirect(){std::cout.rdbuf(old);}
};
}
extern "C" {
EMSCRIPTEN_KEEPALIVE const char* eppa_orbital_generators(int n,const char* bits){
  try{
    require(n>=2&&n<=49&&bits&&std::string(bits).size()==std::size_t(n*(n-1)/2),"invalid adjacency bits");
    std::vector<std::pair<int,int>> edges;
    for(int j=1;j<n;++j)for(int i=0;i<j;++i){const char c=bits[pos(i,j)];require(c=='0'||c=='1',"invalid adjacency bit");if(c=='1')edges.emplace_back(i,j);}
    const auto gs=eppa_nauty_generators(n,edges);std::ostringstream s;
    {Redirect redirect(s);std::cout<<"[";for(std::size_t i=0;i<gs.size();++i){if(i)std::cout<<",";array(gs[i]);}std::cout<<"]";}
    output=s.str();return output.c_str();
  }catch(...){return nullptr;}
}
EMSCRIPTEN_KEEPALIVE const char* eppa_orbital_canonicalize(int n,int r,const char* key){
  try{
    require(n>=2&&n<=49&&key,"invalid incidence input");std::ostringstream s;
    {Redirect redirect(s);canonicalize(n,r,key);}
    output=s.str();return output.c_str();
  }catch(...){return nullptr;}
}
}

