// Exact set orbits: canonicalize a graph with the selected vertices as a
// distinguished colour class. Input graph6 followed by a hexadecimal mask.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#if __has_include(<nauty/nauty.h>)
#include <nauty/nauty.h>
#else
#include <nauty.h>
#endif
static void require(bool ok,const char* message){if(!ok)throw std::runtime_error(message);}
static std::string key(const std::string& code,const std::string& bits){
  require(!code.empty(),"empty graph6");
  int n=static_cast<unsigned char>(code[0])-63;
  require(n>=1&&n<=62&&code.size()==1+static_cast<size_t>((n*(n-1)/2+5)/6),"invalid graph6 length");
  require(std::all_of(code.begin(),code.end(),[](unsigned char c){return c>=63&&c<=126;}),"invalid graph6 character");
  size_t consumed=0;auto S=std::stoull(bits,&consumed,16);
  require(consumed==bits.size()&&S<(uint64_t(1)<<n),"invalid set mask");
  int k=n*(n-1)/2;
  require(k%6==0||((code.back()-63)&((1<<(6-k%6))-1))==0,"nonzero graph6 padding");
  int m=SETWORDSNEEDED(n);
  nauty_check(WORDSIZE,m,n,NAUTYVERSIONID);
  std::vector<graph> G(static_cast<size_t>(n)*m),canon(G.size());
  EMPTYGRAPH(G.data(),m,n);k=0;
  for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)
    if((code[1+k/6]-63)>>(5-k%6)&1)ADDONEEDGE(G.data(),i,j,m);
  std::vector<int> lab,ptn(n,1),orbits(n);
  // Ordered colour cells: selected first, unselected second. Never merge.
  for(int i=0;i<n;++i)if((S>>i)&1)lab.push_back(i);
  int selected=static_cast<int>(lab.size());
  for(int i=0;i<n;++i)if(!((S>>i)&1))lab.push_back(i);
  if(selected>0)ptn[selected-1]=0;
  ptn[n-1]=0;
  DEFAULTOPTIONS_GRAPH(options);
  options.getcanon=TRUE;options.defaultptn=FALSE;
  statsblk stats{};
  densenauty(G.data(),lab.data(),ptn.data(),orbits.data(),&options,&stats,m,n,canon.data());
  require(!stats.errstatus,"set canonicalization failed");
  for(int i=0;i<n;++i)require(bool((S>>lab[i])&1)==(i<selected),"canonicalizer mixed colours");
  std::string out=std::to_string(selected)+":"+char(n+63);
  int x=0,b=0;
  for(int j=1;j<n;++j)for(int i=0;i<j;++i){
    x=2*x+ISELEMENT(GRAPHROW(canon.data(),j,m),i);
    if(++b==6){out+=char(x+63);x=b=0;}
  }
  if(b)out+=char((x<<(6-b))+63);
  return out;
}
int main(){
  try{
    std::string code,bits;
    while(std::cin>>code){require(bool(std::cin>>bits),"missing set mask");std::cout<<key(code,bits)<<'\n';}
    require(std::cin.eof()&&!std::cin.bad()&&bool(std::cout.flush()),"I/O failure");
    return 0;
  }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
