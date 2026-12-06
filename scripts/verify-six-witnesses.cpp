// Positive EPPA certificates for five six-vertex graph types.
// Compile: c++ -O3 -std=c++17 verify-six-witnesses.cpp -o verify-six
// Run with eppa-tester/data/check/taylor_28.txt as the sole argument.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
using Graph = std::vector<U>;
void require(bool x, const char* msg) { if(!x) throw std::runtime_error(msg); }
bool edge(const Graph& g,int i,int j) {return (g.at(i)>>j)&1;}
void valid(const Graph& g) {
 require(g.size()<=64,"host too large");
 for(int i=0;i<(int)g.size();i++)for(int j=0;j<=i;j++)
  require(edge(g,i,j)==edge(g,j,i)&&(i!=j||!edge(g,i,j)),"bad adjacency");
}
// Exact extension decision: two simultaneously refined coloured copies of
// the same host. A branch individualizes one source vertex and tries every
// target of its colour. A discrete leaf is explicitly checked.
bool iso(const Graph& g,std::vector<int> a,std::vector<int> b) {
 int n=g.size(),c=*std::max_element(a.begin(),a.end())+1;
 for(;;) {
  std::map<std::vector<int>,int> types;std::vector<int>x(n),y(n);
  for(int side=0;side<2;side++){
   const auto& p=side?b:a;auto& q=side?y:x;
   for(int i=0;i<n;i++){
    std::vector<int>s(c+1);s[0]=p[i];
    for(U z=g[i];z;z&=z-1)s[1+p[__builtin_ctzll(z)]]++;
    auto it=types.emplace(s,types.size()).first;q[i]=it->second;
   }
  }
  int d=types.size();std::vector<int>cx(d),cy(d);
  for(int i:x)cx[i]++;
  for(int i:y)cy[i]++;
  if(cx!=cy)return false;
  a=std::move(x);b=std::move(y);if(d==c)break;c=d;
 }
 if(c==n){
  std::vector<int> p(n);for(int i=0;i<n;i++)p[b[i]]=i;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(edge(g,i,j)!=edge(g,p[a[i]],p[a[j]]))return false;
  return true;
 }
 std::vector<int>count(c);for(int i:a)count[i]++;
 int cell=-1;for(int i=0;i<c;i++)if(count[i]>1&&(cell<0||count[i]<count[cell]))cell=i;
 require(cell>=0,"missing ambiguous cell");
 int u=std::find(a.begin(),a.end(),cell)-a.begin();a[u]=c;
 for(int v=0;v<n;v++)if(b[v]==cell){b[v]=c;if(iso(g,a,b))return true;b[v]=cell;}
 return false;
}
Graph taylor(std::string fn){
 std::ifstream f(fn);require(bool(f),"cannot open Taylor graph");
 Graph g;std::string l;while(std::getline(f,l)){
  auto a=l.find('['),b=l.find(']');if(a==std::string::npos)continue;
  require(b!=std::string::npos&&b>a,"bad row");
  std::istringstream s(l.substr(a+1,b-a-1));int j;U m=0;
  while(s>>j){require(j>=0&&j<56,"bad vertex");m|=U(1)<<j;}g.push_back(m);
 }
 require(g.size()==56,"wrong Taylor graph order");valid(g);return g;
}
int Q(int x){int a=0;for(int i=0;i<3;i++)a^=((x>>(2*i))&1)*((x>>(2*i+1))&1);return a;}
int B(int x,int y){return Q(x^y)^Q(x)^Q(y);}
Graph polar(bool affine){
 int n=affine?64:63;Graph g(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)
  if(affine?Q(i^j):B(i+1,j+1))g[i]|=U(1)<<j;
 valid(g);return g;
}
void certify(const Graph& g,const std::array<int,6>& v,std::string code,bool comp) {
 std::array<bool,64> used{};for(int i:v){require(i>=0&&i<(int)g.size()&&!used[i],"invalid embedding");used[i]=true;}
 int k=0;require(code.size()==4&&code[0]=='E',"bad graph6");
 for(int j=1;j<6;j++)for(int i=0;i<j;i++,k++)
  require((edge(g,v[i],v[j])^comp)==bool(((code[1+k/6]-63)>>(5-k%6))&1),"wrong induced graph6");
 std::size_t maps=0;
 for(int mask=1;mask<64;mask++){
  std::vector<int>I;for(int i=0;i<6;i++)if(mask>>i&1)I.push_back(i);
  std::vector<int>J(I.size());
  std::function<void(int,int)> rec=[&](int at,int seen){
   if(at==(int)I.size()){
    std::vector<int>a(g.size()),b(g.size());
    for(int i=0;i<at;i++)a[v[I[i]]]=b[v[J[i]]]=i+1;
    require(iso(g,a,b),"partial isomorphism does not extend");maps++;return;
   }
   for(int j=0;j<6;j++)if(!(seen>>j&1)){
    bool ok=true;for(int i=0;i<at;i++)if(edge(g,v[I[i]],v[I[at]])!=edge(g,v[J[i]],v[j]))ok=false;
    if(ok){J[at]=j;rec(at+1,seen|(1<<j));}
   }
  };
  rec(0,0);
 }
 std::cout<<code<<" host_order="<<g.size()<<" partial_isomorphisms="<<maps<<" VERIFIED\n";
}
Graph from_graph6(const std::string& s){
 int n=s.at(0)-63;require(n>0&&n<=62,"unsupported graph6 order");
 require(s.size()==std::size_t(1+(n*(n-1)/2+5)/6),"invalid graph6 length");
 Graph g(n);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
  if(((s[1+k/6]-63)>>(5-k%6))&1){g[i]|=U(1)<<j;g[j]|=U(1)<<i;}
 valid(g);return g;
}
int main(int argc,char** argv){
 require(argc==2,"give Taylor graph file");
 auto g=taylor(argv[1]);
 certify(g,{0,2,6,8,11,13},"E}??",false);
 certify(g,{0,3,5,7,11,35},"E{_?",true);
 certify(g,{0,3,7,11,13,30},"EJY?",false);
 certify(polar(false),{0,1,5,16,32,48},"EKa?",true);
 certify(polar(true),{0,1,12,52,28,8},"E^o?",false);
 auto g40=from_graph6(R"g6(g~L^~cNtxVv^P~vsvxkB~Fi~ik|Zreg|zer]mFu}ZNmZ^xjZ~xjl~i|{H^~{xj~}\]Nw~miN|brMx|vvq|g~m^vyTv}^rJR{~zdT}{vlJ{nx}mXf^Qyv~x^e_~~rRz{eo^~)g6");
 require(g40.size()==40,"wrong order 40");
 certify(g40,{0,1,11,12,30,34},"EKa?",true);
 certify(g40,{0,1,2,9,22,16},"E}o?",false);
 certify(g40,{0,1,5,30,4,8},"ETr?",true);
}
