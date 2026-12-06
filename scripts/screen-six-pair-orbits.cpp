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
bool iso(const Graph& g,std::vector<int> a,std::vector<int> b, std::vector<int>* result=nullptr) {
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
  if(result){result->resize(n);for(int i=0;i<n;i++)(*result)[i]=p[a[i]];}
  return true;
 }
 std::vector<int>count(c);for(int i:a)count[i]++;
 int cell=-1;for(int i=0;i<c;i++)if(count[i]>1&&(cell<0||count[i]<count[cell]))cell=i;
 require(cell>=0,"missing ambiguous cell");
 int u=std::find(a.begin(),a.end(),cell)-a.begin();a[u]=c;
 for(int v=0;v<n;v++)if(b[v]==cell){b[v]=c;if(iso(g,a,b,result))return true;b[v]=cell;}
 return false;
}
#include <bitset>
int n;U inter[64],full;int cls[64],seen[64],v[6],G[6][6],orb[64][64];std::string name,code;
int canon(int subset){std::vector<int>a;for(int i=0;i<6;i++)if(subset>>i&1)a.push_back(i);int best=32768;do{int x=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++)x|=G[a[i]][a[j]]<<k++;best=std::min(best,x);}while(std::next_permutation(a.begin(),a.end()));return __builtin_popcount(subset)*32768+best;}
void init(std::string s,bool comp){int k=0;for(int j=1;j<6;j++)for(int i=0;i<j;i++,k++)G[i][j]=G[j][i]=(((s[1+k/6]-63)>>(5-k%6))&1)^comp;std::map<int,int>t;for(int x=1;x<64;x++){int c=canon(x);if(!t.count(c))t[c]=t.size();cls[x]=t[c];}std::fill(seen,seen+64,-1);}
void orbits(const Graph& h){
 std::vector<int> reps,root(n,-1);
 for(int j=1;j<n;j++){
  for(int k=0;k<(int)reps.size();k++){
   std::vector<int>a(n),b(n);a[0]=b[0]=1;a[reps[k]]=b[j]=2;
   if(iso(h,a,b)){root[j]=k;break;}
  }
  if(root[j]<0){root[j]=reps.size();reps.push_back(j);}
 }
 for(int i=0;i<n;i++){
  std::vector<int>a(n),b(n),p;a[0]=b[i]=1;
  require(iso(h,a,b,&p),"nontransitive host");
  for(int j=1;j<n;j++)orb[i][p[j]]=root[j];
 }
 std::cerr<<name<<" ordered-pair orbits "<<reps.size()<<'\n';
}
int pairclass[2]={-1,-1};long long visits=0,hits=0;
bool extend_all(const Graph& h){
 for(int mask=1;mask<64;mask++){
  std::vector<int>I;for(int i=0;i<6;i++)if(mask>>i&1)I.push_back(i);std::vector<int>J(I.size());
  std::function<bool(int,int)>rec=[&](int at,int used){
   if(at==(int)I.size()){std::vector<int>a(n),b(n);for(int i=0;i<at;i++)a[v[I[i]]]=b[v[J[i]]]=i+1;return iso(h,a,b);}
   for(int j=0;j<6;j++)if(!(used>>j&1)){
    bool ok=true;for(int i=0;i<at;i++)if(G[I[i]][I[at]]!=G[J[i]][j])ok=false;
    if(ok){J[at]=j;if(!rec(at+1,used|1<<j))return false;}
   }return true;
  };
  if(!rec(0,0))return false;
 }return true;
}
bool dfs(const Graph& h,int k,U used){
 visits++;if(k==6){hits++;if(!extend_all(h))return false;std::cout<<"VERIFIED "<<name<<" "<<code<<" ";for(int i:v)std::cout<<i<<" ";std::cout<<std::endl;return true;}
 U c=full&~used;if(k==0)c=1;for(int i=0;i<k;i++)c&=G[i][k]?h[v[i]]:~h[v[i]];
 for(;c;c&=c-1){int x=__builtin_ctzll(c);v[k]=x;int changed[64],cc=0,old[2]={pairclass[0],pairclass[1]};bool ok=true;
  for(int i=0;i<k;i++){int e=G[i][k],o=orb[v[i]][x];if(o!=orb[x][v[i]]||(pairclass[e]>=0&&pairclass[e]!=o)){ok=false;break;}pairclass[e]=o;}
  if(ok)for(int t=0;t<(1<<k);t++){int z=t|(1<<k);inter[z]=t?inter[t]&h[x]:h[x];int a=cls[z],b=__builtin_popcountll(inter[z]);if(seen[a]<0){seen[a]=b;changed[cc++]=a;}else if(seen[a]!=b){ok=false;break;}}
  if(ok&&dfs(h,k+1,used|(U(1)<<x)))return true;
  while(cc)seen[changed[--cc]]=-1;pairclass[0]=old[0];pairclass[1]=old[1];
 }return false;
}
int main(int argc,char**argv){require(argc==2,"give primitive orbital graph file");std::ifstream f(argv[1]);require(bool(f),"missing input");int checked=0;while(f>>name>>n){Graph h(n);for(auto&x:h)f>>x;if(name!="prim55-1-7"&&name!="prim55-2-4")continue;checked++;full=(U(1)<<n)-1;orbits(h);for(int comp=0;comp<2;comp++){code=comp?"EJY?-comp":"EJY?";init("EJY?",comp);visits=hits=0;pairclass[0]=pairclass[1]=-1;dfs(h,0,0);std::cerr<<name<<" "<<code<<" visits="<<visits<<" pair-profile candidates="<<hits<<"\n";}}require(checked==2,"missing degree-55 candidates");}
