// Enumerate the order-49 Cayley connection-set representatives, not EPPA results.
// For each group, 24 bits index its nonzero inverse pairs. See source note.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <map>
#include <string>
using namespace std;
using U=uint32_t;
constexpr U FULL=(1u<<24)-1;
using Perm=array<int,24>;
struct Tables{
  array<array<U,256>,3> table{};
  explicit Tables(const Perm& p){for(int j=0;j<3;j++)for(int x=0;x<256;x++)for(int b=0;b<8;b++)if(x&(1<<b))table[j][x]|=1u<<p[8*j+b];}
  U operator()(U x)const{return table[0][x&255]|table[1][x>>8&255]|table[2][x>>16];}
};
int neg(int v){return ((7-v/7)%7)*7+(7-v%7)%7;}
int add(int u,int v){return ((u/7+v/7)%7)*7+(u%7+v%7)%7;}
int mul(int u,int k){return (u/7*k%7)*7+u%7*k%7;}
int cyc(int v){return min(v,49-v)-1;}
U rotate3(U v){return ((v<<1)|(v>>2))&7;}
U smallrep(U v){return min({v,rotate3(v),rotate3(rotate3(v))});}
bool cyclic_product(U m){
 for(int i=1;i<=24;i++)if(i%7 && ((m>>(i-1))&1)!=((m>>cyc(i*8%49))&1))return false;
 return true;
}
pair<U,U> cycle_layers(U m){
 U a=0,b=0;for(int i=1;i<=3;i++){a|=((m>>(i-1))&1)<<(i-1);b|=((m>>(7*i-1))&1)<<(i-1);}
 return {smallrep(a),smallrep(b)};
}
bool vector_product(U m,const array<int,49>& idx){
 // Test whether any 1-dimensional subgroup L has every coset outside L
 // entirely present or absent. Such a graph is a wreath product of order-7
 // Cayley graphs, hence already included in the cyclic list.
 for(int l=1;l<49;l++){
  if(l!=1 && l/7!=1)continue; // line representatives (0,1),(1,b)
  bool pass=true;
  for(int v=1;v<49&&pass;v++){
   bool in_line=false;for(int k=0;k<7;k++)if(mul(l,k)==v)in_line=true;
   if(in_line)continue;
   for(int k=1;k<7;k++)if(((m>>idx[v])&1)!=((m>>idx[add(v,mul(l,k))])&1)){pass=false;break;}
  }
  if(pass)return true;
 }
 return false;
}
int main(int argc,char**argv){
 bool emit=argc==2&&string(argv[1])=="--emit";
 assert(argc==1||emit);
 vector<Tables> C,E;
 for(int k=1;k<49;k++)if(k%7){Perm p;for(int i=0;i<24;i++)p[i]=cyc((i+1)*k%49);C.emplace_back(p);}
 array<int,49> ix{};vector<int> reps;
 for(int i=1;i<49;i++)if(i<neg(i)){ix[i]=ix[neg(i)]=reps.size();reps.push_back(i);}
 assert(reps.size()==24);
 for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++)for(int d=0;d<7;d++)if((a*d-b*c)%7){
  Perm p;for(int i=0;i<24;i++){int v=reps[i],x=v/7,y=v%7;p[i]=ix[((a*x+b*y)%7)*7+(c*x+d*y)%7];}E.emplace_back(p);}
 assert(C.size()==42&&E.size()==2016);
 array<uint64_t,25> bydeg{};uint64_t total=0,self=0,paired=0,cyclic=0,vector_count=0,products=0;
 vector<U> cycRep(FULL+1,FULL+1);
 map<pair<U,U>,U> productClasses;
 for(U m=0;m<64;m++){U v=0;for(int i=1;i<=24;i++){int j=i%7?min(i%7,7-i%7)-1:min(i/7,7-i/7)+2;if(m>>j&1)v|=1u<<(i-1);}auto key=cycle_layers(v);auto [it,newkey]=productClasses.emplace(key,v);it->second=min(it->second,v);}
 assert(productClasses.size()==16);
 for(U m=0;m<=FULL;m++)if(cycRep[m]>FULL){
  assert(m<=FULL);for(auto& t:C)cycRep[t(m)]=m;
  if(cyclic_product(m)){
   auto layers=cycle_layers(m);
   if(productClasses.at(layers)!=m)continue;
   ++products;
  }
  ++cyclic;++bydeg[__builtin_popcount(m)];++total;
  U comp=FULL^m,canonical=FULL;
  for(auto& t:C)canonical=min(canonical,t(comp));
  // Cyclic graph complements use the same product-class normalization;
  // no cyclic graph is self-complementary for p=7 (no even cycles in analysis).
  assert(canonical!=m);
  if(cyclic_product(m)){
   auto a=cycle_layers(m),b=cycle_layers(comp);
   assert(productClasses.at(a)==m); canonical=productClasses.at(b);
   if(m<canonical){++paired;if(emit)cout<<"C "<<m<<' '<<canonical<<'\n';}
  }else if(m<canonical){++paired;if(emit)cout<<"C "<<m<<' '<<canonical<<'\n';}
 }
 assert(cyclic==798952&&products==16);
 cycRep.clear();cycRep.shrink_to_fit();
 vector<uint8_t> seen(FULL+1);uint64_t allE=0,overlap=0;
 for(U m=0;m<=FULL;m++)if(!seen[m]){
  U comp=FULL;for(auto& t:E){U v=t(m);seen[v]=1;comp=min(comp,FULL^v);}
  ++allE;
  if(vector_product(m,ix)){++overlap;continue;}
  ++vector_count;++bydeg[__builtin_popcount(m)];++total;
  if(comp==m)++self;
  if(m<=comp){++paired;if(emit)cout<<"E "<<m<<' '<<comp<<'\n';}
 }
 assert(allE==17794&&overlap==16&&vector_count==17778);
 assert(total==816730&&self==90&&paired==408410&&paired*2-self==total);
 for(int i=0;i<=24;i++)assert(bydeg[i]==bydeg[24-i]);
 cerr<<"cyclic="<<cyclic<<" elementary_all="<<allE<<" overlap="<<overlap<<" total="<<total<<" self_complementary="<<self<<" work_units="<<paired<<"\n";
 for(int i=0;i<=24;i++)cerr<<2*i<<' '<<bydeg[i]<<'\n';
}
