// Exact independent finite regression for Theorem 9.1.
// No third-party graph library. Not a Lean certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_set>
#include <string>
using namespace std;
using M=uint32_t; using P=array<uint8_t,27>;
int n; M full; array<M,27> adj; vector<P> aut,gens; P p;
int pop(M x){return __builtin_popcount(x);} int bit(M x){return __builtin_ctz(x);} M one(int x){return M(1)<<x;}
M mapmask(M x,const P& p){M y=0;while(x){int i=bit(x);x&=x-1;y|=one(p[i]);}return y;}
// Enumerate every automorphism by extending an injective partial map.
void autos(int i,M used){if(i==n){aut.push_back(p);return;} M cand=full&~used;for(int j=0;j<i;j++)cand&=(adj[i]&one(j))?adj[p[j]]:~adj[p[j]];while(cand){int a=bit(cand);cand&=cand-1;p[i]=a;autos(i+1,used|one(a));}}
string key(const P& p){return string((const char*)p.data(),n);}
P compose(const P& a,const P& b){P c{};for(int i=0;i<n;i++)c[i]=a[b[i]];return c;}
// Greedily generate the full enumerated automorphism group.
void generate(){P id{};for(int i=0;i<n;i++)id[i]=i;vector<P> g{id};unordered_set<string> s{key(id)};for(auto &a:aut)if(!s.count(key(a))){gens.push_back(a);for(size_t i=0;i<g.size();i++)for(auto &b:gens){P c=compose(b,g[i]);if(s.insert(key(c)).second)g.push_back(c);}}assert(g.size()==aut.size());}
// Called only when all proper subsets are good. A bad map must have full
// support (domain union image). By inversion its first support point may
// be assumed to belong to the domain. Track exactly the compatible autos.
bool extend_all(const vector<int>& vs,int i,M used,M source,M target,vector<int>& cand){
 if(cand.empty())return false;
 if(i==(int)vs.size())return true;
 M support=0, processed=0; for(int j=0;j<(int)vs.size();j++){support|=one(vs[j]);if(j<i)processed|=one(vs[j]);}
 int remain=(int)vs.size()-i; if(pop(processed&~(source|target))>remain || pop(support&~(source|target))>2*remain)return true;
 int x=vs[i];
 M avail=support&~used;
 for(M q=source;q;q&=q-1){int z=bit(q);avail&=(adj[x]&one(z))?adj[p[z]]:~adj[p[z]];}
 while(avail){int y=bit(avail);avail&=avail-1;vector<int> next;next.reserve(cand.size());for(int a:cand)if(aut[a][x]==y)next.push_back(a);p[x]=y;if(!extend_all(vs,i+1,used|one(y),source|one(x),target|one(y),next))return false;}
 return i==0 ? true : extend_all(vs,i+1,used,source,target,cand);
}
bool good(M s){vector<int> vs;for(M x=s;x;x&=x-1)vs.push_back(bit(x));vector<int> c(aut.size());iota(c.begin(),c.end(),0);return extend_all(vs,0,0,0,0,c);}
// Mark precisely an orbit under the verified generated group.
void mark(M s,int val,vector<uint8_t>& state){vector<M> todo{s};state[s]=val;for(size_t i=0;i<todo.size();i++)for(auto &a:gens){M t=mapmask(todo[i],a);if(!state[t]){state[t]=val;todo.push_back(t);}else assert(state[t]==val);}}
int main(int argc,char**argv){string type=argc>1?argv[1]:"clebsch";if(type!="clebsch"&&type!="rook"&&type!="schlafli")return 2;n=type=="schlafli"?27:16;full=(one(n)-1);vector<pair<int,int>> pairs;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pairs.push_back({i,j});for(int i=0;i<n;i++)for(int j=0;j<n;j++){bool a=false;if(i!=j){if(type=="clebsch"){int k=i^j;a=k==1||k==2||k==4||k==8||k==15;}else if(type=="rook")a=i/4==j/4||i%4==j%4;else if(i<12&&j<12)a=i/6==j/6||i%6==j%6;else if(i<12||j<12){int x=min(i,j)%6;auto [u,v]=pairs[max(i,j)-12];a=x!=u&&x!=v;}else{auto [u,v]=pairs[i-12];auto [x,y]=pairs[j-12];a=(u==x)+(u==y)+(v==x)+(v==y)==1;}}if(a)adj[i]|=one(j);}autos(0,0);generate();cerr<<type<<" automorphisms "<<aut.size()<<" generators "<<gens.size()<<endl;
 vector<uint8_t> state(size_t(1)<<n);state[0]=1; vector<M> layer{0}; vector<M> mins,maxs; long long tests=0,goodreps=1;
 // Grow every good orbit through every possible one-point addition.
 // Downward closure: if any parent is not good, the candidate is not good.
 // An unmarked parent at the previous layer cannot be good.
 for(int k=0;!layer.empty();k++){vector<M> next;for(M s:layer){bool maximal=true;for(M z=full&~s;z;z&=z-1){M t=s|one(bit(z));if(!state[t]){bool all=true;for(M q=t;q;q&=q-1)if(state[t^one(bit(q))]!=1){all=false;break;}bool ok=false;if(all){tests++;ok=good(t);if(!ok){mins.push_back(t);cerr<<"new minimal bad mask "<<t<<" order "<<pop(t)<<endl;}}mark(t,ok?1:2,state);if(ok){next.push_back(t);goodreps++;}}if(state[t]==1)maximal=false;}if(maximal)maxs.push_back(s);}cerr<<"order "<<k<<" EPPA orbit reps "<<layer.size()<<" minimal bad so far "<<mins.size()<<" tested "<<tests<<endl;layer=move(next);}
 auto describe=[&](M s){vector<int> deg;int e=0;for(M q=s;q;q&=q-1){int d=pop(adj[bit(q)]&s);deg.push_back(d);e+=d;}sort(deg.begin(),deg.end());cout<<s<<" k="<<pop(s)<<" edges="<<e/2<<" deg=";for(int d:deg)cout<<d<<",";cout<<" vertices=";for(M q=s;q;q&=q-1)cout<<bit(q)<<",";cout<<"\n";};cout<<"minimal obstructions "<<mins.size()<<"\n";for(M s:mins)describe(s);cout<<"maximal EPPA reps "<<maxs.size()<<"\n";for(M s:maxs)describe(s);cout<<"good orbit reps "<<goodreps<<"\n";
}
