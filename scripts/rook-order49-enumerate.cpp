#include <bits/stdc++.h>
using namespace std;
// rows are 7-bit masks; root vertices 0..6 rows, 7..13 columns.
pair<bool,bool> good(const array<int,7>& r) {
 int a[14]={};for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(r[i]>>j&1){a[i]|=1<<(7+j);a[7+j]|=1<<i;}
 int masks[2][300], cnt[2]={};bool same=false,opp=false;
 for(int i=0;i<14;i++){
  int x=a[i];while(x){int u=__builtin_ctz(x);x&=x-1;int y=x;while(y){int v=__builtin_ctz(y);y&=y-1;int m=(1<<i)|(1<<u)|(1<<v), t=i/7;
   for(int s=0;s<2;s++)for(int k=0;k<cnt[s];k++)if(!(m&masks[s][k])) {if(s==t)same=true;else opp=true;}
   masks[t][cnt[t]++]=m;
   if(same&&opp)return {false,false};
  }}
 }
 return {!same,!opp};
}
long long visits=0, leaves=0,maxima=0;set<string> answers;
void walk(array<int,7> r,int d,vector<int> cells,int mode){
 visits++;
 if(d==7){
  leaves++;
  bool maximal=true;
  for(int i=0;i<7&&maximal;i++)for(int j=0;j<7;j++)if(!(r[i]>>j&1)){auto t=r;t[i]|=1<<j;auto g=good(t);if(g.first||g.second){maximal=false;break;}}
  if(maximal){maxima++;string s;for(int x:r)s+=to_string(x)+",";if(answers.insert(s).second)cout<<s<<"\n";}
  return;
 }
 // Cells encode column sets having identical prefixes. Generate one representative per stabilizer orbit.
 function<void(int,int,vector<int>)> gen=[&](int ci,int mask,vector<int> next){
  if(ci==(int)cells.size()){
   if(d && mask<r[d-1])return;
   r[d]=mask;auto g=good(r);
   if(mode==0?g.first:g.second)walk(r,d+1,next,mode);
   r[d]=0;return;
  }
  int c=cells[ci], v=0;
  // choose high bits first for ascending numeric canonical form
  for(int k=0;;k++){
   auto n=next;if(c^v)n.push_back(c^v);if(v)n.push_back(v);
   gen(ci+1,mask|v,n);
   if(v==c)break;
   int remaining=c&~v;int bit=__builtin_ctz(remaining);v|=1<<bit;
  }
 };
 gen(0,0,{});
}
int main(){for(int mode=0;mode<2;mode++){walk({},0,{127},mode);cerr<<"mode "<<mode<<" visits "<<visits<<" leaves "<<leaves<<" maxima "<<maxima<<" unique "<<answers.size()<<"\n";}}
