// Canonicalization of an unordered-pair orbital partition, allowing a
// permutation of the orbital colours. For full graph automorphism groups,
// equality of these canonical partitions is exact permutation conjugacy.
// Input: n r and one printable byte (63+colour) for each unordered pair.
// Output: canonical-coordinate -> input vertex, canonical orbital partition.
#include <algorithm>
#include <cstddef>
#include <iomanip>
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

static int vertex_count=0;
static std::vector<std::vector<int>> automorphisms;
static void collect(int,int* p,int*,int,int,int){
  automorphisms.emplace_back(p,p+vertex_count);
}
static void require(bool b,const char* s){if(!b)throw std::runtime_error(s);}
static int pos(int a,int b){if(a>b)std::swap(a,b);return b*(b-1)/2+a;}
static void array(const std::vector<int>& a){
  std::cout<<"[";for(std::size_t i=0;i<a.size();++i){if(i)std::cout<<",";std::cout<<a[i];}std::cout<<"]";
}
static void canonicalize(int n,int r,const std::string& code){
  require(n>=2&&n<=62&&r>=1&&r<n,"invalid action dimensions");
  const int e=n*(n-1)/2;
  require(code.size()==static_cast<std::size_t>(e),"invalid partition length");
  std::vector<int> counts(r),colour(e);
  for(int k=0;k<e;++k){const int c=int(static_cast<unsigned char>(code[k]))-63;require(c>=0&&c<r,"invalid orbital colour");colour[k]=c;++counts[c];}
  require(std::all_of(counts.begin(),counts.end(),[&](int c){return c>0&&(2*c)%n==0;}),"missing or impossible transitive orbital");
  std::vector<int> vertices(n);std::iota(vertices.begin(),vertices.end(),0);
  vertex_count=n;automorphisms.clear();
  // One colour has the same partition in every labelling. Avoid a
  // particularly symmetric incidence graph in this trivial case.
  if(r>1){
    const int N=n+e+r,m=SETWORDSNEEDED(N);
    nauty_check(WORDSIZE,m,N,NAUTYVERSIONID);
    std::vector<graph> G(static_cast<std::size_t>(N)*m),canon(G.size());
    EMPTYGRAPH(G.data(),m,N);
    for(int j=1;j<n;++j)for(int i=0;i<j;++i){
      const int k=pos(i,j),v=n+k;
      ADDONEEDGE(G.data(),i,v,m);ADDONEEDGE(G.data(),j,v,m);ADDONEEDGE(G.data(),v,n+e+colour[k],m);
    }
    std::vector<int> lab(N),ptn(N,1),orbits(N);std::iota(lab.begin(),lab.end(),0);
    // Keep vertices, pair-incidence nodes and orbital nodes separate.
    ptn[n-1]=ptn[n+e-1]=ptn[N-1]=0;
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon=TRUE;options.defaultptn=FALSE;options.userautomproc=collect;
    statsblk stats{};
    densenauty(G.data(),lab.data(),ptn.data(),orbits.data(),&options,&stats,m,N,canon.data());
    require(!stats.errstatus,"orbital partition canonicalization failed");
    std::copy_n(lab.begin(),n,vertices.begin());
    auto check=vertices;std::sort(check.begin(),check.end());
    for(int i=0;i<n;++i)require(check[i]==i,"canonicalizer mixed vertex colours");
  }
  std::vector<int> renumber(r,-1);int next=0;std::string key;
  for(int j=1;j<n;++j)for(int i=0;i<j;++i){
    const int c=colour[pos(vertices[i],vertices[j])];
    if(renumber[c]<0)renumber[c]=next++;
    key+=char(63+renumber[c]);
  }
  require(next==r,"canonical partition lost orbital");
  std::vector<int> back(n);
  for(int i=0;i<n;++i)back[vertices[i]]=i;
  std::vector<std::vector<int>> normals,induced;
  for(const auto& a:automorphisms){
    std::vector<int> p(n),q(r,-1);
    for(int i=0;i<n;++i){require(a[vertices[i]]>=0&&a[vertices[i]]<n,"invalid normalizer");p[i]=back[a[vertices[i]]];}
    for(int j=1;j<n;++j)for(int i=0;i<j;++i){
      int c=key[pos(i,j)]-63,d=key[pos(p[i],p[j])]-63;
      require(q[c]==-1||q[c]==d,"normalizer splits orbital");q[c]=d;
    }
    auto sorted=q;std::sort(sorted.begin(),sorted.end());
    for(int i=0;i<r;++i)require(sorted[i]==i,"normalizer does not permute orbitals");
    bool trivial=true;for(int i=0;i<r;++i)if(q[i]!=i)trivial=false;
    // The kernel is irrelevant for searching mask orbits. Keep one
    // vertex map for each nontrivial induced generator.
    if(!trivial&&std::find(induced.begin(),induced.end(),q)==induced.end()){
      normals.push_back(p);induced.push_back(q);
    }
  }
  std::cout<<"{\"vertices\":";array(vertices);std::cout<<",\"key\":"<<std::quoted(key)<<",\"normalizer\":[";
  for(std::size_t i=0;i<normals.size();++i){if(i)std::cout<<",";std::cout<<"[";array(normals[i]);std::cout<<",";array(induced[i]);std::cout<<"]";}
  std::cout<<"]}\n";
}
int main(){
  try{
    int n,r;std::string code;
    while(std::cin>>n>>r>>code)canonicalize(n,r,code);
    require(std::cin.eof()&&!std::cin.bad()&&bool(std::cout.flush()),"action-index input/output failure");
    return 0;
  }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
