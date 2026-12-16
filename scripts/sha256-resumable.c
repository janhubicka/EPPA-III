/* Stable text serialization of SHA256 chaining state for ordered restored
   byte streams. Not a hash-of-hashes. OpenSSL SHA256_CTX layout is not persisted;
   words, bit counters and the partial block are encoded explicitly.
   Usage: sha256-resumable INITIAL_OR_STATE OUTPUT_STATE < bytes
   Use "-" for INITIAL. Prints the digest of the entire prefix. */
#include <openssl/sha.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
static void require(int ok) { if (!ok) {fputs("invalid SHA state or IO failure\n", stderr); exit(1);} }
int main(int argc, char **argv) {
 SHA256_CTX c, copy;
 unsigned char b[1024*1024], digest[SHA256_DIGEST_LENGTH];
 unsigned int v, lo, hi, n;
 unsigned long long total=0;
 require(argc==3 && strcmp(argv[2],"-")!=0 && strcmp(argv[1],argv[2])!=0);
 require(SHA256_Init(&c)==1);
 if(strcmp(argv[1],"-")!=0){
   FILE *f=fopen(argv[1],"r"); require(f!=NULL);
   char hdr[40]; require(fscanf(f,"%39s",hdr)==1 && !strcmp(hdr,"eppa-sha256-state-v1"));
   require(fscanf(f,"%x %x %u",&hi,&lo,&n)==3 && n<64 && !(lo&7) && (((lo>>3)&63)==n));
   c.Nh=hi;c.Nl=lo;c.num=n;
   total=(((unsigned long long)hi<<32)|lo)>>3;
   for(unsigned i=0;i<8;i++){require(fscanf(f,"%x",&v)==1);c.h[i]=v;}
   memset(c.data,0,sizeof c.data);
   for(unsigned i=0;i<n;i++){require(fscanf(f,"%2x",&v)==1 && v<256);((unsigned char*)c.data)[i]=(unsigned char)v;}
   require(fscanf(f,"%39s",hdr)==EOF && !ferror(f));require(fclose(f)==0);
 }
 size_t count;
 while((count=fread(b,1,sizeof b,stdin))>0){
   require(total<=UINT64_MAX/8-count);total+=count;
   require(SHA256_Update(&c,b,count)==1);
 }
 require(!ferror(stdin));
 copy=c;require(SHA256_Final(digest,&copy)==1);
 FILE *f=fopen(argv[2],"wx");require(f!=NULL);
 require(fprintf(f,"eppa-sha256-state-v1\n%08x %08x %u\n",c.Nh,c.Nl,c.num)>0);
 for(unsigned i=0;i<8;i++)require(fprintf(f,"%08x ",c.h[i])>0);
 require(fputc('\n',f)!=EOF);
 for(unsigned i=0;i<c.num;i++)require(fprintf(f,"%02x ",((unsigned char*)c.data)[i])>0);
 require(fputc('\n',f)!=EOF);require(fclose(f)==0);
 for(unsigned i=0;i<sizeof digest;i++)printf("%02x",digest[i]);
 printf("  %llu\n",total);
 return 0;
}
