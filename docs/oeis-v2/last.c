/* Prefix length 2^31. Store each term's occurrence rank at birth.
   Restore the penultimate rank only when the two values coincide. */
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
int main(void) {
  uint64_t cap=20000000, *count=calloc(cap,sizeof *count),last[5001]={0};
  uint64_t a=0,b=1,ar=1,br=1,hi=1;
  assert(count);
  count[0]=count[1]=last[1]=1;
  for(uint64_t j=2;j<(1ULL<<31);j++){
    uint64_t c=ar+br+(a==b);
    assert(c<cap);
    if(c>hi)hi=c;
    if(c<=5000)last[c]=j;
    a=b;b=c;ar=br;br=++count[c];
    if(j==1270 || j==12703 || j==999999999 || j==(1ULL<<31)-1)
      printf("j=%"PRIu64" pair=%"PRIu64",%"PRIu64" largest=%"PRIu64"\n",j,a,b,hi);
    if(j==999999999) {
      FILE *in=fopen("b316984.txt","r"); assert(in);
      for(uint64_t k=0;k<=5000;k++) {
        uint64_t n,d;
        assert(fscanf(in,"%"SCNu64" %"SCNu64,&n,&d)==2 && k==n && last[n]==d);
      }
      fclose(in);
      puts("all 5001 finite last hits agree below 10^9");
    }
  }
  FILE *in=fopen("b316984.txt","r"); assert(in);
  for(uint64_t k=0;k<=5000;k++) {
    uint64_t n,d;
    assert(fscanf(in,"%"SCNu64" %"SCNu64,&n,&d)==2 && k==n && last[n]==d);
  }
  puts("all 5001 finite last hits agree below 2^31");
  free(count);fclose(in);
}
