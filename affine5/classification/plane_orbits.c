// independent check: every proper 2-colouring of AG(2,5) with >=15 red points is equivalent under AGL(2,5) to exactly one listed mask
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){unsigned ln[30];int n=0;for(int a=0;a<5;a++){unsigned m=0;for(int y=0;y<5;y++)m|=1u<<(a+5*y);ln[n++]=m;}for(int s=0;s<5;s++)for(int b=0;b<5;b++){unsigned m=0;for(int x=0;x<5;x++)m|=1u<<(x+5*((s*x+b)%5));ln[n++]=m;}
 unsigned char*S=calloc(1<<22,1);long tot=0;for(unsigned m=0;m<(1u<<25);m++){if(__builtin_popcount(m)<15)continue;int ok=1;for(int i=0;i<30&&ok;i++){unsigned t=m&ln[i];if(t==0||t==ln[i])ok=0;}if(ok){S[m>>3]|=1<<(m&7);tot++;}}
 printf("proper colourings with >=15 red: %ld\n",tot);long cov=0;int k=0;unsigned m;FILE*f=fopen(v[1],"r");while(fscanf(f,"%u",&m)==1){long o=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int cc=0;cc<5;cc++)for(int d=0;d<5;d++){if((a*d-b*cc+25)%5==0)continue;for(int e=0;e<5;e++)for(int g=0;g<5;g++){unsigned r=0;for(int y=0;y<5;y++)for(int x=0;x<5;x++)if(m>>(x+5*y)&1)r|=1u<<((a*x+b*y+e)%5+5*((cc*x+d*y+g)%5));if(S[r>>3]>>(r&7)&1){S[r>>3]&=~(1<<(r&7));o++;}}}cov+=o;k++;printf(" mask %u size %d orbit %ld\n",m,__builtin_popcount(m),o);}
 printf("%d masks cover %ld, uncovered %ld\n",k,cov,tot-cov);}
