#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int M,N,ND,NL; static int (*L)[5]; static int *TH; // TH[p*ND+j]=line
static int *DIR;
static unsigned long long s_=88172645463325252ULL; static inline unsigned long long rnd(){s_^=s_<<13;s_^=s_>>7;s_^=s_<<17;return s_;}
static int addp(int a,int b,int t){int r=0,pw=1;for(int i=0;i<M;i++){r+=pw*(((a%5)+t*(b%5))%5);a/=5;b/=5;pw*=5;}return r;}
static void setup(int m){M=m;N=1;for(int i=0;i<m;i++)N*=5;DIR=(int*)malloc(sizeof(int)*N);ND=0;for(int v=1;v<N;v++){int z=v;while(z%5==0)z/=5;if(z%5==1)DIR[ND++]=v;}
 NL=N*ND/5;L=(int(*)[5])malloc(sizeof(int)*5*NL);TH=(int*)malloc(sizeof(int)*N*ND);memset(TH,-1,sizeof(int)*N*ND);int n=0;
 for(int a=0;a<N;a++)for(int j=0;j<ND;j++)if(TH[a*ND+j]<0){for(int t=0;t<5;t++){int p=addp(a,DIR[j],t);L[n][t]=p;TH[p*ND+j]=n;}n++;}}
