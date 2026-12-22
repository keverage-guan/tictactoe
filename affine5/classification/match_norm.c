// for each solution: find centre z (unique point whose flip keeps it proper), then brute force A in GL(3,5) with col(z+Ax)=target(x) for x!=0
#include "ag.h"
static int mono(const char*c){for(int l=0;l<NL;l++){int s=0;for(int t=0;t<5;t++)s+=c[L[l][t]]-'0';if(s==0||s==5)return 1;}return 0;}
int main(int c,char**v){setup(3);char T[16][200];int nt=0;FILE*f=fopen("targets.txt","r");while(fscanf(f,"%199s",T[nt])==1)nt++;fclose(f);char s[200];
 while(scanf("%199s",s)==1){int R=0;for(int i=0;i<125;i++)R+=s[i]=='1';int z=-1,nz=0;for(int p=0;p<125;p++){s[p]^=1;if(!mono(s)){z=p;nz++;}s[p]^=1;}
  long cnt[16]={0};for(int a=1;a<125;a++)for(int b=1;b<125;b++)for(int d=1;d<125;d++){ // columns
     int im[125];im[0]=z;int e=z;im[1]=addp(z,a,1);im[5]=addp(z,b,1);im[25]=addp(z,d,1);
     int c1=s[im[1]],c5=s[im[5]],c25=s[im[25]];int any=0;for(int k=0;k<nt;k++)if(T[k][1]==c1&&T[k][5]==c5&&T[k][25]==c25)any|=1<<k;if(!any)continue;
     for(int x=1;x<125&&any;x++){int q=addp(addp(addp(z,a,x%5),b,x/5%5),d,x/25);if(q==z){any=0;break;}for(int k=0;k<nt;k++)if(any>>k&1&&T[k][x]!=s[q])any&=~(1<<k);}
     for(int k=0;k<nt;k++)if(any>>k&1)cnt[k]++;}
  printf("size %d proper %d centre %d (#flippable %d) matches per target:",R,!mono(s),z,nz);for(int k=0;k<nt;k++)printf(" %ld",cnt[k]);puts("");fflush(stdout);}}
