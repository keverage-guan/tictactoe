// All proper 2-colourings of AG(3,5) extending a given colouring of the plane z=0 (25-bit mask, bit x+5y = red).
// Plain backtracking with unit propagation: no symmetry, no learning, no SAT solver.
// usage: ./extend_plane mask [solutions_file]      (about 45 s per mask)
#include <bits/stdc++.h>
using namespace std;
#include "ag.h"
static int col[125],nr[775][2],trail_[200],tl=0,qh=0;static long long nodes=0;static vector<string> sols;
static void set1(int p,int c){col[p]=c;trail_[tl++]=p;}
static bool prop(){while(qh<tl){int p=trail_[qh++],c=col[p];bool bad=false;for(int j=0;j<31;j++)nr[TH[p*31+j]][c]++;
   for(int j=0;j<31;j++){int l=TH[p*31+j];if(nr[l][1-c])continue;if(nr[l][c]==5)bad=true;else if(nr[l][c]==4)for(int t=0;t<5;t++)if(col[L[l][t]]<0)set1(L[l][t],1-c);}
   if(bad)return false;}
  return true;}
static void undo(int m){while(tl>m){int p=trail_[--tl];if(tl<qh)for(int j=0;j<31;j++)nr[TH[p*31+j]][col[p]]--;col[p]=-1;}qh=min(qh,m);}
static void rec(){nodes++;static const double W[6]={0,0.1,0.5,2,0,0};int b=-1;double bs=-1;
  for(int p=0;p<125;p++)if(col[p]<0){double s0=0,s1=0;for(int j=0;j<31;j++){int*n=nr[TH[p*31+j]];if(n[0]&&n[1])continue;if(!n[1])s0+=W[n[0]];if(!n[0])s1+=W[n[1]];}
    double v=s0*s1+0.1*(s0+s1);if(v>bs){bs=v;b=p;}}
  if(b<0){string s;for(int i=0;i<125;i++)s+=char('0'+col[i]);sols.push_back(s);return;}
  for(int c=0;c<2;c++){int m=tl;set1(b,c);if(prop())rec();undo(m);}}
int main(int c,char**v){setup(3);unsigned m=atoi(v[1]);memset(col,-1,sizeof col);for(int p=0;p<25;p++)set1(p,m>>p&1);if(prop())rec();
  map<int,int> sz;for(auto&s:sols){sz[count(s.begin(),s.end(),'1')]++;for(int l=0;l<775;l++){int k=0;for(int t=0;t<5;t++)k+=s[L[l][t]]=='1';if(k==0||k==5){puts("BUG");return 1;}}}
  printf("mask %u (%d red): nodes %lld, proper extensions %zu",m,__builtin_popcount(m),nodes,sols.size());for(auto&x:sz)printf(", %d with %d red",x.second,x.first);puts("");
  if(c>2){FILE*f=fopen(v[2],"a");for(auto&s:sols)fprintf(f,"%s\n",s.c_str());fclose(f);}}
