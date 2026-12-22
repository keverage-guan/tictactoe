// prove.cpp -- search program. Reads positions from positions.txt, writes a certificate of threat-based wins to stdout.
// Build: g++ -O3 -march=native -o prove prove.cpp      Run: ./prove < positions.txt > certificate.txt   (well under an hour)
// Nothing here needs to be trusted: check.rs verifies the output independently.

#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32; typedef unsigned long long u64;
// cell: hi<<16|lo bitplanes, symbol = 2*hi+lo, reversal = complement
typedef u32 Cell; int M; u32 FULL;
inline u32 HI(Cell c){return c>>16;} inline u32 LO(Cell c){return c&0xffff;}
inline Cell mk(u32 h,u32 l){return (h<<16)|l;}
Cell parse(const string&s){u32 h=0,l=0;for(size_t i=0;i<s.size();i++){int v=s[i]-'0';if(v&2)h|=1u<<i;if(v&1)l|=1u<<i;}return mk(h,l);}
string nm(Cell c){string r;for(int i=0;i<M;i++)r+=char('0'+2*((HI(c)>>i)&1)+((LO(c)>>i)&1));return r;}
// other two cells on the line through a,b ; false if not collinear
inline bool line(Cell a,Cell b,Cell&c,Cell&d){
  u32 x=a^b; u32 D=(x>>16)|(x&0xffff);
  u32 A=(HI(a)^LO(a))&D; if(A&&A!=D)return false;
  u32 B=(HI(b)^LO(b))&D; if(B&&B!=D)return false;
  u32 hh=(x>>16)&D; if(hh&&hh!=D)return false;
  // class of a: A (0:{0,3},D:{1,2}); 
  u32 ah=HI(a)&D, ch=HI(a)&~D, cl=LO(a)&~D;
  // four cells of the line param by symbol u at coords with orientation F: orientation by ah. symbols: a-> 'ah pattern' p with class A.
  // cells: (p,p) (class0), (~p,~p), (p,~p) (class1), (~p,p)
  u32 p=ah,np=D&~ah; Cell base=mk(ch,cl);
  Cell L0=base|mk(p,p),L1=base|mk(np,np),L2=base|mk(p,np),L3=base|mk(np,p);
  // reversal ambiguity: class-1 cells (p,~p) and (~p,p) are the inner two, class 0 the outer two : same set either way
  Cell r[2];int n=0;for(Cell z:{L0,L1,L2,L3})if(z!=a&&z!=b){if(n<2)r[n]=z;n++;}
  if(n!=2)return false; c=r[0];d=r[1];return true;}
struct Pos{vector<Cell>x,o;u64 h=0;} P;
inline u64 mixh(u64 z){z+=0x9E3779B97F4A7C15ULL;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
inline void put(Cell c,int p){(p==1?P.x:P.o).push_back(c);P.h^=mixh(((u64)c<<2)|p);}
inline void pop(int p){auto&v=(p==1?P.x:P.o);P.h^=mixh(((u64)v.back()<<2)|p);v.pop_back();}
inline int at(Cell c){for(Cell z:P.x)if(z==c)return 1;for(Cell z:P.o)if(z==c)return 2;return 0;}
// completion cells of open threes of player p through its stone c
void thr(Cell c,int p,vector<Cell>&out){auto&v=(p==1?P.x:P.o);Cell a,b;for(Cell z:v)if(z!=c&&line(c,z,a,b)){int s=at(a),t=at(b);Cell e;if(s==p&&t==0)e=b;else if(t==p&&s==0)e=a;else continue;if(find(out.begin(),out.end(),e)==out.end())out.push_back(e);}}
void allthr(int p,vector<Cell>&out){auto v=(p==1?P.x:P.o);for(Cell c:v)thr(c,p,out);}
const Cell NONE=0xffffffffu;
long long nodes,NL=1500;int MAXD=9; unordered_map<u64,int> tt;
bool vcfr(int depth,Cell ofc,vector<Cell>&seq){
  if(depth==0||++nodes>NL)return false;
  auto it=tt.find(P.h);if(it!=tt.end()&&it->second>=depth)return false;
  pair<Cell,Cell> mv[600];int n=0;Cell a,b;
  for(size_t i=0;i<P.x.size();i++)for(size_t j=i+1;j<P.x.size();j++)if(line(P.x[i],P.x[j],a,b)&&!at(a)&&!at(b)&&n<598){
    if(ofc==NONE||ofc==a)mv[n++]={a,b}; if(ofc==NONE||ofc==b)mv[n++]={b,a};}
  sort(mv,mv+n);
  for(int i=0;i+1<n;i++)if(mv[i].first==mv[i+1].first){seq.push_back(mv[i].first);seq.push_back(mv[i].second);seq.push_back(mv[i+1].second);return true;}
  if(depth>1)for(int i=0;i<n;i++){
    put(mv[i].first,1);put(mv[i].second,2);
    vector<Cell> t;thr(mv[i].second,2,t);bool ok=false;
    if(t.size()<2){seq.push_back(mv[i].first);seq.push_back(mv[i].second);ok=vcfr(depth-1,t.empty()?NONE:t[0],seq);if(!ok){seq.pop_back();seq.pop_back();}}
    pop(2);pop(1);if(ok)return true;}
  tt[P.h]=depth;return false;}
unordered_map<u64,vector<Cell>> vc;
bool vcf(Cell ofc,vector<Cell>&seq){seq.clear();u64 key=P.h^mixh(ofc);auto it=vc.find(key);if(it!=vc.end()){seq=it->second;return !seq.empty();}
  nodes=0;bool r=false;for(int d=3;d<=MAXD&&!r;d+=2){tt.clear();r=vcfr(d,ofc,seq);if(nodes>NL)break;}
  if(vc.size()>2000000)vc.clear();vc[key]=seq;return r;}
bool sim(const vector<Cell>&seq){ // is seq still a forced win with X to move here?
  int n=0;bool ok=true;size_t i=0;Cell f=NONE;{vector<Cell>t;allthr(2,t);if(t.size()>1)return false;if(t.size())f=t[0];}
  for(;i+3<seq.size();i+=2){Cell x=seq[i],o=seq[i+1];if(at(x)||at(o)||(f!=NONE&&f!=x)){ok=false;break;}
    put(x,1);vector<Cell>t;thr(x,1,t);if(find(t.begin(),t.end(),o)==t.end()){pop(1);ok=false;break;}
    put(o,2);n++;vector<Cell>u;thr(o,2,u);if(u.size()>1){ok=false;break;}f=u.empty()?NONE:u[0];}
  if(ok){Cell x=seq[i],a=seq[i+1],c=seq[i+2];if(at(x)||at(a)||at(c)||(f!=NONE&&f!=x))ok=false;}
  while(n--){pop(2);pop(1);}return ok;}

unordered_map<u64,char> mx,mo; long long wc=0,WCL=(long long)1e18;
bool WX(int q,int f);
void uniq(vector<Cell>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
void nbrs(Cell a,vector<Cell>&out){u32 A=HI(a)^LO(a);for(u32 cls:{FULL&~A,FULL&A})for(u32 D=cls;D;D=(D-1)&cls){u32 p=HI(a)&D,np=D&~p;Cell base=mk(HI(a)&~D,LO(a)&~D);for(Cell z:{base|mk(p,p),base|mk(np,np),base|mk(p,np),base|mk(np,p)})if(z!=a)out.push_back(z);}}
// O replies that can disturb the pending sequence seq (all others lose to seq)
void relevant(const vector<Cell>&seq,vector<Cell>&hard,vector<Cell>&soft){Cell a,b;
  for(size_t i=0;i<P.o.size();i++)for(size_t j=i+1;j<P.o.size();j++)if(line(P.o[i],P.o[j],a,b)&&!at(a)&&!at(b)){hard.push_back(a);hard.push_back(b);}
  for(Cell c:seq)hard.push_back(c);uniq(hard);
  vector<Cell> all=P.o;size_t n0=all.size();for(size_t i=1;i+3<seq.size();i+=2)all.push_back(seq[i]);
  for(size_t i=0;i<all.size();i++)for(size_t j=max(i+1,n0);j<all.size();j++)if(line(all[i],all[j],a,b)){if(!at(a))soft.push_back(a);if(!at(b))soft.push_back(b);}
  uniq(soft);vector<Cell> s2;for(Cell c:soft)if(!binary_search(hard.begin(),hard.end(),c))s2.push_back(c);soft=s2;}
bool WO(int q,int f){wc++;
  {vector<Cell> t;allthr(1,t);if(t.size()>1)return true;if(t.size()==1){put(t[0],2);bool r=WX(q,f);pop(2);return r;}}
  u64 key=(P.h*31+q+0x55)*7+f;auto it=mo.find(key);if(it!=mo.end())return it->second;
  vector<Cell> seq;if(!vcf(NONE,seq))return mo[key]=false;
  if(wc>WCL)return false;
  vector<Cell> hard,soft;relevant(seq,hard,soft);bool res=true;
  for(auto*v:{&hard,&soft})for(Cell c:*v)if(res){put(c,2);bool w=sim(seq)||WX(q,f);pop(2);res=w;}
  if(!res&&wc>WCL)return false;
  return mo[key]=res;}
int CMAX=1000;
vector<Cell> BOARD; // X's candidate cells: a coarse sub-board containing all X stones
void setBoard(const vector<u32>&grp){BOARD.clear();int g=grp.size();for(int k=0;k<(1<<(2*g));k++){u32 h=0,l=0;int t=k;for(int i=0;i<g;i++){if(t&2)h|=grp[i];if(t&1)l|=grp[i];t>>=2;}BOARD.push_back(mk(h,l));}}
void cands(vector<pair<int,Cell>>&quiet,vector<Cell>&force){Cell a,b;
  for(Cell y:BOARD){if(at(y))continue;int n=0;for(Cell x:P.x)if(line(x,y,a,b)&&at(a)!=2&&at(b)!=2)n++;if(n<2)continue;
    put(y,1);vector<Cell> sq,t1;thr(y,1,t1);if(t1.size())force.push_back(y);else if(vcf(NONE,sq))quiet.push_back({(int)sq.size()-4*n,y});pop(1);}
  sort(quiet.begin(),quiet.end());if((int)quiet.size()>CMAX)quiet.resize(CMAX);}
bool WX(int q,int f){
  vector<Cell> t;allthr(1,t);if(t.size())return true;
  vector<Cell> u;allthr(2,u);if(u.size()>1)return false;vector<Cell> seq;
  if(u.size()==1){if(vcf(u[0],seq))return true;put(u[0],1);bool r=WO(q,f);pop(1);return r;}
  if(vcf(NONE,seq))return true;if((q==0&&f==0)||q==0||wc>WCL)return false;
  u64 key=(P.h*37+q+0x99)*7+f;auto it=mx.find(key);if(it!=mx.end())return it->second;
  vector<pair<int,Cell>> quiet;vector<Cell> force;cands(quiet,force);bool res=false;
  for(auto&p:quiet){put(p.second,1);bool r=WO(q-1,f);pop(1);if(r){res=true;break;}if(wc>WCL)return false;}
  if(!res&&f>0)for(Cell c:force){put(c,1);bool r=WO(q,f-1);pop(1);if(r){res=true;break;}if(wc>WCL)return false;}
  return mx[key]=res;}
bool vct(int Q,int F,long long lim){WCL=wc+lim;for(int s=0;s<=Q+F;s++)for(int f=0;f<=min(s,F);f++){int q=s-f;if(q>Q)continue;if(WX(q,f))return true;if(wc>WCL)return false;}return false;}
void setM(int m){M=m;FULL=(1u<<m)-1;}

// Proof-tree generator. Items on stdin: "X-words / O-words | exceptional replies". For each item, for every O reply q (all 4^4 seeds, plus
// two-symbol blow-ups that can meet the fibre board, plus "pass"), search a threat-only win on the fibre board and print its tree.
mt19937_64 rg(7); string outb; long long nodesOut=0;
void C1(Cell c){for(int i=0;i<M;i++)outb+=char('0'+2*((HI(c)>>i)&1)+((LO(c)>>i)&1));outb+=' ';}
bool eO(int q,int f);
bool eX(int q,int f){nodesOut++;
  vector<Cell> u;allthr(2,u);vector<Cell> seq;
  if(u.size()==1){if(vcf(u[0],seq)){outb+="W ";for(Cell c:seq)C1(c);outb+="; ";return true;}outb+="M ";C1(u[0]);put(u[0],1);bool r=eO(q,f);pop(1);return r;}
  if(vcf(NONE,seq)){outb+="W ";for(Cell c:seq)C1(c);outb+="; ";return true;}
  vector<pair<int,Cell>> quiet;vector<Cell> force;cands(quiet,force);
  for(auto&p:quiet){put(p.second,1);bool r=WO(q-1,f);if(r){outb+="M ";C1(p.second);r=eO(q-1,f);pop(1);return r;}pop(1);}
  if(f>0)for(Cell c:force){put(c,1);bool r=WO(q,f-1);if(r){outb+="M ";C1(c);r=eO(q,f-1);pop(1);return r;}pop(1);}
  return false;}
bool eO(int q,int f){
  {vector<Cell> t;allthr(1,t);if(t.size()>1){outb+="D ";return true;}if(t.size()==1){outb+="F ";put(t[0],2);bool r=eX(q,f);pop(2);return r;}}
  vector<Cell> seq;if(!vcf(NONE,seq))return false;outb+="P ";for(Cell c:seq)C1(c);outb+="; ";
  vector<Cell> hard,soft;relevant(seq,hard,soft);hard.insert(hard.end(),soft.begin(),soft.end());
  for(Cell c:hard){put(c,2);if(!sim(seq)){outb+="E ";C1(c);if(!eX(q,f)){pop(2);return false;}}pop(2);}
  outb+=". ";return true;}
bool attempt(int q,int f,long long lim){WCL=wc+lim;if(!WX(q,f))return false;WCL=(long long)1e18;size_t s0=outb.size();bool r=eX(q,f);if(!r){outb.resize(s0);fprintf(stderr,"emit failure\n");}return r;}
bool prove(const vector<u32>&FIB,int&how){
  setBoard(FIB);how=1;
  static const int plan[][3]={{0,0,50},{1,0,400},{1,1,1000},{2,0,2000},{2,1,6000},{1,2,20000},{2,2,60000}};
  for(auto&p:plan)if(p[0]+p[1]<2)if(attempt(p[0],p[1],p[2]))return true;
  if(M>4){ // board spanned by groups of identical coordinates
    map<vector<int>,u32> g;for(int i=0;i<M;i++){vector<int> c;for(Cell z:P.x)c.push_back(2*((HI(z)>>i)&1)+((LO(z)>>i)&1));for(Cell z:P.o)c.push_back(2*((HI(z)>>i)&1)+((LO(z)>>i)&1));g[c]|=1u<<i;}
    if(g.size()<=5){vector<u32> G;for(auto&x:g)G.push_back(x.second);mx.clear();mo.clear();setBoard(G);how=4;for(auto&p:plan)if(p[0]<2||p[1]<2)if(attempt(p[0],p[1],p[2])){mx.clear();mo.clear();return true;}mx.clear();mo.clear();}}
  setBoard(FIB);how=1;for(auto&p:plan)if(p[0]+p[1]>=2)if(attempt(p[0],p[1],p[2]))return true;
  if(M>4)for(int r=0;r<40;r++){vector<u32> g=FIB;for(int z=0;z<1+r%2;z++){vector<int> c;for(size_t i=0;i<g.size();i++)if(__builtin_popcount(g[i])>1)c.push_back(i);if(c.empty())break;int i=c[rg()%c.size()];u32 m=0;do{m=g[i]&(u32)rg();}while(m==0||m==g[i]);g[i]&=~m;g.push_back(m);}
    mx.clear();mo.clear();setBoard(g);how=2;bool ok=attempt(2,1,4000);mx.clear();mo.clear();if(ok)return true;}
  setBoard(FIB);how=3;return attempt(3,2,300000);}
int main(int argc,char**argv){NL=1000;string ln;long long tot=0,fail=0,split=0,deep=0;
  while(getline(cin,ln)){if(ln.empty())continue;auto T0=clock();stringstream ss(ln);string w;vector<string> xs,os,ex;int st=0;while(ss>>w){if(w=="/"){st=1;continue;}if(w=="|"){st=2;continue;}(st==0?xs:st==1?os:ex).push_back(w);}
    printf("ITEM %s\n",ln.c_str());long long t0=tot,f0=fail,n0=nodesOut;string fs;

    // twin fibres: all stones of the item agree on them
    int cl[4];string key[4];for(int k=0;k<4;k++){for(auto&w:xs)key[k]+=w[k];for(auto&w:os)key[k]+=w[k];cl[k]=k;for(int j=0;j<k;j++)if(key[j]==key[k]){cl[k]=cl[j];break;}}
    typedef array<int,4> Vq; // bit masks
    auto put4=[&](const Vq*v,vector<u32>&FIB,string&p){vector<string> X(xs.size()),O(os.size());int at0=0;p="";FIB.clear();
      for(int k=0;k<4;k++){int n=v?__builtin_popcount((*v)[k]):1;FIB.push_back(((1u<<n)-1)<<at0);at0+=n;for(int s=0;s<4;s++)if(v?((*v)[k]>>s&1):s==0){for(size_t i=0;i<xs.size();i++)X[i]+=xs[i][k];for(size_t i=0;i<os.size();i++)O[i]+=os[i][k];if(v)p+=char('0'+s);}}
      setM(at0);P.x.clear();P.o.clear();P.h=0;for(auto&s:X)put(parse(s),1);for(auto&s:O)put(parse(s),2);};
    map<Vq,int> state; // 1 isolated, 2 exceptional, 3 proved, 4 failed, 5 occupied
    auto isolated=[&](const Vq&v){for(int k=0;k<4;k++)if(__builtin_popcount(v[k])>2)return true;vector<u32> F;string p;put4(&v,F,p);if(M==4)return false;Cell q=parse(p);setBoard(F);Cell c,d;for(Cell z:BOARD)if(line(q,z,c,d))return false;return true;};
    auto one=[&](const Vq*v,bool&occ){vector<u32> FIB;string p;put4(v,FIB,p);occ=false;if(v){Cell q=parse(p);if(at(q)){occ=true;return false;}put(q,2);}
      tot++;outb.clear();int how=0;auto t1=clock();bool ok=prove(FIB,how);double dt=(double)(clock()-t1)/CLOCKS_PER_SEC;
      if(dt>5){fprintf(stderr,"  slow ");if(v)for(int k=0;k<4;k++){for(int s=0;s<4;s++)if((*v)[k]>>s&1)fprintf(stderr,"%d",s);fprintf(stderr," ");}fprintf(stderr,"%.0fs how=%d ok=%d\n",dt,how,(int)ok);}
      if(ok){if(how==2)split++;if(how==3)deep++;printf("Q");if(!v)printf(" pass");else for(int k=0;k<4;k++){printf(" ");for(int s=0;s<4;s++)if((*v)[k]>>s&1)printf("%d",s);}printf(" : %s\n",outb.c_str());}
      if(mo.size()>1000000)mo.clear();if(mx.size()>1000000)mx.clear();if(vc.size()>1500000)vc.clear();return ok;};
    auto eval=[&](const Vq&v,bool search){auto it=state.find(v);if(it!=state.end())return it->second;
      int r=0;if(isolated(v))r=1;else{vector<u32> F;string p;put4(&v,F,p);if(M==4)for(auto&e:ex)if(e==p)r=2;}
      if(!r){if(!search)return 0;bool occ;bool ok=one(&v,occ);r=occ?5:ok?3:4;}
      return state[v]=r;};
    bool occ;if(!one(nullptr,occ)){fail++;fs+=" pass";}
    // order raw patterns by size; each must reduce to a good one
    vector<pair<int,Vq>> raw;for(int a=1;a<16;a++)for(int b=1;b<16;b++)for(int c=1;c<16;c++)for(int d=1;d<16;d++)raw.push_back({__builtin_popcount(a)+__builtin_popcount(b)+__builtin_popcount(c)+__builtin_popcount(d),Vq{a,b,c,d}});
    stable_sort(raw.begin(),raw.end(),[](auto&x,auto&y){return x.first<y.first;});
    map<vector<int>,bool> sigdone;bool fresh=true;
    // second-move items: only one fibre for each symbol of p1 has more than one coordinate
    bool big[4]={true,true,true,true};if(xs.size()==2)for(int k=0;k<4;k++){big[k]=false;}
    if(xs.size()==2)for(char c='0';c<'4';c++){int b=-1;for(int k=0;k<4;k++)if(os[0][k]==c&&xs[1][k]=='0'){b=k;break;}if(b<0)for(int k=0;k<4;k++)if(os[0][k]==c){b=k;break;}if(b>=0)big[b]=true;}
    for(auto&rv:raw){const Vq&v=rv.second;
      {bool skip=false;for(int k=0;k<4;k++)if(!big[k]&&__builtin_popcount(v[k])>1)skip=true;if(skip)continue;}
      if(rv.first==4){vector<u32> F;string p;put4(&v,F,p);if(at(parse(p)))continue;}
      // multiplicities per class
      vector<int> m(16,0);for(int k=0;k<4;k++)for(int s=0;s<4;s++)if(v[k]>>s&1)m[4*cl[k]+s]++;
      auto it=sigdone.find(m);if(it!=sigdone.end())continue;
      // candidates: all quadruples with 1<=m'<=m on the same support, smallest first
      vector<pair<int,Vq>> cand;auto sup=[](const vector<int>&n){int z=0;for(int i=0;i<16;i++)if(n[i])z|=1<<i;return z;};
      static map<int,vector<int>> bysup;static vector<vector<int>> msig;if(fresh){bysup.clear();msig.clear();for(size_t i=0;i<raw.size();i++){vector<int> n(16,0);for(int k=0;k<4;k++)for(int s=0;s<4;s++)if(raw[i].second[k]>>s&1)n[4*cl[k]+s]++;msig.push_back(n);bysup[sup(n)].push_back(i);}fresh=false;}
      for(int i:bysup[sup(m)]){if(raw[i].first>rv.first)break;bool ok=true;for(int j=0;j<16&&ok;j++)ok=msig[i][j]<=m[j];if(ok)cand.push_back(raw[i]);}
      bool good=false;for(auto&c:cand){int r=eval(c.second,false);if(r>=1&&r<=3){good=true;break;}}
      if(!good)for(auto&c:cand){int r=eval(c.second,true);if(r>=1&&r<=3){good=true;break;}}
      sigdone[m]=good;if(!good){fail++;fs+=" ";for(int k=0;k<4;k++){if(k)fs+=".";for(int s=0;s<4;s++)if(v[k]>>s&1)fs+=char('0'+s);}}}
    fflush(stdout);fprintf(stderr,"%s : replies %lld fail %lld%s nodes %lld split %lld deep %lld t=%.0f\n",ln.c_str(),tot-t0,fail-f0,fs.c_str(),nodesOut-n0,split,deep,(double)(clock()-T0)/CLOCKS_PER_SEC);}
  printf("END\n");}
