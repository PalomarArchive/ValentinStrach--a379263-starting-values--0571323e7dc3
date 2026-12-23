#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
static vector<u> spf; static u M; static vector<u> P; static const ull UB=1ull<<32; static const u MP=1u<<22;
static void init(u m){M=m;spf.assign(M,0);for(u p=2;(ull)p*p<M;p++)if(!spf[p])for(ull q=(ull)p*p;q<M;q+=p)if(!spf[q])spf[q]=p;for(u p=2;p<M;p++)if(!spf[p]){spf[p]=p; if(p<66000)P.push_back(p);}}
// Simulation exacte. nx[p] = plus petit multiple de p non encore vu comme utilise.
struct Sim{ vector<ull> st; vector<u> nx, no; vector<u> touched; unordered_set<u> big; u mx;
 Sim():st(1<<16),nx(MP),no(MP){}
 bool used(ull t){ ull w=t>>6; return w<st.size()&&(st[w]>>(t&63)&1);}
 void put(u t){ ull w=t>>6; if(w>=st.size()) st.resize(w+w/4+1); st[w]|=1ull<<(t&63);}
 static void F(u x,u*a,int&c){c=0; while(x>1){u p=0; if(x<M)p=spf[x]; else {p=x; for(u d:P){ if((ull)d*d>x) break; if(x%d==0){p=d;break;} }} while(x%p==0)x/=p; a[c++]=p;}}
 // renvoie la longueur si blocage, -2 si N atteint
 long run(u i,u j,u k,long N,u*last){ fill(st.begin(),st.end(),0ull); for(u p:touched) nx[p]=no[p]=0; touched.clear(); big.clear(); put(i);put(j);put(k); long n=3; mx=0;
  u pi[12],pj[12],pk[12]; int ni,nj,nk; F(i,pi,ni);F(j,pj,nj);F(k,pk,nk);
  while(n<N){ ull best=ULLONG_MAX; bool cand=false;
   for(int w=0;w<nj+nk;w++){ u p=w<nk?pk[w]:pj[w-nk]; bool sk=false; for(int a=0;a<ni;a++) if(pi[a]==p) sk=true; if(sk) continue; cand=true;
     bool iev=ni&&pi[0]==2;
     auto scan=[&](ull m,ull d){ for(ull t=m;t<best;t+=d) if(!used(t)){ bool ok=true; for(int a=0;a<ni;a++) if(t%pi[a]==0){ok=false;break;} if(ok){best=t;break;} } };
     if(p>=MP){ scan(p,p); continue; }
     if(!no[p]&&!nx[p]){ touched.push_back(p); nx[p]=p==2?2:2*p; no[p]=p; }
     // no : multiples impairs (p impair) ; nx : multiples pairs
     if(p!=2){ ull m=no[p]; while(used(m))m+=2ull*p; no[p]=m; scan(m,2ull*p); }
     if(!iev){ ull m=nx[p],d=p==2?2:2ull*p; while(used(m))m+=d; nx[p]=m; scan(m,d); } }
   if(!cand){ last[0]=i;last[1]=j;last[2]=k; return n; }
   if(best>4000000000ull) return -9; put(best); if(best>mx)mx=best; i=j;j=k;k=best; memcpy(pi,pj,sizeof pi);ni=nj;memcpy(pj,pk,sizeof pj);nj=nk;F(k,pk,nk); n++; }
  last[0]=i;last[1]=j;last[2]=k; return -2; } };
