// Second programme, independant de core*.h : pointeurs par (premier, classe du cofacteur mod 6), controle par pgcd,
// factorisation par division, ensemble utilise = vector<bool>. Usage : verif i j k
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <numeric>
#include <unordered_map>
#include <array>
#include <cstdint>
using namespace std; typedef uint64_t U;
vector<uint32_t> gp; // plus grand facteur premier, table jusqu'a T
int main(int c,char**v){ const U T=30000000; gp.assign(T,1); for(U p=2;p<T;p++) if(gp[p]==1) for(U q=p;q<T;q+=p) gp[q]=p;
 vector<uint32_t> pr; for(U p=2;p<70000;p++) if(gp[p]==p) pr.push_back(p);
 auto fac=[&](U x){ vector<U> f; for(size_t t=0;x>=T&&t<pr.size()&&(U)pr[t]*pr[t]<=x;t++) if(x%pr[t]==0){ f.push_back(pr[t]); while(x%pr[t]==0)x/=pr[t]; }
   if(x>=T){f.push_back(x);x=1;} while(x>1){U p=gp[x]; f.push_back(p); while(x%p==0)x/=p;} return f; };
 vector<bool> us(8000000000ull); U a=atoll(v[1]),b=atoll(v[2]),d=atoll(v[3]); us[a]=us[b]=us[d]=true; U n=3,mx=0; auto F=fac(b),G=fac(d); 
 unordered_map<U,array<U,6>> lo; lo.reserve(1<<22);
 for(;;){ U best=~0ull; for(auto*L:{&G,&F}) for(U p:*L){ if(a%p==0) continue; auto it=lo.find(p); if(it==lo.end()) it=lo.emplace(p,array<U,6>{6,1,2,3,4,5}).first;
    for(int r=0;r<6;r++){ if((a%2==0&&r%2==0)||(a%3==0&&r%3==0)) { if(p>3||(p==2&&(a%2==0||r%3==0&&a%3==0))||(p==3&&r%2==0&&a%2==0)) continue; }
      U&m=it->second[r]; while(m*p<8000000000ull&&us[m*p]) m+=6; for(U t=m;t*p<best;t+=6) if(t*p<8000000000ull&&!us[t*p]&&gcd(t*p,a)==1){best=t*p;break;} } }
  if(best==~0ull) break; if(gcd(best,b)==1&&gcd(best,d)==1){puts("ERREUR");return 1;} us[best]=true; if(best>mx)mx=best; a=b;b=d;d=best;F=G;G=fac(d);n++; }
 printf("longueur %lu fin %lu %lu %lu max %lu\n",n,a,b,d,mx); }
