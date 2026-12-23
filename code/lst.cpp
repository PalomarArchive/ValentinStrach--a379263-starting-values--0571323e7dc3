#include "core4.h"
// lst fichier sortie Nmax : une ligne par depart i j k longueur fin max
int main(int c,char**v){ init(20000000); vector<array<u,3>> T; {ifstream f(v[1]); array<u,3>a; while(f>>a[0]>>a[1]>>a[2]) T.push_back(a);} FILE*o=fopen(v[2],"a"); long N=atof(v[3]);
 #pragma omp parallel
 { Sim S; u l[3];
 #pragma omp for schedule(dynamic,1)
 for(size_t t=0;t<T.size();t++){ long L=S.run(T[t][0],T[t][1],T[t][2],N,l);
 #pragma omp critical
 {fprintf(o,"%u %u %u %ld %u %u %u %u\n",T[t][0],T[t][1],T[t][2],L,l[0],l[1],l[2],S.mx); fflush(o);} } } }
