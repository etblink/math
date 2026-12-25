/* Numerical experiment (single precision), not a proof.
   Y(x) = (i/sqrt2) sum eps_{ADC} x_j^C gamma^j_{bd} theta^A_b theta^D_d on the 2^24-dimensional fermion space, T = Y(x)/|x|, eigenvalues of T at rank one: -8 sqrt2 + j sqrt2, j = 0..16.
   p(t) = prod_{j=1..16} (t - e_j)/(e_0 - e_j).  Z(x) = p(T) s, s the normalised seed.
   Prints |Z(x)|^2, |(T - e_0) Z(x)| and sqrt(V)/|x|^2 for x = rank one + eps * random. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
typedef float complex C; enum { N = 1 << 24 };
static double g[9][16][16];
static inline float par(unsigned m, int b){ return __builtin_parity(m & ((1u<<b)-1)) ? -1.f : 1.f; }
/* out += coef * theta^A_a in */
static void theta(C *out, const C *in, int a, int A, C coef){
  int b = 3*(a/2)+A; int odd = a&1; float n = (float)M_SQRT1_2; C up = coef*n*(odd? I:1), dn = coef*n*(odd? -I:1);
  #pragma omp parallel for schedule(static)
  for (unsigned m=0;m<N;m++){ unsigned c=m^(1u<<b); out[c] += ((m>>b)&1 ? dn:up)*par(m,b)*in[m]; }
}
static void applyY(C *out, const C *in, double x[9][3], C *tmp){
  static const int P[3][3]={{0,1,2},{1,2,0},{2,0,1}}; /* A,D,C cyclic */
  memset(out,0,sizeof(C)*N);
  for(int k=0;k<3;k++){ int A=P[k][0],D=P[k][1],Cc=P[k][2]; double m[16][16]; double nz=0;
    for(int a=0;a<16;a++)for(int d=0;d<16;d++){ m[a][d]=0; for(int j=0;j<9;j++) m[a][d]+=x[j][Cc]*g[j][a][d]; nz+=fabs(m[a][d]); }
    if(nz==0) continue;
    for(int a=0;a<16;a++){ memset(tmp,0,sizeof(C)*N);
      for(int d=0;d<16;d++) if(m[a][d]!=0) theta(tmp,in,d,D,(C)m[a][d]);
      theta(out,tmp,a,A,(C)(I*2*M_SQRT1_2)); } }
}
static double nrm2(const C*v){ double s=0; 
  #pragma omp parallel for reduction(+:s)
  for(unsigned m=0;m<N;m++) s+=creal(v[m])*creal(v[m])+cimag(v[m])*cimag(v[m]); return s; }
static double rnd(){ return 2.0*rand()/RAND_MAX-1; }
int main(int argc,char**argv){
  FILE*f=fopen("/tmp/gamma.bin","rb"); fread(g,sizeof g,1,f); fclose(f);
  float*sr=malloc(4L*N); f=fopen("/tmp/seed.bin","rb"); fread(sr,4,N,f); fclose(f);
  C*v=malloc(sizeof(C)*N),*w=malloc(sizeof(C)*N),*t=malloc(sizeof(C)*N); 
  int mode=atoi(argv[1]); double eps=atof(argv[2]); srand(atoi(argv[3]));
  double n[9],q[3],x[9][3],s=0; for(int i=0;i<9;i++){n[i]=mode?rnd():(i==8);s+=n[i]*n[i];} for(int i=0;i<9;i++)n[i]/=sqrt(s);
  s=0; for(int a=0;a<3;a++){q[a]=mode?rnd():(a==0);s+=q[a]*q[a];} for(int a=0;a<3;a++)q[a]/=sqrt(s);
  s=0; for(int i=0;i<9;i++)for(int a=0;a<3;a++){x[i][a]=n[i]*q[a]+eps*rnd(); s+=x[i][a]*x[i][a];} s=sqrt(s); for(int i=0;i<9;i++)for(int a=0;a<3;a++)x[i][a]/=s;
  double V=0; for(int i=0;i<9;i++)for(int j=0;j<i;j++){ for(int a=0;a<3;a++){int b=(a+1)%3,c=(a+2)%3; double z=x[i][b]*x[j][c]-x[i][c]*x[j][b]; V+=z*z;} }
  for(unsigned m=0;m<N;m++) v[m]=sr[m]/sqrt(8072064.0);
  double e0=-8*M_SQRT2;
  for(int j=1;j<=16;j++){ double ej=e0+j*M_SQRT2; applyY(w,v,x,t); double d=1/(e0-ej);
    #pragma omp parallel for
    for(unsigned m=0;m<N;m++) v[m]=(w[m]-(float)ej*v[m])*(float)d; }
  double z=nrm2(v); applyY(w,v,x,t);
  #pragma omp parallel for
  for(unsigned m=0;m<N;m++) w[m]-=(float)e0*v[m];
  printf("mode %d eps %g seed %s: |Z|^2 = %.8f (4/1287 = %.8f)  |(T-e0)Z|/|Z| = %.3e  sqrt(V)/|x|^2 = %.3e\n",mode,eps,argv[3],z,4./1287,sqrt(nrm2(w)/z),sqrt(V)); return 0; }
