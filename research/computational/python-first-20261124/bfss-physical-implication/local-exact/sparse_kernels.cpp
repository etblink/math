#include <cstdint>
#include <algorithm>
// Exactly the signed flip/parity action of the archived kernel. Track touched masks only.
extern "C" int accum(const int32_t* m,const int64_t* r,const int64_t* i,int n,const int32_t* f,const int32_t* p,const int64_t* wr,const int64_t* wi,int nt,int64_t* sr,int64_t* si,uint8_t* seen,int32_t* touched,int count){
 for(int j=0;j<nt;j++)for(int k=0;k<n;k++){int s=__builtin_parity((uint32_t)(m[k]&p[j]))?-1:1,t=m[k]^f[j];auto re=r[k]*s,im=i[k]*s;if(!seen[t]){seen[t]=1;touched[count++]=t;}sr[t]+=wr[j]*re-wi[j]*im;si[t]+=wr[j]*im+wi[j]*re;}return count;
}
extern "C" int finish(int64_t* sr,int64_t* si,uint8_t* seen,int32_t* touched,int count,int32_t* om,int64_t* orr,int64_t* oi){
 std::sort(touched,touched+count);int c=0;for(int k=0;k<count;k++){int t=touched[k];if(sr[t]||si[t]){om[c]=t;orr[c]=sr[t];oi[c]=si[t];c++;}sr[t]=si[t]=0;seen[t]=0;}return c;
}
