#include <cstdint>
// Signed-magnitude base 2^30 limbs; N<=2^24, L<=16, each convolution sum <2^90.
extern "C" void limb_dot(const int32_t* am,const int32_t* ar,const int32_t* ai,int na,int la,const int32_t* bm,const int32_t* br,const int32_t* bi,int nb,int lb,uint64_t* out){
 __int128 r[32]={},im[32]={}; int a=0,b=0;
 while(a<na&&b<nb){if(am[a]<bm[b]){a++;continue;}if(am[a]>bm[b]){b++;continue;}const int32_t *A=ar+a*la,*B=ai+a*la,*C=br+b*lb,*D=bi+b*lb;
 for(int i=0;i<la;i++)for(int j=0;j<lb;j++){r[i+j]+=(int64_t)A[i]*C[j]+(int64_t)B[i]*D[j];im[i+j]+=(int64_t)A[i]*D[j]-(int64_t)B[i]*C[j];}a++;b++;}
 for(int k=0;k<la+lb-1;k++){unsigned __int128 x=r[k],y=im[k];out[4*k]=(uint64_t)x;out[4*k+1]=(uint64_t)(x>>64);out[4*k+2]=(uint64_t)y;out[4*k+3]=(uint64_t)(y>>64);}
}
