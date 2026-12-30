#include <cstdint>
extern "C" void scatter(int n,const int32_t* d,const int32_t* s,const int8_t* sign,int a,const int64_t* v,int64_t* w){
    for(int k=0;k<n;k++)w[d[k]]+=a*sign[k]*v[s[k]];
}
