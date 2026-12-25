"""Explicit constants of the pointwise estimate in PROOF.md. Floating point; quoted values are rounded up."""
from math import sqrt, prod
r2=sqrt(2); a=8*sqrt(6); e=[-8*r2+j*r2 for j in range(17)]
b=[(a+abs(e[j]))/(j*r2) for j in range(1,17)]; c=[1/(j*r2) for j in range(1,17)]
B0=prod(b); S=sum(x/y for x,y in zip(c,b))
B1=B0*S*sqrt(26)*a; B2=B0*(S*(2*sqrt(27)+30)*a+S*S*26*a*a)
BL=B0*S*a*6; BP=(a+8*r2)*B0*(S+1/(a+8*r2))*a*6
print(f"a={a:.3f}  S={S:.4f}  B0={B0:.2e}  B1={B1:.2e}  B2={B2:.2e}  BL={BL:.2e}  BP={BP:.2e}")
print("K(k,c1,c2) = B0*(c2/2 + k c1 + 32 c1 + 32 k + 78) + 2^(5/4) B1 + 2 B2 + 2^(3/4) BP;  constant part:", f"{B0*78+2**1.25*B1+2*B2+2**.75*BP:.2e}")
