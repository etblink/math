"""Arithmetic of AUDIT sections 3 and 4. W = 9/28 is the exact weight of sum_{i<j} sum_a Lambda^2 (estimate_algebra.py)."""
from math import sqrt, log
W=9/28; a=4*sqrt(2)*sqrt(W); b=2*4*sqrt(W)           # shell term a*kappa*|f|_shell, energy term b*rho*sqrt(E), rho = outer radius
print(f'all planes together: shell {a:.4f} (review 6), energy with rho=2R {2*b:.4f} R (review {12*sqrt(2):.4f} R)')
k=1/log(2); tau=1/8; c2=8
lhs=sqrt(c2*(1-tau)); print(f'rho=2R: kappa -> {k:.4f}; tau=1/8, c2=8: sqrt(c2(1-tau))={lhs:.4f}, shell={a*k*sqrt(tau):.4f}')
s=(lhs-a*k*sqrt(tau))/(2*b)/8; print(f'sqrt(E) >= {s:.5f} c/(1+C), E >= {s*s:.3e} (c/(1+C))^2')
print('with the review constants the same choice gives',f'{lhs-6*k*sqrt(tau):.4f}','(must be positive to conclude)')
print('expulsion: |f|_{|x|<=R} <= c2^(-1/2) [ %.3f/ln(1/(R sqrtE)) + %.3f (R sqrtE)^(1/2) ]'%(2*a,b))
for e in(1e-4,1e-8,1e-16): print('  R sqrtE =',e,'-> mass inside R at most',f'{((2*a/log(1/e)+b*sqrt(e))**2/8):.4f}')
