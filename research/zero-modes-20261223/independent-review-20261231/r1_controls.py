"""Sensitivity controls for the counterexample search (r1_r3_spectra.py is slow; this repeats only the letterwise part)."""
import re
src=open(__file__.replace('r1_controls','r1_r3_spectra')).read(); exec(src[:src.index("x0,x1=wells()")])
x0,x1=wells(); Rs=dict(u=(2,-1,-1,-1),a=(-2,-1,-1,-1),b=(2,-1,1,1))
for nm,x in (("M0",x0),("M1",x1)):
    let,_,_=modes(x,nm=="M0"); low=lambda R,sg:min(l[1]+sg*sum(a*b for a,b in zip(R,l[2:6])) for l in let)
    lowf=lambda R,sg:min(l[1]+sum((sg if l[0] else 1)*a*b for a,b in zip(R,l[2:6])) for l in let)
    print(nm,"min one-quantum value of E+R.lambda  correct:",{k:round(float(low(R,1)),3) for k,R in Rs.items()}," common sign reversed:",{k:round(float(low(R,-1)),3) for k,R in Rs.items()}," spin sign alone reversed:",{k:round(float(lowf(R,-1)),3) for k,R in Rs.items()})
let,_,_=modes(x0,True)
print("G-fixed single slow fermion quanta (E,j):",sorted({(float(l[1]),float(l[2])) for l in let if l[0] and abs(l[-1])<1e-9 and len(set(l[2:6]))==1}),"-> D_u^2=E-j ; Weyl-odd, so excluded from the SU(2) valley anyway")
