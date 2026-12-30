"""Exact verification of a fixed candidate using only five scalar families.
No tensor coefficient family is used in the arithmetic.
Does not evaluate new literal source contractions or run Lean."""
from fractions import Fraction as F
from pathlib import Path
from functools import cache
import json,sys,hashlib
root=Path(sys.argv[1]).resolve();rec=json.load(open(sys.argv[2]));v=min(rec['scan'],key=lambda x:F(x['exact']))
basis=rec['basis'];co=list(map(F,v['co']));A=list(map(F,rec['widths']));s=F(v['s']);t=s**3
b=F(29,20);weights=[[F(1),F(v['even_mix'])],[F(1),F(v['odd_mix'])]]
src=root/'audit_mgf_integral.py'
raw=src.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='33ad0c17c119cc5ff61d15b29ff503a47da35541'
g={'__file__':str(src),'__name__':'verify'}
exec(compile(src.read_text().split('blocks=defaultdict(lambda:defaultdict(F));count=0')[0].replace('cap=11','cap=19'),str(src),'exec'),g)
assert len(basis)==len(co)
g['widths']=[[a,b] for a in A];records=g['records'];moment=g['moment']
@cache
def f(kind,l,r,w1,w2,ds=0,du=0,padd=0,tag='scalar'):
  assert kind in ('mass','y','v','tau','beta')
  rows=records[kind][tuple(sorted((l,r))) if kind in ('mass','y','v','tau') else (l,r)]
  return sum(F(row['coefficient'])*moment(w1,w2,(row['exponents'][0]+ds,row['exponents'][1]+du,row['exponents'][2]),row['G_power']+padd,tag) for row in rows)
M=K=L=B=F(0)
for (l,k),cl in zip(basis,co):
 if not cl:continue
 dl=int(l.split(',')[1]);pl=dl%2
 for (r,h),cr in zip(basis,co):
  if not cr:continue
  dr=int(r.split(',')[1]);pr=dr%2;m=k+h
  for p in (0,1):
   for q in (0,1):
    w1=2*p+pl;w2=2*q+pr;fac=cl*cr*weights[pl][p]*weights[pr][q]
    if not fac:continue
    def v1(kind,ds=0,du=0,padd=0,tag='scalar',rev=False):
     return f(kind,r,l,w1,w2,ds,du,padd,tag) if rev else f(kind,l,r,w1,w2,ds,du,padd,tag)
    if pl==pr:
     m0=v1('mass',m)
     M+=fac*m0;B+=fac*v1('mass',m+1,1)
     tau=v1('tau',m+1)+(4*k*h+2*k*dr+2*h*dl)*m0
     # Integrate the profile-derivative terms by parts, symmetrically.
     def prof(a,tag):
      return -(a+b)*v1('mass',m+1,0,1,tag)+a*b*v1('mass',m+2)+9*(2*a+b)*v1('mass',m+1)+2*v1('mass',m,0,1,tag)
     K+=fac*((tau+(prof(A[w1],'A')+prof(A[w2],'B'))/2)/2-v1('beta',m)/8)
    else:L+=fac*(v1('y',m+1)-v1('v',m)/8)
assert M>0
ratio=(K+t*L+t*t*B)/M
assert ratio==F(v['exact']), (float(ratio),float(F(v['exact'])))
controls={'reverse_parity':(K-t*L+t*t*B)/M}
assert controls['reverse_parity']>F(20,47)
out={'scope':'Fixed five-family exact integration of selected fixed rational candidate; inherited coefficients only','ratio':str(ratio),'ratio_float':float(ratio),'passes_47_20':ratio<F(20,47),'reversed_parity':str(controls['reverse_parity']),'mass_positive':True,'matches_saved_ratio_exactly':True,'passes_7_3':ratio<F(3,7)}
Path(sys.argv[3]).write_text(json.dumps(out,indent=2)+'\n')
print(float(ratio),'exact agreement; reversed parity:',float(controls['reverse_parity']),flush=True)
