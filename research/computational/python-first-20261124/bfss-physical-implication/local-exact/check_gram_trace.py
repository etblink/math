import hashlib,json,sys,zipfile,math
from fractions import Fraction as F
from functools import cache
from pathlib import Path
with zipfile.ZipFile(sys.argv[1]) as z:
 source=z.read('replay/audit_mgf_integral.py')
 manifest=z.read('LITERAL_FIXED52_TRIAL_001.json')
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert blob(source)=='33ad0c17c119cc5ff61d15b29ff503a47da35541'
assert blob(manifest)=='1737fd8df46d561530ccc7b8cd3d7f3bc223148d'
ns={'__file__':__file__,'print':lambda *a,**k:None}
exec(source.split(b'manifest=load(')[0],ns)
w=[list(map(F,x)) for x in json.loads(manifest)['widths']]
ns['widths']=w
@cache
def coefficient(a,b,c,L,q):
 g=(a+c)/2;h=(a-b)/2;k=(c-b)/2;d=(g-h)*(g-k);D=g*b;n=3+L
 return sum(F(math.comb(n,j))*(h*k)**j/F(2*j+1)/D**j for j in range(n+1))/(g**(5+q)*d**(n+1))
result={}
for i,(a,b) in enumerate(w):
 for j,(c,b2) in enumerate(w):
  assert b==b2
  g=(a+c)/2; h=(a-b)/2;k=(c-b)/2
  expected=coefficient(a,b,c,0,1)+(2*g-h-k)*coefficient(a,b,c,1,0)
  archive=ns['orientation'](i,j,(0,0,0),'I',1)
  assert archive==expected
  result[f'{i},{j}']=str(expected)
print(json.dumps({'scope':'trace inverse orientation, before factor 9/2','archive_blob':blob(source),'manifest_blob':blob(manifest),'pairs':result,'matches':4},indent=2))
