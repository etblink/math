"""Bind and split the frozen MGF calculation into derivative, potential, cross and mass matrices."""
import sys, hashlib, json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
root=Path(sys.argv[1]).resolve()
src=root/'audit_mgf_integral.py'
assert hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\0'+src.read_bytes()).hexdigest()=='33ad0c17c119cc5ff61d15b29ff503a47da35541'
head,sep,_=src.read_text().partition("report={'scope'")
assert sep
old=head[head.index(' def calc('):head.index(' if count%64')]
new=""" def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common',kind='K'):
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':
    v=co*moment(w1,w2,e,p,tag);B['mass']+=v;parts['M',left,right]+=v
   elif which=='aux':
    v=co*moment(w1,w2,e,p,tag);B['aux']+=v;parts[kind,left,right]+=v
   else:
    vh=co*moment(w1,w2,e,p,tag);va=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
    B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va
 calc('mass',which='mass');calc('mass',F(1,2),'BA',padd=1);calc('mass',shift=(0,1,0),kind='B');calc('y',kind='L');calc('tau',F(1,2));calc('nu',F(-1,2),'A');calc('nu',F(-1,2),'B',a=right,b=left);calc('t',F(1,8),'B',which='aux');calc('beta',F(-1,8),which='aux');calc('v',F(-1,8),which='aux',kind='L');count+=1
"""
g={'__file__':str(src),'__name__':'extract','parts':defaultdict(F)}
exec(compile(head.replace(old,new),str(src),'exec'),g)
parts=g['parts']; secs=g['keys']; N=len(secs)
def mat(k):
 return [[(parts[k,a,b]+parts[k,b,a])/2 for b in secs] for a in secs]
P={k:mat(k) for k in ('M','K','L','B')}
tot={k:sum(map(sum,x)) for k,x in P.items()}
reference=json.loads((root/'audit_mgf_integral.json').read_text())
for n,r in g['blocks'].items():
 assert all(r[k]==F(reference['blocks'][','.join(map(str,n))][k]) for k in ('mass','H','aux'))
assert tot['M']==F(reference['totals']['mass'])
assert tot['K']+tot['L']+tot['B']==F(reference['totals']['aux'])
for i,a in enumerate(secs):
 for j,b in enumerate(secs):
  same=(int(a.split(',')[1])+int(b.split(',')[1]))%2==0
  assert all(P[k][i][j]==0 for k in (('L',) if same else ('M','K','B')))
print('parity confirmed and all archived blocks matched')
print({k:float(v/tot['M']) for k,v in tot.items()})
out={'sections':secs,'matrices':{k:[[str(v) for v in row] for row in x] for k,x in P.items()}}
Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':'))+'\n')
