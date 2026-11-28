"""Aggregate executed fixed-section receipts with exact rationals and canonical Git hashes."""
import json, hashlib, sys
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).parent
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def canonical(obj):return (json.dumps(obj,separators=(',',':'))+'\n').encode()
def write(name,obj):
 b=canonical(obj);(D/name).write_bytes(b);return blob(b)
def audit(tag):
 static=json.loads((D/f'full_{tag}_static.json').read_text());diag=static['diag'];sym=static['sym'];ordered=static['ordered'];dirs=[f'{a}{i}' for a in range(3) for i in range(4)]
 st=write(f'canonical_{tag}_static.json',{k:static[k] for k in ('diag','sym','mass','y','v')});rs={k:json.loads((D/f'full_{tag}_{k}.json').read_text()) for k in dirs}
 assert all(r['diag']==diag and r['coord']==list(map(int,k)) for k,r in rs.items());assert all(len(r['nu'])==len(r['beta'])==256 and len(r['tau'])==136 for r in rs.values())
 tau=[sum(F(rs[k]['tau'][i])*(6 if k[1]=='3' else 1) for k in dirs) for i in range(136)];beta=[sum(F(rs[k]['beta'][i])*(6 if k[1]=='3' else 1) for k in dirs) for i in range(256)];fmt=lambda f:f'{f.numerator}/{f.denominator}'
 agg=write(f'canonical_{tag}_aggregate.json',dict(diag=diag,sym=sym,ordered=ordered,tau=list(map(fmt,tau)),beta=list(map(fmt,beta))))
 dsha={k:write(f'canonical_{tag}_{k}.json',dict(diag=diag,coord=rs[k]['coord'],ordered=ordered,nu=rs[k]['nu'],t=rs[k]['t'])) for k in ('00','11','22')}
 m=dict(zip(map(tuple,sym),map(F,static['mass'])));errors=[];euler=trace=skew=off=0
 for i,(a,b) in enumerate(ordered):
  actual=sum(diag[j]*F(rs[f'{j}{j}']['nu'][i]) for j in range(3));target=int(b.split(',')[1])*m[tuple(sorted([a,b]))];euler+=1
  if actual!=target:errors.append(['euler',a,b,fmt(actual),fmt(target)])
  if sum(F(rs[f'{j}{j}']['t'][i]) for j in range(3)):errors.append(['trace',a,b])
  trace+=1
  j=ordered.index([b,a]);
  for k in ('00','11','22'):
   if F(rs[k]['t'][i])+F(rs[k]['t'][j]):errors.append(['skew',k,a,b])
   skew+=1
  for k in dirs:
   if k[0]!=k[1]:
    if F(rs[k]['nu'][i]):errors.append(['offdiagonal nu',k,a,b])
    off+=1
 overlap={'beta':0,'tau':0}
 if tag=='123':
  for k in dirs:
   old=json.loads((D/f'beta_{k}.json').read_text())
   for family,labels in [('beta',ordered),('tau',sym)]:
    for x in old[family]:
     i=labels.index([x['left'],x['right']]);overlap[family]+=1
     if x['value']!=rs[k][family][i]:errors.append(['prior '+family,k,x['left'],x['right']])
 rep=dict(diag=diag,static_sha=st,diagonal_sha=dsha,aggregate_sha=agg,raw_sha={k:blob((D/f'full_{tag}_{k}.json').read_bytes()) for k in dirs},raw_static_sha=blob((D/f'full_{tag}_static.json').read_bytes()),routes={k:r['route'] for k,r in rs.items()},checks=dict(euler=euler,trace=trace,skew=skew,offdiagonal_nu=off,prior_beta=overlap['beta'],prior_tau=overlap['tau']),errors=errors,raw_counts=dict(nu=12*256,tau=12*136,beta=12*256,t=3*256),max_primitive_bound=max(r['stats']['max_bound'] for r in rs.values()),static_stats=static['stats'])
 write(f'full_audit_{tag}.json',rep);print(json.dumps(rep,indent=2));assert not errors
if __name__=='__main__':audit(sys.argv[1])
