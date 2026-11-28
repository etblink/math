"""Exact stabilizer orbit aggregation at integer diagonal fixtures with exactly two equal nonzero entries. No synthesized raw receipts. Simultaneous signed permutation of equal axes fixes X; sign cancels in two-operator pairings. Independent extra directions must match orbit reps."""
import json,sys
from fractions import Fraction as F
from audit_full_sections import D,blob,write

def main():
 tag=sys.argv[1];static=json.loads((D/f'full_{tag}_static.json').read_text());diag=static['diag'];assert len(set(diag))==2 and 0 not in diag;sym=static['sym'];ordered=static['ordered']
 dirs=[f'{a}{i}' for a in range(3) for i in range(4)]
 direct={k:json.loads((D/f'full_{tag}_{k}.json').read_text()) for k in dirs if (D/f'full_{tag}_{k}.json').exists()}
 a,b=next((a,b) for a in range(3) for b in range(a+1,3) if diag[a]==diag[b]);pi=list(range(4));pi[a],pi[b]=b,a
 def orbit(k):return min(k,''.join(str(pi[int(i)]) for i in k))
 reps=sorted({orbit(k) for k in dirs});assert set(reps)<=set(direct)
 multiplicity={k:sum(6 if d[1]=='3' else 1 for d in dirs if orbit(d)==k) for k in reps};assert sum(multiplicity.values())==27
 assert len(direct)>len(reps)
 checks=0;errors=[];holdouts={}
 for k,r in direct.items():
  assert r['diag']==diag and r['coord']==list(map(int,k));assert len(r['nu'])==len(r['beta'])==256 and len(r['tau'])==136 and len(r['t'])==(256 if k[0]==k[1] else 0)
  ref=orbit(k)
  if k!=ref:
   holdouts[k]=0
   for family in ('nu','tau','beta','t'):
    for j,(x,y) in enumerate(zip(r[family],direct[ref][family])):
     checks+=1;holdouts[k]+=1
     if x!=y:errors.append([k,ref,family,j,x,y])
 assert not errors,errors
 # Off-diagonal nu vanishes by sign stabilizer; diagonal and beta/tau pairings
 # are transported by covariance, with sign squared in the two-operator terms.
 # Each transverse representative accounts for six equivalent spatial axes.
 rs={k:direct[orbit(k)] for k in dirs}
 st=write(f'canonical_{tag}_static.json',{k:static[k] for k in ('diag','sym','mass','y','v')});fmt=lambda f:f'{f.numerator}/{f.denominator}'
 tau=[sum(F(direct[k]['tau'][i])*n for k,n in multiplicity.items()) for i in range(136)]
 beta=[sum(F(direct[k]['beta'][i])*n for k,n in multiplicity.items()) for i in range(256)]
 agg=write(f'canonical_{tag}_aggregate.json',dict(diag=diag,sym=sym,ordered=ordered,tau=list(map(fmt,tau)),beta=list(map(fmt,beta))))
 dsha={k:write(f'canonical_{tag}_{k}.json',dict(diag=diag,coord=list(map(int,k)),ordered=ordered,nu=rs[k]['nu'],t=rs[k]['t'])) for k in ('00','11','22')}
 m=dict(zip(map(tuple,sym),map(F,static['mass'])));euler=trace=skew=off=0
 for i,(a,b) in enumerate(ordered):
  actual=sum(diag[j]*F(rs[f'{j}{j}']['nu'][i]) for j in range(3));target=int(b.split(',')[1])*m[tuple(sorted([a,b]))];euler+=1
  if actual!=target:errors.append(['euler',a,b])
  if sum(F(rs[f'{j}{j}']['t'][i]) for j in range(3)):errors.append(['trace',a,b])
  trace+=1;j=ordered.index([b,a])
  for k in ('00','11','22'):
   if F(rs[k]['t'][i])+F(rs[k]['t'][j]):errors.append(['skew',k,a,b])
   skew+=1
  for k in direct:
   if k[0]!=k[1]:
    if F(direct[k]['nu'][i]):errors.append(['offdiagonal nu',k,a,b])
    off+=1
 rep=dict(diag=diag,static_sha=st,diagonal_sha=dsha,aggregate_sha=agg,raw_sha={k:blob((D/f'full_{tag}_{k}.json').read_bytes()) for k in dirs if k in direct},raw_static_sha=blob((D/f'full_{tag}_static.json').read_bytes()),routes={k:direct[k]['route'] if k in direct else 'stabilizer:'+orbit(k) for k in dirs},direct_directions=len(direct),derived_directions=12-len(direct),orbit_multiplicities=multiplicity,orbit_holdout_checks=holdouts,checks=dict(euler=euler,trace=trace,skew=skew,direct_offdiagonal_nu=off,orbit_overlap=checks),errors=errors,raw_counts=dict(nu=len(direct)*256,tau=len(direct)*136,beta=len(direct)*256,t=sum(len(r['t']) for r in direct.values())),max_primitive_bound=max(r['stats']['max_bound'] for r in direct.values()),static_stats=static['stats'])
 write(f'full_audit_{tag}.json',rep);print(json.dumps(rep,indent=2));assert not errors
if __name__=='__main__':main()
