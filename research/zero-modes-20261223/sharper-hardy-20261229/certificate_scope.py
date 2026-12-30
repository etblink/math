"""Count inherited coefficient records needed by fixed five-family candidate, not measured cost.
Analytical parity rules and integration by parts are prerequisites, not proved here.
"""
from fractions import Fraction as F
import hashlib,json,sys
from pathlib import Path
def read(p, pin=None):
    raw=Path(p).read_bytes()
    if pin:assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==pin
    return json.loads(raw)
d=read(sys.argv[1],'aef623abeed41d60c3c5ce1462c26a4582364964')
manifest=read(sys.argv[2],'1737fd8df46d561530ccc7b8cd3d7f3bc223148d')
v=read(sys.argv[3]);v0=v['scan'][0];basis=v['basis'];co=list(map(F,v0['co']))
assert len(basis)==len(co)
support={l for (l,k),c in zip(basis,co) if c};assert support==set(v0['support'])
chosen=[r['label'] for r in manifest['rows'] if f"{r['width']},{r['degree']}" in support]
needed={};stats={}
for f,rs in d['records'].items():
    def selected(r):
        l,u=r['pair'];same=(int(l.split(',')[1])-int(u.split(',')[1]))%2==0
        return l in support and u in support and (same if f in ('mass','tau','beta') else not same)
    sub=[r for r in rs if selected(r)] if f in ('mass','tau','beta','y','v') else []
    def ct(rs):return dict(records=len(rs),nonempty=sum(bool(r.get('coefficients')) for r in rs),coefficients=sum(len(r.get('coefficients',[])) for r in rs))
    stats[f]={'archived':ct(rs),'selected':ct(sub)}
    needed[f]=[r['pair'] for r in sub]
ratio=F(v0['exact']); assert F(3,7)<ratio<F(10,23)
out=dict(scope="Required archived scalar record list conditional on scalar IBP and parity; not an O5 source proof or cost estimate",sections=sorted(support),original_rows=chosen,nonzero_radial_weights=sum(bool(c) for c in co),max_degree=max(int(l.split(',')[1])+2*k for (l,k),c in zip(basis,co) if c),families=stats,selected_pairs=needed,total_selected_records=sum(z['selected']['records'] for z in stats.values()),total_selected_coefficients=sum(z['selected']['coefficients'] for z in stats.values()),total_archived_coefficients=sum(z['archived']['coefficients'] for z in stats.values()),ratio_float=float(ratio),conditional_floor_float=float(1-F(23,10)*ratio))
print(json.dumps(out,indent=2))
