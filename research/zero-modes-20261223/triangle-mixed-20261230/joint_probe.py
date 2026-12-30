"""Count joint S/Phi/H3 representative tensors in the existing sector gauge."""
import argparse,json,sys,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
from math import prod
import numpy as np
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--root',type=Path,default=Path('.'));ap.add_argument('--phi-coefficients',type=Path,required=True);ap.add_argument('--h3-coefficients',type=Path,required=True);ap.add_argument('--save-representatives',type=Path);args=ap.parse_args()
    sys.path.insert(0,str(args.root/'research/zero-modes-20261223/triangle-moments-20261230'))
    import moments as m
    import compress as cm
    p=m.tables(m.pinned(args.root,'gamma'),'sourcePerm');s=m.tables(m.pinned(args.root,'gamma'),'sourceSign');seed=m.decode(m.pinned(args.root,'seed'))
    edges,g=m.make_graph(p,s);masks,_,_=m.active_masks(seed,g)
    forms=cm.local_forms(g,edges);order=[v for gg in g for v in gg];inv=[(a,b) for a,b in combinations(range(24),2) if order.index(a)>order.index(b)];gm=[sum(1<<j for j in c) for c in g]
    # Use the existing deterministic certificate generator; do not regenerate any moment values.
    sector=cm.sectors_from_seed(seed,g,forms);reps,membership=cm.group_sectors(sector)
    mem={tuple(v['occupations']):v for v in membership}
    dims={occ:3**sum(d in (1,2) for d in occ) for occ in mem}
    # For each coordinate, precompute sector, tensor position, phase and sign.
    maps={}
    for mask in masks:
        z=int(mask);occ=tuple((z&q).bit_count() for q in gm);inf=mem[occ];lab=[];ph=2*sum(((z>>a)&(z>>b)&1) for a,b in inv)
        for j in inf['active_order']:
            vs,ps,_=forms[j,occ[j]]
            k=next(q for q,b in enumerate(vs) if ((z>>b)&1)==(occ[j]==1))
            lab.append(k);ph+=ps[k]
        # transpose p: new index = old index[p].
        idx=0
        for j in inf['factor_permutation']:idx=3*idx+lab[j]
        ph=(ph-inf['phase_i_power'])%4
        maps[z]=(occ,idx,ph)
    def pack(values,odd):
        out={occ:np.zeros((2,dims[occ]),dtype=np.int64) for occ in mem}
        for z,r,i in zip(*values):
            occ,j,ph=maps[int(z)];inf=mem[occ]
            a,b=int(r),int(i)
            if ph==1:a,b=-b,a
            elif ph==2:a,b=-a,-b
            elif ph==3:a,b=b,-a
            sg=inf['overall_K_sign'] if odd else 1
            out[occ][:,j]=(sg*a,sg*b)
        return out
    base=pack(np.array([list(seed),list(seed.values()),[0]*len(seed)],dtype=np.int64),False)
    for occ,inf in mem.items():
        n=tuple(inf['type']);r,w=reps[n][inf['representative']]
        assert np.all(base[occ][1]==0)
        assert np.array_equal(base[occ][0],inf['signed_scale']*r.ravel())
    fields=[];field_names=[("S","000")]
    for fam,file in (("Phi",args.phi_coefficients),("H3",args.h3_coefficients)):
        f=np.load(file)
        for mon in sorted(f.files):
            fields.append(pack(f[mon],True));field_names.append((fam,mon))
    joint={};nonreal=0;nondiv=0;metadata={};arrays={}
    for occ,inf in mem.items():
        v=np.concatenate([base[occ],*(f[occ] for f in fields)],axis=0)
        nonreal+=int(np.count_nonzero(v[1::2]))
        scale=inf['signed_scale']
        # Compare with same scaling; global gcd of joint fields may differ.
        # Store rational normalization as primitive integer array plus denominator.
        from math import gcd
        G=gcd(abs(scale),gcd(*(int(x) for x in v.flat)))
        den=abs(scale)//G
        arr=(v//G)*(1 if scale>0 else -1)
        assert int(abs(arr).max())*abs(scale)+int(abs(v).max())*den<2**63
        assert np.array_equal(arr*scale,v*den)
        nondiv+=den!=1
        key=(tuple(inf['type']),inf['representative'],den,arr.tobytes())
        if key not in joint:joint[key]=[0,dims[occ],int(np.count_nonzero(arr))]
        joint[key][0]+=1
        name="_".join(map(str,(*inf['type'],inf['representative'])))
        assert not np.any(arr[1::2])
        if name not in arrays:
            arrays[name]=arr[0::2].copy()
            metadata[name]={"minus":inf['type'][0],"plus":inf['type'][1],"den":den,"weight":scale*scale}
        else:
            assert np.array_equal(arrays[name],arr[0::2]) and metadata[name]["den"]==den
            metadata[name]["weight"]+=scale*scale

    assert len(joint)==len(arrays)==18
    for name,a in arrays.items():
        metadata[name]["sha256"]=hashlib.sha256(a.astype("<i8").tobytes()).hexdigest()
        metadata[name]["nonzero"]=int(np.count_nonzero(a))
        assert metadata[name]["weight"]==reps[(metadata[name]["minus"],metadata[name]["plus"])][int(name.split("_")[-1])][1]
    if args.save_representatives:np.savez(args.save_representatives,**arrays,meta=np.array(json.dumps({"fields":field_names,"representatives":metadata})))
    print(json.dumps({"fields":field_names,"representatives":metadata,"old_representatives":sum(map(len,reps.values())),"joint_count_with_old_permutations":len(joint),"joint_dimension_sum":sum(v[1] for v in joint.values()),"joint_total_nonzero_entries":sum(v[2] for v in joint.values()),"nonreal_coefficients":nonreal,"sectors_nonintegral_rescaling":nondiv,"old_permutations_only":True,"multiplicity_histogram":dict(Counter(v[0] for v in joint.values()))},indent=2))
if __name__=='__main__':main()
