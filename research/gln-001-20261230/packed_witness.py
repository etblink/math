"""Construct a common diagonal null vector. Check directly against unpaired K."""
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import hashlib
import json
import runpy

if not __debug__:
    raise RuntimeError("Assertions required")
base = Path(__file__).resolve().parent
decoder = base / "check.py"
assert hashlib.sha256(decoder.read_bytes()).hexdigest() == "a6ae5a985fafb7b7d7eaa631988080553cfbaae9fcabdf3754d20525edbaa541"
donor = runpy.run_path(str(decoder))
seed, terms = donor["original_data"]()
forms = {(d["triangle"],d["occupation"]): (d["vertices_by_opposite_axis"],d["gauge_i_powers"])
         for d in donor["cert"]["local_phase_forms"]}
groups = [sorted(forms[j,1][0]) for j in range(8)]
assert sorted(sum(groups,[])) == list(range(24))
mask = [sum(1<<v for v in g) for g in groups]
sectors = {tuple((a&g).bit_count() for g in mask) for a in seed}


def to_packed(occ, labels):
    bits = sum(g for g,k in zip(mask,occ) if k == 3)
    phase = 0
    for j,t in labels.items():
        vs, ps = forms[j,occ[j]]
        bits |= (1<<vs[t]) ^ (mask[j] if occ[j] == 2 else 0)
        phase -= ps[t]
    # Fermionic reordering. Count earlier occupied modes with larger original label.
    seen = 0
    for g in groups:
        for v in g:
            if bits & (1<<v):
                phase += 2*(seen>>(v+1)).bit_count()
                seen |= 1<<v
    return bits, phase%4


def orthogonalize(occ):
    neg = [j for j,k in enumerate(occ) if k == 2]
    pos = [j for j,k in enumerate(occ) if k == 1]
    if len(neg) != len(pos):
        return {}
    basis = []
    for perm in permutations(pos):
        y = {}
        for digits in product(range(3),repeat=len(neg)):
            key, phase = to_packed(occ,dict(zip(neg+list(perm),digits*2)))
            assert phase%2 == 0
            y[key] = F(1 if phase == 0 else -1)
        for b,norm in basis:
            c = sum(t*b.get(j,0) for j,t in y.items())/norm
            if c:
                for j,t in b.items():
                    y[j] = y.get(j,0)-c*t
        norm = sum(t*t for t in y.values())
        if norm:
            basis.append(({j:t for j,t in y.items() if t},norm))
    out = {}
    for b,norm in basis:
        coef = sum(t*seed.get(j,(0,0))[0] for j,t in b.items())/norm
        for j,t in b.items():
            out[j] = out.get(j,0)+coef*t
    return {j:t for j,t in out.items() if t}


def residual(w, axis):
    out = {}
    for a,sign,u,odd_u,v,odd_v in terms:
        if axis != a:
            continue
        phase = (1+odd_u+odd_v)%4
        for b, value in w.items():
            mid = b ^ (1<<v)
            dst = mid ^ (1<<u)
            parity = (b % (1<<(v+odd_v))).bit_count() + (mid % (1<<(u+odd_u))).bit_count()
            key = (dst,phase%2)
            out[key] = out.get(key,0) + value*sign*(-1 if (phase//2+parity)%2 else 1)
    return sum(t*t for t in out.values())


def main():
    projected = {}
    for occ in sorted(sectors):
        w = orthogonalize(occ)
        assert not (projected.keys() & w.keys())
        projected.update(w)
    denominator = lcm(*(t.denominator for t in projected.values()))
    vector = {j:int(t*denominator) for j,t in projected.items()}
    norm = sum(t*t for t in vector.values())
    dot = sum(t*seed.get(j,(0,0))[0] for j,t in vector.items())
    c = F(dot**2,8072064*norm)
    assert c == F(254,21021)
    checks = [residual(vector,a) for a in range(3)]
    assert checks == [0,0,0]
    # Deliberately add one occupied mode to the trial witness.
    mutant = dict(vector)
    mutant[1] = mutant.get(1,0)+1
    bad = [residual(mutant,a) for a in range(3)]
    assert any(bad)
    digest = hashlib.sha256(json.dumps(sorted(vector.items()),separators=(",",":")).encode()).hexdigest()
    print(json.dumps(dict(nonzero=len(vector),scale=denominator,norm_sq=norm,seed_dot=dot,
                          lower_bound=str(c),axis_norm_sq=checks,mutant_axis_norm_sq=bad,
                          vector_sha256=digest),indent=2))


if __name__ == "__main__":
    main()
