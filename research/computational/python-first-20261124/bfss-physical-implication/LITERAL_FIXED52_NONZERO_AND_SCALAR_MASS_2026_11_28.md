# Fixed 52-row nonzero mass and scalar integration — 2026-11-28

Baseline 0346d74368c63e558ff5441b137925750728cbfd. No new Lean qualification, no CI initiated. Classification: analytical nonzero mass using retained ordered anchor evidence; fresh exact scalar integration conditional on archived cross-family invariant kernels. No physical existence promotion.

## Analytical nonzero mass

The frozen manifest (blob 1737fd8df46d561530ccc7b8cd3d7f3bc223148d) has precisely two degree-one rows, labels 1 and 425, coefficients 132013055514057333800960 and -999999999999999983222784. Their sum is -867986944485942649421824, nonzero. Both normalized sphere profiles have F_w(0)=1 and derivative zero. The common b^(1/4) amplitude can be suppressed for this argument. All other terms have degree at least two. Hence the derivative at zero in direction X is (c1+c425)Y(X)v.

If every K_ai annihilates v, every ordered triple K_ai K_bj K_ck annihilates v (the rightmost factor kills it). This contradicts the independently reproduced nonzero literal ordered H3 rank-one anchor, 28256 nonzero coefficients, squared numerator norm 265261122846720, denominator 55, recorded in [source audit](../bfss-independent-source-audit/README.md). The universal packed-carrier transport is the same one used by the [admissibility derivation](LITERAL_FIXED52_WEIGHTED_ADMISSIBILITY_2026_11_28.md). Thus at least one K_ai v is nonzero, the derivative is nonzero, and the continuous Fock-valued trial is nonzero on an open ball. Its finite physical L2 norm is strictly positive. This conclusion uses the retained independent anchor evidence; neither an archived Gram matrix nor linear independence of 52 rows is needed.

## Executed fresh scalar integration

Inputs: manifest blob above and [cross_polynomials.json](../bfss-covariant-cross/cross_polynomials.json) blob 95f5dd083eef0d6d5c582c27da91e57323002520. Both exact pins verified. Use the archived homogeneous parity and Hermitian Y cross-family moment identities. For every ordered row pair of even total degree, accumulate c_i c_j s^(k_i+k_j) u^(l_i+l_j) times the appropriate archived cross-family moment polynomial in a dictionary keyed by unordered width pair and invariant exponents. This correctly counts the two cross-width orientations; no extra factor two. Reduce to three scalar polynomials and integrate directly, not via a mass matrix.

Fresh execution in isolated JS: reduced BigInt rational arithmetic; sparse polynomial addition/multiplication; Gaussian Stein E0/E1/E2 recurrence independently transcribed from [integrate_mass.py](../bfss-yukawa-moments/integrate_mass.py), symmetric elementary-basis reduction, and exact shared-b orientation integral. Check E[s]=(9/2) tr(K^-1) symbolically. All operations rational; first-moment check passed. 2704 ordered pairs, 1384 even-degree pairs, 40 nonzero monomials per unordered width block. Results in the historical reduced mass normalization (includes common b^(1/4) profile amplitude; omits pi^(27/2)):

| width pair | exact scalar |
|---|---|
| 00 | 294091932966504998530722944281732809523261132365164965259704958512638459904000000000000000/62444510348188809411668892530031145348540041 |
| 01 (both orientations) | 2861352273953532866036339353131665226551864407283978299033383896615026134855188480000/4078941168475328853071323569797579551149 |
| 11 | 5155128847103772957053897221011947280158756752121833912612025648927054233600000000000000/20814836782729603137222964176677048449513347 |

Total exact reduced mass:
```
353361761469770952048034955101861314317019894832640890777443109532699057703298080440320000/62444510348188809411668892530031145348540041
```
Decimal 5.658812271878438e45, strictly positive. The unamplified trial norm has the additional common positive factor pi^(27/2)/sqrt(29/20). The executed JS environment is isolated; exact output is transcribed here; the compact local reproduction below is a Python implementation using the donor integral routine, not the original JS execution and not separately executed.

## Local reproduction (scratch, read-only)

From this directory, using archived siblings and Python dependencies of integrate_mass.py:
```python
import json, sys
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
D=Path.cwd()
sys.path.insert(0,str(D.parent/'bfss-yukawa-moments'))
sys.argv=[sys.argv[0],str(D.parent/'bfss-cross-gram22'/'results.json')]
import integrate_mass as m
trial=json.loads((D/'LITERAL_FIXED52_TRIAL_001.json').read_text())
P=json.loads((D.parent/'bfss-covariant-cross'/'cross_polynomials.json').read_text())
assert m.widths == [tuple(map(F,w)) for w in trial['widths']]
order=['S','Phi','H3']
blocks=defaultdict(lambda:defaultdict(F))
n=0
for a in trial['rows']:
    for b in trial['rows']:
        if (a['degree']+b['degree'])%2: continue
        n+=1
        w=tuple(sorted((a['width'],b['width'])))
        family=','.join(sorted((a['seed'],b['seed']),key=order.index))
        e=m.addex(a['exponents'],b['exponents'])
        c=int(a['coefficient'])*int(b['coefficient'])
        for t in P[family][str(a['power']+b['power'])]:
            blocks[w][m.addex(e,t['exponents'])]+=c*F(t['coefficient'])
assert n==1384
assert all(sum(bool(c) for c in p.values())==40 for p in blocks.values())
total=sum(c*m.exact(e,*w) for w,p in blocks.items() for e,c in p.items() if c)
assert total==F('353361761469770952048034955101861314317019894832640890777443109532699057703298080440320000/62444510348188809411668892530031145348540041')
print(total)
```

## Next certificate boundary

Need sufficient strict inequality 66 E_delta < 25 M for delta=1/4, E_delta=(1/16) sum ||sqrt(r²+1/16) Q_alpha psi_raw||² and M=||psi_raw||², in identical common normalization. A fresh mass scalar from archived cross kernels does NOT establish independent source-exact quantitative mass or energy. Need independent relevant occupation contractions or rigorously bounded scalar errors; historical q_delta=0.3771024470740196 remains conditional. Reuse exact weighted-form integration and parity/degree reductions, and compare scalar weighted energy directly without constructing every matrix entry. Preserve rank-three raw coverage 1180/3888 and aggregate 228/720 unchanged. The remaining goal is independent fixed-scalar source identification and strict inequality, not optimizing the trial, rerunning qualified operators, or reconstructing every historical matrix. Keep physical existence, gap and uniqueness unpromoted.
