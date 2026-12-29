# Riemann-proof reuse and compact-probe resolvent bounds

2026-12-29 Pacific. Analytical continuation (A) of [the local resolvent note](LOCAL_RESOLVENT_2026_12_29.md), baseline `9a8caeae64b22a1c04691f73190b80d30bf586f0`. No Lean run (lean and lake unavailable), qualification, independent proof review, BFSS numerical solve, or new existence/uniqueness claim.

## 1. External reading and transfer boundary

- [Rubinstein's reading guide, v1.1, December 14](https://math.uwaterloo.ca/~mrubinst/openai_erh/openai-rh-guide.pdf), pp. 1–5: the December 11 OpenAI Dedekind-zeta argument uses an arithmetic tensor inequality, a count of primes and a nonvanishing construction. The guide also compares the Alpöge–Claude argument, which uses theta derivatives and an arithmetic Gram determinant. Both use a scale parameter to make a small discrepancy detectable. No demonstrated mapping from their arithmetic objects to the BFSS operator.
- [Sutherland's independent verification record](https://math.mit.edu/~drew/erh/index.html), December 24 rerun: all eight checks on each of the two exports succeeded. This is strong machine-check evidence for the external statements. It is not our own repeat verification or a complete human audit of the manuscript. The primary paper is [here](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026).
- A more directly relevant prior result is the September 24 [unique threshold bound state preprint, counting section](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026/build/manuscript/sections/07-counting.tex). Its closing induction claims existence and uniqueness using the dimension of a massive kernel, recovery of proper cluster profiles and positivity of a projected Gram matrix. Read the counting section, not a full independent audit of all premises. Our [December 23 audit](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md) already knew this paper. The Riemann work suggests a useful comparison method, not a new BFSS theorem to import.

The reusable abstraction is to compare two finite quadratic forms with a controlled error and infer nonvanishing or rank. The next sections apply that elementary idea to the actual BFSS threshold problem. No arithmetic zeta zeros enter the proof.

## 2. Improved local estimate

Assume precisely the weighted range inequality (1) of the previous note on invariant compactly supported form vectors:

    ‖(I−P)t‖ ≤ √K D_r(t), K=66/25, P=projection onto ker H,
    D(v)=‖H^(1/2)v‖.

Here D_r is the r-weighted joint charge norm divided by four. Work within rotation singlets; the domain and cutoff smoothing are as in that note. For invariant v⊥ker H let n=‖v‖, d=D(v), a>0, R=a exp(T), T≥2, and χ the same logarithmic cutoff. In the prior calculation improve the coefficient of d:

    sup_r r χ(r)^2 = 4R/(e² T²).

Indeed for a≤r≤R use s=log(R/r) and maximize R e^(−s) s²/T² on [0,T]. The maximum is at s=2, and includes the endpoint value a from r≤a. The smoothing limit gives this bound as well, by uniform convergence on [0,R].

With X=‖χv‖, the previous argument now yields

    X² ≤ √K n [4R d/(e²T²) + √2 X/T],
    ‖1_{r≤a}v‖ ≤ X ≤ [√(2K)n + √(2K n² + 16√K n R d/e²)]/(2T).

Call the last expression B'(n,d). The improvement is significant when R is large. It uses the square of χ in the energy term as well as in the commutator term.

Let Eμ=Fμ−P, Fμ=μ(H+μ)⁻¹, and M_a be multiplication by the indicator of the radius-a ball. Eμ is positive, so Eμ^(1/2) maps unit singlets into ker H perpendicular with n≤1 and d≤√μ. For the latter, λ μ/(λ+μ)≤μ for λ>0. Put S=log(1/(a√μ)), choose T=S≥2 so R√μ=1. Define

    C = [√(2K) + √(2K + 16√K/e²)]/2 ≈ 2.63200903.

Then ‖M_a Eμ^(1/2)‖ ≤ C/S, and taking the product with its adjoint gives

    0 ≤ M_a(Fμ−P)M_a ≤ min(1,C²/S²) I.                       (5)

The same proof with Eμ replaced by 1_(0,μ](H) gives (5) for that spectral projection. Bounds are operator inequalities on singlets, where M_a preserves invariance. They include any positive eigenvalues near zero. The spectrum as a set does not determine its spectral type.

For a normalized compact singlet probe ψ supported in the ball, (5) gives a squared-logarithmic bound on its positive spectral contribution and on its low-energy spectral mass. The previous one-sided estimate concerned an arbitrary probe in the full singlet subspace, and should not be confused with this two-sided bound.

## 3. A finite form certificate and the Gram version

Let V map C^k into physical singlets, with columns supported in r≤a, Gram G=V*V. Let Y have arbitrary singlet form-domain columns (they need not have compact support). Define the finite Hermitian matrix

    L = V*Y + Y*V − Y*Y − μ⁻¹ (H^(1/2)Y)*(H^(1/2)Y).

Writing A=I+H/μ in form sense, completion of a square gives

    V*Fμ V − L = [A^(1/2)(Y−FμV)]*[A^(1/2)(Y−FμV)] ≥ 0.

Hence by (5) with b=min(1,C²/S²),

    V*P V ≥ L − b G.                                        (6)

A single positive direction certifies existence. At least j strictly positive eigenvalues of L−bG imply dim ker H≥j, since the Gram form of PV is strictly positive on that j-dimensional subspace. This works with nonorthonormal columns. A positive determinant alone does not establish the needed positive definiteness. For k=1 the certificate only needs the form energy and inner products, and avoids bounding the full operator residual by μ times the target error. It still needs very accurate control of the form term divided by μ. Inexact numerical inner products must be enclosed for the literal BFSS model. No upper bound for dim ker H follows from a finite probe family.

The simpler direct Gram version of weighted range duality is V*P V ≥ G−K W, where W is the Gram matrix of the weighted charge columns of V divided by 16, provided all columns satisfy the weighted graph hypotheses. This follows by applying the earlier range estimate to every linear combination. It subsumes the one-vector FIXED52 idea and avoids μ entirely. No new evaluated BFSS Gram data here. Since [BX](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md) already has a one-vector sufficiency theorem, do not reprove it or abandon O5 in favor of (6) without evidence of cost improvement.

## 4. A precise zeta-adjacent consequence

For compact unit singlet ψ let νψ be its spectral measure and p=νψ({0}). For S≥2,

    νψ((0,μ]) ≤ C²/S²,
    0 ≤ <ψ,Fμψ>−p ≤ C²/S².

For any fixed μ0≤e^(−4)/a² the positive-energy logarithmic integral is finite:

    ∫_0^μ0 (<ψ,Fμψ>−p) dμ/μ
      = ∫_(0,∞) log(1+μ0/λ) dνψ(λ)
      ≤ 4C²/log(1/(a²μ0)).

Use Tonelli and substitute t=log(1/(a²μ)) for the bound. Therefore the un-subtracted integral diverges exactly when p>0, and its divergent term is precisely p log(μ0/ε) with a bounded remainder as ε↓0. Also the low-energy log moments of order 0<q<2 are finite on the positive part, by the tail integral formula and the bound for 1_(0,μ](H).

This gives a quantitative connection to an operator's spectral measure and a logarithmic transform. It does not establish a spectral zeta trace or any relation to zeros of the Riemann or Dedekind zeta functions. Even a distribution of t=log(1/(a²λ)) with density 2/t³ on t≥1 has tail t⁻² but infinite positive exponential moments. Thus the estimate alone cannot justify integrating λ^(−s) for real s>0. No heat trace finiteness is assumed.

## 5. Reproduction and limitations

With S=10,20,30,40 the sufficient μa² values are respectively 2.06115e−9, 4.24835e−18, 8.75651e−27, 1.80485e−35; the error b is respectively 0.0692747, 0.0173187, 0.00769719, 0.00432967. This is a smaller parameter barrier than the previous illustrative one-sided norm test, on a restricted class of probes and for a squared-norm target. The known FIXED52 overlap floor ~0.00444954 concerns a noncompact trial; direct comparison requires a justified truncation and a lower bound for the local resolvent response. These numbers supply neither. Exact finite controls and the floating point scale calculation are in the [script](checks/resolvent_gram_scale.py).

Next: continue the anchor formalization independently. The direct O5 finite inequality remains the primary route to a qualified existence theorem. These bounds are an analytical alternative and may be useful for interpreting a certified RWE finite trial. No new governance or gate.
