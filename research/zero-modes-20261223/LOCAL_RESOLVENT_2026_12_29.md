# First-order shell error and a local zero-mode test

December 29, 2026. Analytical deductions at `ed0f426af266fe127d143058d879bbbb7322741f` for the original paired relative SU(2) model. No new Lean run, independent reading, qualification or evaluated BFSS witness. The two arguments below can be checked separately.

## 1. How much cancellation does the spectral argument need?

Retain the notation of [the first-order calculation](../multiplets-20261227/FIRST_ORDER_AND_ANCHOR_NORM_2026_12_28.md) §3. There is a weaker integrated route that skips the transverse annihilator calculation for the charge estimate. It does not remove the mixed-type norm obligation.

On sufficiently large good shells L=2^(j+3), put f=χ(r/L) exp(−G) Z and fτ=exp(iτr) f. The proof of [trial_ratio_far](../partial-waves-20261226/lean/FarTrial.lean) with frequency zero, before choosing the final tolerance, gives

    ‖H f‖² ≤ C M_j/L,      ‖f‖² ≥ c M_j > 0.

Use [Trial.H_bound](../invariant-spectrum-20261225/lean/Trial.lean) and the upper and lower integral estimates inside that proof. The existential conclusion alone would not give the rate. On the invariant physical core use InvariantSpectrum.square_value and symmetry. For each β,

    ‖Qβ f‖² = ⟨f,H f⟩ ≤ ‖f‖ ‖H f‖ ≤ C' L^(−1/2) ‖f‖².

Here invariance for the square means gauge invariance. The radial product rule gives Qβ fτ − τ Nβ fτ = exp(iτr) Qβ f. Thus the empty word costs O(L^(−1/4)) in relative norm, uniformly in real τ.

To propagate this to a word one cannot just commute Q through a matrix. Expand Qβ f first. With Bβ=iKβ(∇G)+potβ, the difference from χ exp(−G) Bβ Z consists of differentiated χ and Z. It is bounded in norm by C L^(−1) ‖f‖ by the same upper integral estimate, since Z is smooth on the unit sphere. Hence the undifferentiated B term has relative size O(L^(−1/4)).

For a fixed homogeneous polynomial p of degree k and W a product of normalized N letters, expand Qβ(p W fτ). Remove the exact phase term. Derivatives on p,W,χ,Z cost O(L^(k−1)) ‖f‖ together. In the remaining term move Bβ through W by the [scalar anticommutator](../multiplets-20261227/S1_ALL_WORDS_2026_12_28.md). The terminal term is (−1)^length(W) p W χ exp(−G+iτr) Bβ Z. Each contraction costs at most a constant times L^k (G/r) exp(−G) on the shell, hence O(L^(k−1)) ‖f‖ after integration. For finite sums A of these multipliers,

    ‖Qβ(A fτ) − τ Nβ A fτ‖ ≤ C_A L^(k−1/4) ‖f‖.

The same holds with a fixed extra word on the left. The finite CAR reduction in the linked note gives uniformity over arbitrary prefixes. This suffices wherever the [spectral argument](../multiplets-20261227/ISOTYPIC_AND_ESCAPING_WITNESSES_2026_12_28.md) divides by a lower bound c L^k ‖f‖ and only needs o(1). It does not prove the stronger pointwise S1 or its O(1/L) relative rate. For scalar polynomials the word step disappears entirely.

## 2. From weighted range duality to a local resolvent estimate

Work on physical rotation singlets. Write P for the orthogonal kernel projection, D(v)=‖H^(1/2)v‖ and D_r(v)²=Σβ ‖r Qβ v‖²/16. The unweighted sum divided by 16 is D(v)². Use K=66/25.

The input for invariant bounded-support form vectors t is

    ‖(I−P)t‖ ≤ √K D_r(t).                                      (1)

Here is the precise reduction. Apply [original_weighted_range_pairing](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSRD1AOriginalWeightedRange.lean) with the regulated singlet Hardy bound on Hu tests as in [68E](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD68EWeightedRangeEndpoint.lean). Average u under rotations first. This preserves the pairing and contracts ‖Hu‖ by commutation. Take the supremum over the dense range in ker(H)⊥ and let ε decrease to zero, since the squared regulated energy is D_r(t)²+ε²D(t)². For the weighted graph condition approximate in the physical charge graph and multiply approximants by a smooth radial cutoff equal to one on a neighborhood of the support. The product rule with bounded symbol controls graph convergence, and the weight is bounded on the common compact support. This also works directly for t obtained by a smooth compact cutoff of a form vector. This is a paper use of the range proof, not an inference about overlap from a bare existential kernel conclusion.

For invariant v perpendicular to ker H put n=‖v‖, d=D(v). Fix a>0, T>0, R=a exp(T). Let χ be one up to a, zero beyond R and linear between in log r. Then |r∇χ|≤1/T. Use smooth versions by moving the ends inward by η in log radius and convolving with a smooth probability mollifier supported in [−η,η]. The derivative bound becomes 1/(T−2η). Pass to the limit in the scalar inequality below. Set X=‖χv‖. Testing (1) with **the square of the cutoff** gives

    X² = ⟨v,(I−P)χ²v⟩ ≤ √K n D_r(χ²v)
       ≤ √K n (R d + √2 X/T).

Indeed the principal symbol has norm |∇χ|/√2 per charge, and differentiating χ² leaves a factor χ. Consequently

    ‖1_{r≤a} v‖ ≤ B(n,d) = (b + √(b²+4c))/2,
    b = √(2K) n/T,       c = √K n R d.                         (2)

For normalized invariant ψ, Fμ=μ(H+μ)⁻¹, μ>0, take v=(Fμ−P)ψ. Spectral calculus gives n≤1 and d≤√μ/2 by 4μλ≤(λ+μ)². Thus on the singlet subspace

    ‖1_{r≤a}(Fμ−P)‖op ≤ min(1,B(1,√μ/2)).                     (3)

For μa²<1 take T=log(1/(μa²))/4. Then R√μ=(μa²)^(1/4) and (3) goes to zero at least as fast as O(1/log(1/(μa²))). The ball stays fixed. No global spectral gap is used.

## 3. What one approximate solve can certify

For y in the physical operator domain, put e=‖(H+μ)y−μψ‖/μ. Positivity gives ‖y−Fμψ‖≤e. Thus

    ‖Pψ‖ ≥ max(0, ‖1_{r≤a} y‖ − e − B(1,√μ/2)).              (4)

A positive right side certifies a zero mode. An inconclusive test excludes nothing. Conversely if Pψ≠0 choose a ball capturing positive norm of Pψ, then take μ sufficiently small and y sufficiently accurate. The residual must be bounded for the original operator, including any discretization and exterior errors. An alternative for invariant y uses B(‖y‖,D(y)) in (4), by applying (2) to (I−P)y and bounding ‖P(y−ψ)‖≤e. In particular a direct form trial y already gives ‖Py‖≥‖1_{r≤a}y‖−B(‖y‖,D(y)), without a solve.

Scale check, Python 3, rounded illustration only. With μa²=exp(−4T), T=10,20,40 the errors B are 0.229943, 0.114891, 0.057446. At T=40 this choice takes μa²≈3.26×10⁻⁷⁰. A residual of order μ times the desired accuracy can be very demanding. These parameters are sufficient, not optimized.

    from math import exp, sqrt
    for T in (10,20,40):
        b = sqrt(132/25)/T
        c = sqrt(66/25)*exp(-T)/2
        print(T, exp(-4*T), (b+sqrt(b*b+4*c))/2)

Control linking §§1–2. Take normalized nonconstant even scalar highest-weight shell trials u_L at τ=0 with the established polynomial lower norm (e.g. degree two). Their nonzero rotation weight makes Pu_L=0 by ZMI1. Section 1 gives D(u_L)=O(L^(−1/4)). Nevertheless

    0 ≤ 1−⟨u_L,Fμ u_L⟩ ≤ D(u_L)²/μ → 0    for μ=L^(−1/4).

Their support misses every fixed ball eventually. Even ‖Fμu_L−u_L‖² is bounded by the same deficit, so their local response vanishes. This example concerns a moving probe outside the singlet sector. It does not test (3) on singlets. For a fixed probe the global strong limit always gives P.

The [November audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md) §4 already uses the resolvent limit with a computer-assisted FIXED52 overlap bound. The addition here is a finite-μ local error estimate. No positive BFSS evaluation of (4) is supplied. Prioritize the [direct O5 inequality](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md) over a high-precision solve unless actual certified trial data favor (4). No inference about Riemann zeta zeros, uniqueness or qualification follows.
