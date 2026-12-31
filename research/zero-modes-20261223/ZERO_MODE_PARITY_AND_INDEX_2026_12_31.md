# Zero-mode uniqueness: central rotation and the L² index (2026-12-31)

**Evidence:** A (analytical source-bound argument) + C (exact finite check); no Lean run here. **Baseline:** `fe996ad88e5c39d17ed6633e31cc7bf88c900e7d`. The source-first replay of the existing existence theorem remains separate. No gate, qualification change, new claim of priority, or change to the Assistant's branch.

## 1. Why change the uniqueness approach?

Let H be the original paired physical SU(2) Hamiltonian and P its zero spectral projection. The FIXED52 overlap and localization checkpoints concern one normalized trial f and the distinguished vector Pf. The estimate ||Pf||² > 1397/10000 (A+C) gives no upper bound on dim ker H. Even a normalized vector with ||Pf||=1 and arbitrarily small tail cannot give such a bound: take H ⊕ H, f ⊕ 0, with the same localization observable on both summands. The trial estimates remain identical and the kernel dimension doubles if finite and nonzero. This is a logical counterexample to inference from those data, not a second BFSS zero mode.

A unique invariant fermionic vector at the origin likewise does not suffice: even if all eigenfunctions are smooth and their value there belongs to a one-dimensional invariant fibre, evaluation on the kernel would have to be injective. The present result does not establish injectivity. See Hoppe, Lundholm and Trzetrzelewski, [arXiv:0809.5270](https://arxiv.org/abs/0809.5270), for the distinction between an invariant value and a full wavefunction.

The direct route in the literature is more promising. Sethi and Stern, [Invariance Theorems for Supersymmetric Yang-Mills Theories, hep-th/0001189v2](https://arxiv.org/pdf/hep-th/0001189v2), PDF p. 3, combine rotational invariance with the non-Fredholm L² index of one for two D0-branes to conclude uniqueness. Their earlier [D-Brane Bound States Redux, hep-th/9705046v3](https://arxiv.org/pdf/hep-th/9705046v3), Table I and §5.4, computes the nine-dimensional principal contribution 5/4 and the boundary contribution −1/4. That is a published external result, not our own native theorem. It is not a priority claim or an independent rederivation. Exact identification of their operator, physical constraint, grading and domains with our definitions is still an obligation.

We have [ZMI1 GREEN](ZMI1_GREEN_2026_12_23.md): every zero mode of the original model is fixed by its paired rotation group. The missing short bridge is the sign of the central rotation on the literal Fock space.

## 2. Native parity: an exact sign calculation (A)

Write Γ_p for the normalized Majorana operator `sourceNormalizedGamma` and flatten the source label (mode j, Majorana r) to p=2j+r, 0≤p<48. In the accepted paired convention a spin label α and colour A correspond to

    p(α,A) = 2(3 floor(α/2)+A)+(α mod 2).

The normalization gives Γ_p²=1 and Γ_pΓ_q=−Γ_qΓ_p for p≠q. The actual spatial 7–8 plane generator uses the literal matrices γ7=X⊗I⊗I⊗I and γ8=Z⊗I⊗I⊗I. Their product has upper-right block −I8 and lower-left block I8. Since `sourceSpinPlaneGenerator` is half the gamma two-form, the repeated-colour 48×48 matrix A has A[p,p+24]=−1/2 and A[p+24,p]=+1/2 for 0≤p<24, no other nonzero entries.

The exact `originalSource48BivectorK` is the all-ordered-pairs sum (1/4)Σ A[p,q]Γ_pΓ_q. Hence

    K_7 = −(1/4) Σ_{p=0}^{23} B_p,     B_p = Γ_pΓ_{p+24}.

Each B_p squares to −1. Distinct B_p commute (four swaps), so the exponential factorizes and exp(−π B_p/2)=−B_p. In the given order,

    exp(2π K_7) = ∏_{p=0}^{23}(−B_p)
                = Γ_0 Γ_1 ... Γ_47.

The sign is positive: 24 factors of −1 and 276=24·23/2 reorderings, both even. This fixes the scalar phase, which a commutator test would not determine.

With the literal creator/annihilator convention

    Γ_{2j}=c_j†+c_j,   Γ_{2j+1}=i(c_j†−c_j),
    Γ_{2j}Γ_{2j+1}=i(1−2c_j†c_j).

Multiplication over all 24 modes gives i^24=1 and the fermion-number grading Π=(-1)^F. Thus the full-turn fibre action is exactly Π, not −Π. This is fermion occupation parity, not spatial inversion X↦−X.

The following source bindings are read at the baseline (see exact blob pins in the script):
- `SU2RealGammaProbe.lean` (literal signed permutations), `OperatorDependencies/SU2BFSSFullAlgebraDataProbe.lean` and `SU2BFSSG1APairedThetaProbe.lean` (original data and ordered labels).
- `SU2BFSSSource48NormalizedFockGammaProbe.lean`: `sourceNormalizedGamma_eq_paired`, `sourceNormalizedGamma_sq_one`, `sourceNormalizedGamma_pairwise_CAR`; `SU2FermionFockProbe.lean` and `SU2FermionF2Probe.lean`: creators, annihilators and Majoranas.
- `P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean`: generator normalization; `P3AuxHardyG18GFermionRotation.lean`: `planeMatrix_paired_entry`, `planeK`, `planeFiber_apply`; `SpinPlaneCovariance.lean` and `Core.lean`: the half gamma two-form.

## 3. Transfer to the physical kernel (A, not Lean)

At angle 2π the orbital isometry is identity, since the spatial generator is the standard antisymmetric 7–8 unit plane matrix (HBD7–9). By `pairedPlaneCoreAction_apply` (HBD11) this action is fibre parity pointwise on the smooth core. `pairedPlaneL2Action_core` (HBD20) and density of the core extend the equality to the full L² action because both sides are bounded. `pairedRotationL2_generator` (HBD32) identifies that L² operator with the actual paired rotation group generator at (7,2π). By `pairedRotationHaarProjection_mem_fixed` (HBD33) and ZMI1's `FCP.ZeroModeInvariance.zero_mode_rotation_invariant`, every physical zero mode is fixed by this operator.

**Conclusion (A using qualified ZMI1 plus the above calculation):** every native physical zero mode has even fermion number; the odd-parity part of the kernel is zero. This conclusion is not yet a separate native Lean theorem. It does not assert that every rotation-fixed physical vector is a zero mode. The proof uses no trial seed, O5 tables, or generated FIXED52 sources.

Suggested minimal binding: prove the block exponential formula generically in a complete normed complex algebra, then instantiate the 24 factors; bind the Clifford volume to the Fock grading through the transported occupation basis; use the existing group/core/density donors. Avoid building any large Fock matrix. Only one plane is needed. If the explicit parity operator is not already present, use the ordered product of the 24 bounded factors 1−2c†c, prove it a self-adjoint involution, and compare it to the full turn.

## 4. Exact finite audit (C)

Run, with Python 3.10+ and a repository checkout containing the pinned sources:

    python research/zero-modes-20261223/check_central_rotation_parity.py . --output /tmp/parity.json
    cmp /tmp/parity.json research/zero-modes-20261223/central_rotation_parity_receipt.json

The script checks Git blob identities for the source files, parses the literal gamma tables rather than inserting a separate table, constructs the 48×48 integer matrix equal to twice the spin-plane matrix, and verifies all eight star planes. For each plane all 24 disjoint bivectors square to −1, commute and multiply with the actual exponential signs to the positive full Clifford word. Plane index 7 has exactly the matching in §2. An additional 304 occupation masks test the Fock action in integer phase arithmetic. These tests are not an exhaustive 2²⁴-vector proof; the per-mode argument in §2 supplies the general identity. Two independent executions returned byte-identical JSON. No numerical eigenvalue computation.

Controls: reversing one block sign changes the phase; omitting a block changes the word; doubling the generator gives identity rather than parity. Reversing *all* 24 signs is deliberately blind at a full turn. Do not mistake the script for a proof of the exponential or domain transfer: it audits the finite coefficients and Clifford signs used by the analytical argument.

## 5. Exact remaining uniqueness obligation

For the physical Hamiltonian and grading Π, write K± = {u ∈ dom H : H u=0, Πu=±u}. The preceding argument gives K−={0}. An L² index theorem with finite-dimensional kernels and

    dim K+ − dim K− = 1

would therefore imply dim ker H=1, independent of the FIXED52 trial. To express this as a chiral supercharge index, additionally bind the grading to the literal charge operators, their closed domains and their adjoints (the oddness on the core follows from a single Majorana in each term and must pass to closure), and bind the common charge-square kernel to H. Index results for a different extension are not sufficient.

Critical distinction: CLA6 has spectrum [0,∞), so zero is not isolated in the full Hamiltonian. Neither the usual Fredholm-index shortcut nor a global spectral projection estimate with a positive gap is available. A formal cancellation of nonzero eigenvalues in an infinite-volume heat supertrace is not justified. The external argument uses a cutoff and a contribution from infinity. A native index route must establish the regulated index formula, calculate both pieces, control its limits, and check domain and grading orientation. Do not insert 5/4−1/4=1 as an axiom or equate the bulk term alone with the index.

Next: audit the external model/domain dictionary and the non-Fredholm boundary step against existing qualified frozen-valley estimates; identify a minimal analytic closure rather than reproduce the index computation blindly. Leave the source-first existence replay isolated. The overlap/localization work remains valuable for constructing and estimating a specific projected vector, even though it does not prove uniqueness.
