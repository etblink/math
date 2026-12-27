# Odd ℓ | Mathematics Project Lead handoff

## Prompt to forward

Please continue D3 and D7 from [the D1 record](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/SLICE_GAP_2026_12_26.md) at `97225e9ad705289b23abcb7dd5c25dcdeaf83309`. Check current main for work since that pin. Treat the following as independent proof suggestions. Please test them against the original paired SU(2) operators and keep the existing qualification boundaries.

1. **First isolate the colour phase.** For each longitudinal parameter `s` choose `a′ = u a + v b` perpendicular to `s`, `b′ = u b − v a`, with a fixed choice at zero. Test the exact operator equality between the genuine fermion gauge action of `Transport.half a′` and `LowestLevel.half b′ c`. Use L6G6Q on each spin pair, L6G6S and OP2c on the vacuum, then G4H and G1A on the equalizer. This should determine the sign without expanding the full Fock space.
2. **Bind the spatial factor separately.** Use `FullRotations.all_planes 8 7` at π, `LightInvariants.biv87` and `TurnedLevel.generator_turn`. Check the factor 4096 and the order (8,7). Prove the five stabilizer identities and the odd identity for the Gaussian average of a highest-weight core vector. Use the corrected turn at each `s`, then `odd_component_turned`. Extend vanishing via `WeightRestriction.generated_eq` and stability of the component kernel.
3. **For D7**, transport the axis-8 inequality using actual paired plane actions on the smooth core. Verify the pullback direction and the rank-one field on arbitrary fermions. Separate the zero-radius case. Please distinguish a result for a generated core module from one for the full closed sector.
4. **For D5 later**, test the finite raw cutoffs plus one extra smooth cutoff below before building a sphere integral. In D6 keep the coefficient `d = √2/(64π²)` in front of `r` and choose `Kη ≤ d/2`. Please report the first precise missing lemma if a route fails, and preserve failed controls. No gate or RWE transfer is requested.

---

## Supporting derivations

The suggestions below are analytical. The finite checks at the end are reproducible separately. None of these new steps has been compiled or replayed in Lean.

### D3 | Fix the sign using one pair at a time

Use the normalized Majoranas of [SliceGap.fam](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/SliceGap.lean#L39). The symbols for colours also denote their Majorana families. For a fixed parameter `s ≠ 0` choose $(u,v)=(-s_b,s_a)/\|s\|$. At zero use $(1,0)$. The colour matrix $2a'a'^{T}-I$ negates $b'$ and $c$. Its action on the longitudinal plane followed by the spatial sign fixes `s`. The transverse action is orthogonal. Choose the matrix for the whole Gaussian integral at that `s`, before integrating over `z`. A selection varying with `z` would need a separate change-of-variables proof.

Set $D_\alpha=b'_\alpha c_\alpha$ and $H=\prod_{\alpha=0}^{15}D_\alpha$. Distinct factors commute and $D_\alpha^2=-I$ by CAR. The key is the **pairwise** identity in [L6G6Q](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSPhysicalDomainL6G6QPairedSourceThetaVacuumProbe.lean#L67), stronger for this purpose than cancellation after summing all 16 indices. Extend linearly in the heavy colour, use the same factor of 2 on both normalized products, and identify the vacuum Ω by [L6G6S](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSPhysicalDomainL6G6SOriginalGaugeVacuumIdentificationProbe.lean#L35). For each pair $e,o$ from `spinPairEquiv.symm`,

$$
(D_e+D_o)\Omega=0
\quad\Longrightarrow\quad
D_eD_o\Omega=-D_e^2\Omega=\Omega .
$$

Regroup the commuting factors into the eight pairs, so $H\Omega=\Omega$. The genuine gauge action $U$ fixes this same nonzero vector by [OP2c](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OP2cNonzeroOriginalGaugeVacuum.lean#L29). The vacuum here is the original exterior Fock vacuum. It need not lie in the frozen lowest level.

Use [Transport.half_mem and half_adjoint](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/lean/Transport.lean#L131) and [G4H](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG4HExactThetaCovarianceProbe.lean#L118) to show $U$ intertwines the three families with signs $(+,-,-)$ in the turned basis. Check the index convention between `actualColor` and `adjointCoefficient`. A transpose is harmless for this symmetric matrix. For $H$ the same signs follow by CAR, or by [half_eq](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/LowestLevel.lean#L114) and [full_anti](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/LevelSymmetry.lean#L157). Undo the basis change. The equalizer $\ker(U-H)$ is stable under every original θ and contains Ω, so [pairedTheta_irreducible](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean#L109) makes it the entire space. This also gives a control for a spurious global minus sign, which intertwining alone cannot detect.

### D3 | Spatial normalization and the action on functions

[FullRotations.all_planes](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/supplement/FullRotations.lean#L59) supplies a single group element with matching spatial, spin and fermion exponentials. The spatial lift and the gauge action are separate. For $i\ne j$, reindex the 48 labels with `pairedLabelEquiv`. Check [S_eq and K_quad](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/supplement/FermionAlgebra.lean#L18), [quadN](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/supplement/QuarterTurn.lean#L123) and [sourceNormalizedGamma](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2BFSSSource48NormalizedFockGammaProbe.lean#L38) to obtain, after converting operator types,

$$
K_{ij}=\tfrac18\sum_m\operatorname{biv}(m,i,j),\qquad
K_{87}=\tfrac14\sum_{m,q}m_q m_{q+8}.
$$

Here $m$ ranges over the three normalized colour families and $0\le q<8$. The second equality uses [biv87](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/LightInvariants.lean#L103). Apply [generator_turn](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/TurnedLevel.lean#L41) **before** factoring the exponential, so the product is already in the turned basis. The 24 commuting summands $B=m_qm_{q+8}$ square to $-I$. Each contributes $(I+B)/\sqrt2$ at angle π. Hence

$$
4096\,\exp(\pi K_{87})=\operatorname{rot}(a')\operatorname{rot}(b')\operatorname{rot}(c).
$$

The native star-plane order is (7,8), requiring angle **−π** for this positive product. Identical spatial half-turns do not establish equality of the lifts.

On the finite-dimensional generated smooth core module $W$, prove the evaluation formula for $e^{itJ_{ij}|_W}$ by the chain rule along $e^{-tG_{ij}}x$ with the fibre factor $e^{tK_{ij}}$, where $G_{ij}=E_{ij}-E_{ji}$. The derivative at zero is $iJ_{ij}$ by [CoreEstimate.rotation_apply](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/zero-modes-20261223/lean/CoreEstimate.lean#L23) and the off-diagonal `rot_eq`. One proof differentiates $e^{tK_{ij}}(e^{-itJ_{ij}|_W}f)(e^{-tG_{ij}}x)$ and shows it is constant. Expand in a finite basis of $W$ to handle variable evaluation.

For planes fixing 8, change the transverse integration variable orthogonally. The Gaussian average $A_s:W\to F$ then intertwines the finite actions. Differentiate this finite-dimensional identity to get $A_s(iJ_{ij}f)=K_{ij} A_sf$. This avoids differentiating the integral directly. Use the five planes (0,1), (5,6), (2,4), (1,3), (4,6) on the highest vector. For the combined half-turn the odd eigenvalue gives $-1$ and the gauge turn fixes the state, or the appropriate cut state. This yields the exact $-4096$ hypothesis of [odd_component_turned](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/TurnedLevel.lean#L83).

For every plane fixing 8, [generator_commutes](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/LevelSymmetry.lean#L60) and [level_comm](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/rotation-sectors-20261226/lean/LevelSymmetry.lean#L245) give stability of the kernel of `low ∘ A_s`. Use [generated_eq](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/WeightRestriction.lean#L44) with the eigenvector and raising equations. The half-turn eigenvalue is needed only on the generators of the module. The old [HighestWeight](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/ValleyBound.lean#L106) assumptions alone do not state odd parity or all five annihilation equations.

### D7 | Transport only the inequality

[Onto.transitive](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/supplement/Onto.lean#L260) with the full index set gives a product of star-plane turns sending $e_8$ to the desired unit direction. Use its inverse for the state if needed. With the [frameLin](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/FrameSlice.lean#L18) convention $x\mapsto S^T x$ for the spatial pullback, require $S^T e_8$ to be the target direction. Prove the energy identity along products. This may avoid a new theorem for arbitrary lifts. [space_onto](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/supplement/FullRotations.lean#L23) is also available for a specified proper frame.

Use [HBD11](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD11PairedSmoothCoreAction.lean#L41) for the core action, [HBD12](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD12PairedCoreOrbitalIntertwining.lean#L39) for position and derivative transport, and [HBD4](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD4PairedThetaConjugation.lean#L73) for θ conjugation. Combine the latter with gamma covariance for the rank-one field. [Z_plane](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/lean/FieldPowers.lean#L107) only transports a particular polynomial field on the seed. Check the resulting quadratic form against [frameEnergy](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/FrameField.lean#L192) and [frameEnergy_le](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/ValleyBound.lean#L77). At $r=0$ the frozen field and oscillator potential vanish and the remaining kinetic sum is nonnegative.

### D5 | A finite partition with an expendable extra term

Keep the existing net and thresholds. Write $p_j$ for the `raw (some j)` cutoffs in [ColourPartition](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/ColourPartition.lean#L96) evaluated on the current compactified squared lengths, and $p_0=\prod_j(1-p_j)$ for `raw none`, using 0 here only as an outer-cell label. For $m$ cone cells, take

$$
\chi_i=p_i/\sqrt{m+2},\qquad
\chi_*=\sqrt{1-\sum_i\chi_i^2},
$$

where the sum includes the outer cell. Each $p_i$ lies in $[0,1]$. The elementary product inequality $1-\prod_j(1-p_j)\le\sum_jp_j$ gives $\sum_i p_i\ge1$. Cauchy–Schwarz gives

$$
\frac1{(m+1)(m+2)}\ \le\ \sum_i\chi_i^2\ \le\ \frac{m+1}{m+2}.
$$

Thus the extra square root is uniformly smooth on the model domain, including before compactification. Apply `gradient_bounded` to all model functions. Cone cutoffs retain their line symmetry and support. The outer support still permits `outer_bound`. Use [angular_gram and rot_cutoff](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/AngularCutoff.lean#L50) for the cone pieces. The extra and outer terms need no colour symmetry.

Apply [upstream coreForm_ims](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/MathematicalPhysics/BFSS/Cutoffs.lean#L137) to all pieces. Discard **only** $q(\chi_* f)\ge0$ on the lower-bound side by [coreForm_nonneg](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/MathematicalPhysics/BFSS/Core.lean#L110), which holds on the entire smooth core. Retain the extra gradient in the error estimate. The retained pieces control at least $1/((m+1)(m+2))$ of the original moment. The old [class_bound](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/ClassBound.lean#L109) proof needs this inequality in place of its exact moment identity.

To reuse one canonical colour estimate for every cone, separately prove transport of each cut state, its moment and its form by a genuine gauge action. The bisector construction in [same_colour](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/lean/Transport.lean#L167) works after choosing the representative of the line with nonnegative first coordinate. [core_action_commutes](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSUGC1FullCoreGaugeAction.lean#L59) supplies charge intertwining. This remaining transport step matters even for a finite net.

### D6 | Keep the actual coefficient

D1 gives $d=\sqrt2/(2C)=\sqrt2/(64\pi^2)$ multiplying $r$. In [cell_bound](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/claim-a-20261223/lean/CellBound.lean#L63) the relevant replacement is $d-K\eta$. With $K\ge0$ take $\eta=\min(1,d/(2(K+1)))$. The existing cone geometry gives the longitudinal moment at least half the full moment, leaving $d/4$ before the finite-cover loss. The heavy-sector contract assumes $N\ge3$ and cannot be instantiated with a fictitious weight. A bound with an abstract positive coefficient, core density in the intended sector, and the closed-operator passage still need verification.

### Evidence and limits

Compared [openai/math BFSS](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/MathematicalPhysics/BFSS) with the fork at the D1 pin. All 74 direct upstream files have identical names and Git blob IDs in the fork. The [provenance tree](https://github.com/etblink/Foundational-Convergence-Program/tree/cf06212a57db0ceffad74bd78280a8a240856a17) contained no Lean files. The [RIS1 record](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md) identifies test commit `2f141b8318e673514c80d6c798afbf08441ec2b4`. The following 18 files matched both that commit and the [qualifier pins](https://github.com/etblink/math/blob/97225e9ad705289b23abcb7dd5c25dcdeaf83309/research/invariant-spectrum-20261225/qualify_ris1.py).

- CLA and zero modes — WeightRestriction, ColourPartition, ClassBound, CellBound, ValleyBound, GeneratorRelations, FrameSlice, FrameField, AngularCutoff, CoreEstimate.
- RIS1 — Transport, FullRotations, Onto, FermionAlgebra, QuarterTurn.
- Original Fock sources — L6G6Q, L6G6S, OP2c.

File identity does not confer qualification on a new bridge. The accompanying `odd_ell_checks.py` checks 20,736 gamma anticommutator entries and 512 ordered-plane entries from the original arrays, 1,152 matrix entries for one spin pair over three frozen colours and six rational axes, the vacuum sign reversal, 81 longitudinal inputs with a fixed-axis counterexample, and 3,905 finite cutoff profiles. It models the exterior action on three modes and uses exact integer and rational arithmetic. It does not verify the full function-space action, every axis, or the spectral conclusion.

