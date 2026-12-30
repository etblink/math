# Casimir and Ward reductions for the original FIXED52 certificate

2026-12-30 Pacific. Lead continuation from the Assistant's [anchor and first source identities](../zero-modes-claude-anchor-20261229/ANCHOR_MOMENT_AND_FIRST_SOURCE_IDENTITIES_2026_12_29.md), exact commit `4368e385c064cd2cd45e8083262407d64f3882e4`. That branch is integrated unchanged (L, not qualified). All seven Lean source SHA256 hashes match the local receipt; its fourteen axiom-root reports use only the standard axioms, seven checker exits are zero and twelve altered statements were rejected. This review checked source/receipt correspondence and statements, **not an independent Lean replay**. Donors reused; two source-less archived modules remain in the moment and identity closure. No qualification change.

This new work is **A+C**, independent matrix verification and analytical consequences. The target remains the original FIXED52 trial, with conditional sharp-Hardy endpoint `23·literalA < 10·literalMass` (L). No zero mode is proved to exist.

## 1. Conventions and direct literal checks

Use spin-colour ordering (s,a) with 48 Majoranas, {θ_i,θ_j}=δ_ij, and real skew matrices M. Set D(M)=θᵀ M θ and X_M=iD(M); D(M) is skew-adjoint, X_M self-adjoint. CAR proves [D(M),D(N)]=2D([M,N]); this is the bilinear Lie representation to formalize once for arbitrary carrier. See existing adapted-mode binding `bil_mode_comm`, native Clifford `car_apply`, `Tn_adjoint`, `hT_native` and `originalTrialK`.

Let G_i be the literal 16×16 gamma and E_a(b,c)=ε_abc (3×3); write
- M_ia=G_i⊗E_a, K_ia=X_(M_ia); this is the literal cyclic contraction with normalized Majoranas (the two cyclic terms agree, factor 2).
- C_a=X_(I⊗E_a), S_ij=X_(G_i G_j⊗I) for i<j. These are scaled infinitesimal colour and rotation generators, whose action kills the invariant unit seed v. The exact source normalization bridge remains to be written in Lean.
- Y(x)=Σ x_ia K_ia/√2, Y_e=K_e/√2. In what follows s=Σ x², u=second elementary invariant of XᵀX, and v denotes the seed, not the third Gram invariant.

The independent check reads the bound integer rows of `BFSSMSYPythonGammaRows.lean`, not the Assistant's Kronecker script. It verifies the literal Clifford signs, and every 4-index alternating coefficient of the operator-square identity (194,580 quadruples). In D(M)² the degree-two part cancels, the scalar part of X_M² is ½Σ M_ij², and the four-distinct-index part is a common multiplier of the Pfaffian of the corresponding four entries. Thus the finite test proves the requisite matrix coefficient identity, and CAR transfers it on paper:

```
T_K = Σ_p K_p² = 1440·I − 3Σ_a C_a² − Σ_{i<j} S_ij².
T = Σ_p Y_p² = T_K/2.
Σ_p [K_p,[K_p,K_q]]=200 K_q.
Σ_a [C_a,[C_a,K_q]]=8 K_q;
Σ_{i<j}[S_ij,[S_ij,K_q]]=128 K_q.
```

The script also verifies the matrix generator commutators for every K_q. The constants match Claude's independent check. On the seed, T v=720v. On Y(x)v, T Yv=644Yv, since C and S kill v and the double adjoints above apply. Using the Y-scaled double commutator d=100 gives a sandwich identity

```
Σ_e Y_e Y(x) Y_e v = [(720+644−100)/2] Y(x)v = 632 Y(x)v.
```

## 2. Degree two and cross degrees one/three

Use `DegreeOne.field_gram` (L) and put m₂=(80/3)s. For F=Y²v, ΔF=2Tv=1440v. By invariance each of Σ_e‖Y_e Yv‖² and Σ_e‖Y Y_e v‖² is a scalar times s; the constants agree by summing over all unit coordinate directions and exchanging the two labels. (Do not equate the summands individually.) The first is 644 m₂. The real cross term is 632 m₂ by the sandwich identity. Hence
```
τ(Y²v,Y²v) = 2(644+632)m₂ = (204160/3)s.
Δ‖Y²v‖² = 2τ+4·720 m₂ = (638720/3)s.
```
The squared norm is a homogeneous invariant quartic. A real 9×3 matrix can be brought to a diagonal singular-value representative using proper spatial and colour transformations; a spare spatial axis permits any required sign adjustment, so the invariant quartic is αs²+βu. Here Δs²=116s and Δu=32s (count the 2×2 squared minors). The anchor fourth moment from the earlier exact packed pilot is α=48512/33; it needs a **native** proof of ‖B² seed‖²=47,465,693,184. Thus β=14568/11 as in the Assistant's degree-two prediction.

One additional product-rule application gives a vector identity at all x:
```
Δ(Y³v) = 2(TY+YT+Σ_e Y_e Y Y_e)v
        = 3992 Yv.
Δ(sYv) = (2·27+4)Yv = 58Yv.
```
For P=Yv and Q=Y³v, the scalar Gram is ‖Y²v‖², and 2τ(P,Q)=ΔgM(P,Q)−gM(P,ΔQ). Thus τ(Yv,Y³v)=(159680/3)s and τ(Yv,sYv)=29(80/3)s. All degree-three sections of the literal trial consist of these two terms; no Φ or H₃ enters degree three.

The exact section coefficients from the manifest now determine:
- 3 mass and 3 tau records of degree-two sections (Claude's predictions independently reproduced);
- 4 mass and 4 tau cross records between degree-one and degree-three sections;
- 4 one-sided Y records between degree-one and degree-two sections, because ⟨Yv,Y·Y²v⟩=‖Y²v‖².

All 18 match the frozen coefficients exactly. For the native two-sided y convention, `yG=2*frz` needs the existing one-sided Y normalization binding (see `ReducedSource.Source`, native `Zn` and the earlier [analytical audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md)). These are A+C predictions, not 18 new local Lean theorems.

## 3. New Ward identity for the weighted correction: every right degree-one beta

This is the more useful independent extension. Let p=(i,a), q=(j,b) and let e_ab be the elementary 3×3 matrix. Native `Aop Tn p q`, in `BFSSFixed52NativeClifford` and `BFSSFixed52NativeAOps`, is 2θᵀ F_pq θ with F_pq=G_i G_j⊗e_ab. Subtract 16δ_pq to obtain the skew part B_pq=D(F_pq−F_pqᵀ). The scalar trace gives exactly that subtraction. Put
```
R_ij = D((G_i G_j−δ_ij I)⊗I),
L_ab = D(I⊗(e_ab−e_ba)).
```
Both extend antisymmetrically over the index pair. Direct multiplication with E_a E_b=e_ba−δ_ab I gives
```
F_pq−F_pqᵀ = [M_p,M_q]
             +2δ_ab (G_i G_j−δ_ij I)⊗I
             +2δ_ij I⊗(e_ab−e_ba).
```
All 729 ordered coordinate pairs pass exact literal-matrix comparison. Controls detect reversed commutator on 702 pairs, omitted rotation term on 216, and omitted colour term on 54. Blind cases are genuine zero contributions. Since [Y_p,Y_q]=−D([M_p,M_q]), CAR now gives the operator identity
```
B_pq = −[Y_p,Y_q]+2δ_ab R_ij+2δ_ij L_ab.
```

Write B_e(x)=Σ_p x_p B_pe and ℬP=Σ_e B_e(x)∂_e P. For an equivariant smooth P with generator conventions R_ij P=−4 ℓ_ij P, L_ab P=−2 ℓ_ab^c P, the last two terms contribute ½Σ S_ij²P+Σ C_a²P. Here ℓ_ij=Σ_a(x_ia ∂_ja−x_ja ∂_ia), and the analogous colour ℓ is defined the same way. These conventions follow directly for Yv and powers Y^n v from the matrix commutators and invariant seed. For general equivariant sections bind to the actual upstream finite rotation/gauge generator normalization before use. We therefore have
```
ℬP = −Σ_e [Y,Y_e] ∂_e P + ½Σ S²P + Σ C²P.
```
On P=Yv, ∂_e P=Y_e v. The first term is (632−720)P; the remaining terms contribute (128/2+8)P. Thus the literal operator gives **ℬ(Yv)=−16 Yv**.

This identity is independent of the left vector. For **any** polynomial/section P, including Φ and H₃, and a literal degree-one right section Q,
```
bG(P,Q)(x)=−16 gM(P,Q)(x).
```
In the frozen convention bG=2*frz_beta, so `frz_beta = −8 frz_mass` for these pairs. Every one of the 32 ordered beta records whose right section has degree one satisfies this identity as an exact polynomial comparison: 16 nonzero and 16 parity-zero. These are dependency eliminations, **not independent mass source proofs**. The 4 degree-one/degree-one ordered beta records would follow from existing L mass; another 4 from the new degree-one/three mass prediction after formalization. High-degree left mass (including Phi/H3) remains open. The radial multiplication variant ℬ(s^kYv)=−16 s^kYv also follows from `Bt_radial`.

## 4. Two optional further reductions: do not assume a cost improvement

For any differentiable P set J_P=Σ_e Y_e∂_e P. The product rule gives J_P=½(Δ(YP)−YΔP). Consequently
```
ℬP = J_(YP)−Y J_P−T P + ½Σ S²P+Σ C²P
   = ½[Δ(Y²P)−2YΔ(YP)+Y²ΔP] + (−720 I+Σ S²+(5/2)Σ C²)P.
```
The two expressions have identical content; neither needs the action of B separately. For full equivariant Schwartz trial ψ, integration by parts yields
```
∫ Re⟨ψ,ℬψ⟩ = ∫ [‖∇(Yψ)‖² − Re⟨∇ψ,∇(Y²ψ)⟩
                 + Re⟨ψ,(−720 I+Σ S²+(5/2)Σ C²)ψ⟩].
```
This would combine beta/t, but adds shifted kinetic and Casimir expressions. No new energy inequality or cost claim.

At Z=XG where G is symmetric and commutes with XᵀX, XZᵀ and XᵀZ are symmetric. The rotation and colour corrections in §3 vanish on contracting x_p z_q, so
```
Σ_e z_e B_e(X) = −[Y(X),Y(Z)].
```
This applies to all Gram-power tensor sites Z=X(XᵀX)^k. For the native directional Gram N(P,Q;Z)=Re⟨P,∂_Z Q⟩ (no derivative of the direction field is taken), ∂_Z Y=Y(Z) gives
```
Re⟨P,(Σ_e z_e B_e)Q⟩
 = N(P,Y²Q;Z)−2N(YP,YQ;Z)+N(Y²P,Q;Z).
```
This expresses t in terms of directional derivative pairings (nu) on Y-shifted vectors; the original fixed convention still needs its factor 1/2 and Gram contraction binding. It is not a free removal of t: closure under one/two shifts would add 8 new core labels (S7,S8; Phi3,Phi6,Phi7; H3 analogues) to the existing 12, so actual native costs must be compared. Prior degenerate-fixture and packing negative evidence stands. Do **not** start a shifted-contraction programme solely because of this identity.

## 5. Reach to higher-degree records

Ten sections (degrees 1,2,3,4,6 at both widths) have S-only rows. Every mass and one-sided y record between them is a scalar-invariant polynomial combination of moments m_j=Re⟨v,Y^jv⟩, because Y is self-adjoint. Odd j vanish on the invariant seed (spatial action can send X to −X using spare axes, or parity). The nontrivial required moments are m₂,m₄,m₆,m₈,m₁₀,m₁₂. The exact manifest count is:

| largest Y moment in section pair | mass records | y records |
|---|---:|---:|
| 2 | 3 | 0 |
| 4 | 7 | 4 |
| 6 | 7 | 8 |
| 8 | 7 | 8 |
| 10 | 4 | 4 |
| 12 | 3 | 0 |

Thus 31 non-parity-zero mass and 24 non-parity-zero y records reduce to just six invariant polynomial moment functions. m₂ is L, m₄ A+C with the native fourth anchor pending; the four higher moments are not determined by quartic argument alone. Even-degree invariants of degree six and higher have more independent terms, so a single Laplacian relation and rank-one value do not generally determine them. Mixed Phi/H3 families still need their own invariant input. This is a statement-level reduction, not a measured contraction saving: the older code already shared power chains. The Ward relations primarily remove low-degree or dependent records, not necessarily expensive high-degree fixtures. No higher-degree moment coefficient was inferred without sufficient identities.

## 6. Reproducibility and next work

Adjacent [script](checks/fixed52_casimir_ward.py) and [result](checks/fixed52_casimir_ward.json), run with Python 3.10+, NumPy and assertions enabled. Four input blobs pinned, including the literal source gamma. Integer arrays are bounded; all comparisons with frozen rational coefficients use Fraction. Two executions matched byte-for-byte. No adapted-representation or Fock-space contraction was run. Script SHA256 `25349455a9b39b68700a2cbdabd6ad8fedffe788516f3def0e4a4a1eff03fcf7`; output `5e0a28356c81b705ec5ddc81d04d13b3aa4072fad6d37b1a48a3d7e3fc87043d`.

```sh
python research/zero-modes-20261223/checks/fixed52_casimir_ward.py --root . > /tmp/ward.json
cmp /tmp/ward.json research/zero-modes-20261223/checks/fixed52_casimir_ward.json
```

Next bounded Lean task: formalize the CAR Lie identity and Casimir/double commutators, source-scale C/S generators, fourth packed anchor norm using the established block certificate, and degree-two plus cross-degree predictions. Then bind §3's 729-site coefficient identity and right-one beta as a dependency theorem. Link these actual `gM,gT,bG,yG` forms to the original O5 `rowPair` consumer, not just the alternative reduced trial. Stop at these targets, measure costs, and preserve any obstruction. The formula in §4 is a research lead, not a requirement. No full O5, no gate, no CI. Do not change qualification labels.

## Continuation — December 30

The requested native CAR/Casimir, fourth moment, 18 record identities, Ward and consumer bridge are now L; see [Assistant report](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md). The higher moments are now derived independently by exact [diagonal triangle compression](FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md) (A+C), with all 110 pure-S mass/y polynomial records reproduced. Next native task and limitations there; do not repeat the preceding pilot.
