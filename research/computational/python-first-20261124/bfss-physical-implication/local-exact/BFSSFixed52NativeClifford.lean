import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMOLL2G0OriginalPotentialBound
import BFSSFixed52ChargeIBPWeighted

/-! FIXED52 O3 (native Clifford data): the native charge satisfies the hypotheses of the
abstract charge integration-by-parts identities, for every `M : AlgebraData N`.

For a spin `a` and a coordinate `d = (i, A)` put `Tn a (i, A) = √2 Σ_b γ^i_{ab} θ_b^A` and
`B a x = potentialOperator M a x` (the literal native potential operator, MOL-L2G0).

* `kinetic_eq`: the native kinetic term `Σ_{i,A,b} (−i γ^i_{ab}) θ_b^A D_{(i,A)}` equals
  `(−i/√2) Σ_d Tn a d D_d`.
* `hT_native`: `A_de + A_ed = 32 δ_de` (CAR, `gamma_symmetric`, `gamma_clifford`).
* `hskew_native`: `Σ_α B_α† Tn_{α,d} = −Σ_α Tn_{α,d}† B_α`. It uses `trace_gamma3`: three gamma
  matrices have traceless product, since a fourth gamma anticommutes with it.
* `hBB_native`: `Σ_α B_α† B_α = 16 un`, with `un` the explicit scalar from the CAR.
* `hdiv_native`: with `Zn` defined from the divergence of the mixed term.
* `B_growth`: the potential operator field has temperate growth.

Hence `native_charge_ibp` and `native_charge_ibp_weighted`: for every Schwartz `ψ`, the literal
native charge `Σ_{i,A,b} (−i γ^i_{ab}) θ_b^A ∂_{(i,A)} ψ + potentialOperator ψ` satisfies the
audit's unit-weight and weighted identities with `u = un` and `Z = Zn`.

Not proved here: `un = invariantU` and `Zn = coreZ (originalTrialK)` for the paired data
(they need the su(2) structure constants), and the identification of these integrands with
`ordinaryChargeField` (a definitional unfolding in the BT closure). -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace FCP.BFSSFixed52NativeClifford

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52ChargeIBP MeasureTheory
open scoped SchwartzMap InnerProductSpace

variable {N : ℕ} (M : AlgebraData N)

local notation "Op" => Fermion N →L[ℂ] Fermion N

/-- Gamma entries as a plain real function (avoids `Matrix` application in rewrites). -/
def gam (i : SpaceIndex) (a b : SpinIndex) : ℝ := M.gamma i a b

/-- The native kinetic coefficient operator. -/
def Tn (a : SpinIndex) (d : SpaceIndex × ColorIndex N) : Op :=
  ((Real.sqrt 2 : ℝ) : ℂ) • ∑ b : SpinIndex, ((gam M d.1 a b : ℝ) : ℂ) • M.theta b d.2

theorem theta_adjoint (b : SpinIndex) (A : ColorIndex N) :
    ContinuousLinearMap.adjoint (M.theta b A) = M.theta b A :=
  (M.theta_selfAdjoint b A).adjoint_eq

theorem Tn_adjoint (a : SpinIndex) (d : SpaceIndex × ColorIndex N) :
    ContinuousLinearMap.adjoint (Tn M a d) = Tn M a d := by
  unfold Tn
  rw [LinearIsometryEquiv.map_smulₛₗ, map_sum]
  simp_rw [LinearIsometryEquiv.map_smulₛₗ, theta_adjoint, Complex.conj_ofReal]

theorem trace_gamma (i j : SpaceIndex) :
    (∑ a : SpinIndex, ∑ b : SpinIndex, M.gamma i a b * M.gamma j a b) = if i = j then 16 else 0 := by
  have hc := congrArg Matrix.trace (M.gamma_clifford i j)
  have hs : (M.gamma j).transpose = M.gamma j := M.gamma_symmetric j
  have h1 : Matrix.trace (M.gamma i * M.gamma j) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, M.gamma i a b * M.gamma j a b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := congrFun (congrFun hs a) b
    simp only [Matrix.transpose_apply] at this
    rw [this]
  rw [Matrix.trace_add, Matrix.trace_mul_comm (M.gamma j), ← two_mul, h1, Matrix.trace_smul,
    Matrix.trace_one] at hc
  split_ifs at hc with h
  · subst h
    norm_num at hc
    simp only [↓reduceIte]
    linarith
  · norm_num at hc
    simp only [h, ↓reduceIte]
    linarith

/-- `θ_b^A θ_c^B + θ_c^B θ_b^A` applied to a vector (the operator-level smul lemmas do not fire on
`Fermion N →L[ℂ] Fermion N` in this Mathlib, so the computation is done on vectors). -/
theorem car_apply (b c : SpinIndex) (A B : ColorIndex N) (w : Fermion N) :
    M.theta b A (M.theta c B w) + M.theta c B (M.theta b A w) = if b = c ∧ A = B then w else 0 := by
  have h := congrArg (fun X : Fermion N →L[ℂ] Fermion N => X w) (M.theta_CAR b c A B)
  split_ifs with hc
  · simpa [hc] using h
  · simpa [hc] using h

theorem Tn_apply (a : SpinIndex) (d : SpaceIndex × ColorIndex N) (w : Fermion N) :
    Tn M a d w = ((Real.sqrt 2 : ℝ) : ℂ) • ∑ b : SpinIndex, ((gam M d.1 a b : ℝ) : ℂ) • M.theta b d.2 w := by
  simp [Tn]

theorem Tn_Tn_apply (a : SpinIndex) (d e : SpaceIndex × ColorIndex N) (w : Fermion N) :
    Tn M a d (Tn M a e w) = (2 : ℂ) • ∑ b : SpinIndex, ∑ c : SpinIndex,
      ((gam M d.1 a b * gam M e.1 a c : ℝ) : ℂ) • M.theta b d.2 (M.theta c e.2 w) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Tn_apply, Tn_apply]
  simp_rw [map_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  push_cast
  linear_combination ((gam M d.1 a b : ℂ) * (gam M e.1 a c : ℂ)) * h2

/-- `A_de + A_ed = 32 δ_de` for the native data. -/
theorem hT_native (d e : SpaceIndex × ColorIndex N) :
    Aop (Tn M) d e + Aop (Tn M) e d = if d = e then (32 : ℂ) • 1 else 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hAv (d e : SpaceIndex × ColorIndex N) : Aop (Tn M) d e v = ∑ a : SpinIndex, Tn M a d (Tn M a e v) := by
    simp [Aop, Tn_adjoint]
  have hR : (if d = e then (32 : ℂ) • (1 : Fermion N →L[ℂ] Fermion N) else 0) v =
      if d = e then (32 : ℂ) • v else 0 := by
    split_ifs <;> simp
  have hswap (a : SpinIndex) : (∑ b : SpinIndex, ∑ c : SpinIndex,
      ((gam M e.1 a b * gam M d.1 a c : ℝ) : ℂ) • M.theta b e.2 (M.theta c d.2 v)) =
      ∑ b : SpinIndex, ∑ c : SpinIndex,
        ((gam M d.1 a b * gam M e.1 a c : ℝ) : ℂ) • M.theta c e.2 (M.theta b d.2 v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm (gam M e.1 a c)]
  rw [add_apply, hAv, hAv, hR, ← Finset.sum_add_distrib]
  simp_rw [Tn_Tn_apply, hswap, ← smul_add, ← Finset.sum_add_distrib, ← smul_add, car_apply]
  obtain ⟨i, A⟩ := d
  obtain ⟨j, B⟩ := e
  have hg := trace_gamma M i j
  by_cases hAB : A = B
  · subst hAB
    have hin (a b : SpinIndex) : (∑ c : SpinIndex, ((gam M i a b * gam M j a c : ℝ) : ℂ) •
        (if b = c then v else 0)) = ((gam M i a b * gam M j a b : ℝ) : ℂ) • v := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    simp only [Prod.mk.injEq, and_true]
    simp_rw [hin, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
    have hs : (∑ a : SpinIndex, ∑ b : SpinIndex, (2 : ℂ) * ((gam M i a b * gam M j a b : ℝ) : ℂ)) =
        ((2 * ∑ a : SpinIndex, ∑ b : SpinIndex, M.gamma i a b * M.gamma j a b : ℝ) : ℂ) := by
      push_cast
      simp [gam, Finset.mul_sum]
    rw [hs, hg]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      norm_num
    · simp [hij]
  · simp [hAB]

/-- The native kinetic charge term is `(−i/√2) Σ_d Tn a d (D d)`. -/
theorem kinetic_eq (a : SpinIndex) (D : SpaceIndex × ColorIndex N → Fermion N) :
    (∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
      (-Complex.I * (M.gamma i a b : ℂ)) • M.theta b A (D (i, A))) =
      (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) • ∑ d : SpaceIndex × ColorIndex N, Tn M a d (D d) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp_rw [Tn_apply, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [gam]
  field_simp

theorem gamma_sq (l : SpaceIndex) : M.gamma l * M.gamma l = 1 := by
  have h := M.gamma_clifford l l
  simp only [↓reduceIte] at h
  have h2 : (2 : ℝ) • (M.gamma l * M.gamma l) = (2 : ℝ) • (1 : GammaMatrix) := by
    rw [two_smul, two_smul, h, two_nsmul]
  exact smul_right_injective _ (two_ne_zero) h2

theorem gamma_anti {l m : SpaceIndex} (h : l ≠ m) : M.gamma l * M.gamma m = -(M.gamma m * M.gamma l) := by
  have hc := M.gamma_clifford l m
  simp only [h, ↓reduceIte, zero_smul] at hc
  exact eq_neg_of_add_eq_zero_left hc

/-- The trace of a product of three gamma matrices vanishes. -/
theorem trace_gamma3 (i j k : SpaceIndex) :
    Matrix.trace (M.gamma i * M.gamma j * M.gamma k) = 0 := by
  have hex : ∀ i j k : SpaceIndex, ∃ l : SpaceIndex, l ≠ i ∧ l ≠ j ∧ l ≠ k := by decide
  obtain ⟨l, hl⟩ := hex i j k
  obtain ⟨hi, hj, hk⟩ := hl
  set X := M.gamma i * M.gamma j * M.gamma k
  have hX : M.gamma l * X = -(X * M.gamma l) := by
    simp only [X]
    rw [← mul_assoc, ← mul_assoc, gamma_anti M hi, neg_mul, neg_mul, mul_assoc (M.gamma i),
      gamma_anti M hj, mul_neg, neg_mul, neg_neg, mul_assoc, mul_assoc, gamma_anti M hk]
    simp [mul_assoc]
  have h1 : Matrix.trace (M.gamma l * X * M.gamma l) = Matrix.trace X := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, gamma_sq, mul_one]
  have h2 : Matrix.trace (M.gamma l * X * M.gamma l) = -Matrix.trace X := by
    rw [hX, neg_mul, mul_assoc, gamma_sq, mul_one, Matrix.trace_neg]
  linarith

/-! ### The potential operator -/

/-- `gammaTwo` entries as a plain function. -/
def g2 (i j : SpaceIndex) (a b : SpinIndex) : ℝ := M.gammaTwo i j a b

/-- The real coefficient of `θ_b^A` in the potential operator. -/
def pc (a : SpinIndex) (i j : SpaceIndex) (A B C : ColorIndex N) (b : SpinIndex) (x : Boson N) : ℝ :=
  (1 / 2 : ℝ) * M.structureConstant A B C * g2 M i j a b * coordinate i B x * coordinate j C x

theorem B_apply (a : SpinIndex) (x : Boson N) (w : Fermion N) :
    FCP.BFSSMOLL2G0.potentialOperator M a x w =
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex N, ∑ B : ColorIndex N, ∑ C : ColorIndex N,
        ∑ b : SpinIndex, ((pc M a i j A B C b x : ℝ) : ℂ) • M.theta b A w := by
  rw [FCP.BFSSMOLL2G0.potentialOperator_apply]
  simp_rw [map_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ =>
      Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [pc, g2]
  push_cast
  ring

theorem B_adjoint (a : SpinIndex) (x : Boson N) :
    ContinuousLinearMap.adjoint (FCP.BFSSMOLL2G0.potentialOperator M a x) =
      FCP.BFSSMOLL2G0.potentialOperator M a x := by
  unfold FCP.BFSSMOLL2G0.potentialOperator
  simp_rw [map_sum, LinearIsometryEquiv.map_smulₛₗ, theta_adjoint, Complex.conj_ofReal]

/-- One anticommutator: `θ_b^A Tn + Tn θ_b^A = √2 γ^{i'}_{ab} [A = A']`. -/
theorem theta_Tn_apply (a b : SpinIndex) (A : ColorIndex N) (d : SpaceIndex × ColorIndex N)
    (w : Fermion N) :
    M.theta b A (Tn M a d w) + Tn M a d (M.theta b A w) =
      if A = d.2 then (((Real.sqrt 2 : ℝ) * gam M d.1 a b : ℝ) : ℂ) • w else 0 := by
  rw [Tn_apply, Tn_apply, map_smul, map_sum, ← smul_add]
  simp_rw [map_smul, ← Finset.sum_add_distrib, ← smul_add, car_apply]
  by_cases hA : A = d.2
  · simp only [hA, and_true, ↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, smul_smul]
      push_cast
      rfl
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · simp [hA]

/-- `Σ_{a,b} (γ_{ij})_{ab} (γ_k)_{ab} = 0`. -/
theorem trace_g2_gamma (i j k : SpaceIndex) :
    (∑ a : SpinIndex, ∑ b : SpinIndex, g2 M i j a b * gam M k a b) = 0 := by
  have hs : (M.gamma k).transpose = M.gamma k := M.gamma_symmetric k
  have h1 : (∑ a : SpinIndex, ∑ b : SpinIndex, g2 M i j a b * gam M k a b) =
      Matrix.trace (M.gammaTwo i j * M.gamma k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, g2, gam]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := congrFun (congrFun hs b) a
    simp only [Matrix.transpose_apply] at this
    rw [this]
  rw [h1, AlgebraData.gammaTwo, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub,
    trace_gamma3, trace_gamma3]
  simp

theorem anti_term (a : SpinIndex) (d : SpaceIndex × ColorIndex N) (x : Boson N) (w : Fermion N) :
    FCP.BFSSMOLL2G0.potentialOperator M a x (Tn M a d w) + Tn M a d (FCP.BFSSMOLL2G0.potentialOperator M a x w) =
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex N, ∑ B : ColorIndex N, ∑ C : ColorIndex N,
        ∑ b : SpinIndex, ((pc M a i j A B C b x * (if A = d.2 then Real.sqrt 2 * gam M d.1 a b else 0) : ℝ) : ℂ) • w := by
  rw [B_apply, B_apply]
  simp_rw [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, theta_Tn_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ =>
      Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [smul_smul]

/-- `Σ_α (B α)† Tn α d = −Σ_α (Tn α d)† B α` for the native potential. -/
theorem hskew_native (d : SpaceIndex × ColorIndex N) (x : Boson N) :
    ∑ α : SpinIndex, ContinuousLinearMap.adjoint (FCP.BFSSMOLL2G0.potentialOperator M α x) ∘L Tn M α d =
      -∑ α : SpinIndex, ContinuousLinearMap.adjoint (Tn M α d) ∘L FCP.BFSSMOLL2G0.potentialOperator M α x := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [B_adjoint, Tn_adjoint]
  rw [← sub_eq_zero]
  simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply, sub_neg_eq_add,
    ← Finset.sum_add_distrib, anti_term]
  -- move the spin sum inside
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun C _ => ?_
  simp_rw [← Finset.sum_smul]
  have hz : (∑ a : SpinIndex, ∑ b : SpinIndex,
      ((pc M a i j A B C b x * (if A = d.2 then Real.sqrt 2 * gam M d.1 a b else 0) : ℝ) : ℂ)) = 0 := by
    have hr : (∑ a : SpinIndex, ∑ b : SpinIndex,
        pc M a i j A B C b x * (if A = d.2 then Real.sqrt 2 * gam M d.1 a b else 0)) = 0 := by
      split_ifs
      · have := trace_g2_gamma M i j d.1
        simp only [pc]
        have e : ∀ a b : SpinIndex, (1 / 2 : ℝ) * M.structureConstant A B C * g2 M i j a b *
            coordinate i B x * coordinate j C x * (Real.sqrt 2 * gam M d.1 a b) =
            ((1 / 2 : ℝ) * M.structureConstant A B C * coordinate i B x * coordinate j C x *
              Real.sqrt 2) * (g2 M i j a b * gam M d.1 a b) := fun a b => by ring
        simp_rw [e, ← Finset.mul_sum, this, mul_zero]
      · simp
    exact_mod_cast hr
  rw [hz, zero_smul]

/-! ### `Σ_α B_α† B_α = 16 u` -/

/-- Index of a potential term: `(i, j, A, B, C, b)`. -/
abbrev Idx (N : ℕ) := SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N × ColorIndex N × SpinIndex

def cI (a : SpinIndex) (p : Idx N) (x : Boson N) : ℝ :=
  pc M a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 x

theorem B_idx (a : SpinIndex) (x : Boson N) (w : Fermion N) :
    FCP.BFSSMOLL2G0.potentialOperator M a x w =
      ∑ p : Idx N, ((cI M a p x : ℝ) : ℂ) • M.theta p.2.2.2.2.2 p.2.2.1 w := by
  rw [B_apply]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The potential `u` defined by the native potential operator. -/
def un (x : Boson N) : ℝ :=
  (1 / 32 : ℝ) * ∑ a : SpinIndex, ∑ p : Idx N, ∑ q : Idx N,
    (if p.2.2.2.2.2 = q.2.2.2.2.2 ∧ p.2.2.1 = q.2.2.1 then cI M a p x * cI M a q x else 0)

theorem hBB_native (x : Boson N) :
    ∑ α : SpinIndex, ContinuousLinearMap.adjoint (FCP.BFSSMOLL2G0.potentialOperator M α x) ∘L
      FCP.BFSSMOLL2G0.potentialOperator M α x = ((16 * un M x : ℝ) : ℂ) • 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [B_adjoint, sum_apply, ContinuousLinearMap.comp_apply]
  have hS (a : SpinIndex) : FCP.BFSSMOLL2G0.potentialOperator M a x
      (FCP.BFSSMOLL2G0.potentialOperator M a x w) =
      ((1 / 2 : ℝ) : ℂ) • ∑ p : Idx N, ∑ q : Idx N,
        ((if p.2.2.2.2.2 = q.2.2.2.2.2 ∧ p.2.2.1 = q.2.2.1 then cI M a p x * cI M a q x else 0 : ℝ) : ℂ) • w := by
    set S := FCP.BFSSMOLL2G0.potentialOperator M a x (FCP.BFSSMOLL2G0.potentialOperator M a x w) with hSdef
    have h1 : S = ∑ p : Idx N, ∑ q : Idx N, ((cI M a p x * cI M a q x : ℝ) : ℂ) •
        M.theta p.2.2.2.2.2 p.2.2.1 (M.theta q.2.2.2.2.2 q.2.2.1 w) := by
      rw [hSdef, B_idx, B_idx]
      simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      push_cast
      rfl
    have h2 : S = ∑ p : Idx N, ∑ q : Idx N, ((cI M a p x * cI M a q x : ℝ) : ℂ) •
        M.theta q.2.2.2.2.2 q.2.2.1 (M.theta p.2.2.2.2.2 p.2.2.1 w) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm (cI M a q x)]
    have h3 : S + S = ∑ p : Idx N, ∑ q : Idx N,
        ((if p.2.2.2.2.2 = q.2.2.2.2.2 ∧ p.2.2.1 = q.2.2.1 then cI M a p x * cI M a q x else 0 : ℝ) : ℂ) • w := by
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← smul_add, car_apply]
      split_ifs <;> simp
    have h4 : S = ((1 / 2 : ℝ) : ℂ) • (S + S) := by
      rw [← two_smul ℂ S, smul_smul]
      norm_num
    rw [h4, h3]
  simp_rw [hS]
  have hR : (((16 * un M x : ℝ) : ℂ) • (1 : Fermion N →L[ℂ] Fermion N)) w = ((16 * un M x : ℝ) : ℂ) • w := by
    simp
  rw [hR]
  simp_rw [← Finset.sum_smul, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [un]
  push_cast
  have key (Y : SpinIndex → ℂ) : (∑ a : SpinIndex, (1 / 2 : ℂ) * Y a) =
      16 * ((1 / 32 : ℂ) * ∑ a : SpinIndex, Y a) := by
    rw [← Finset.mul_sum]
    ring
  exact key _

/-- The native potential operator field has temperate growth (it is quadratic). -/
theorem B_growth (a : SpinIndex) : (FCP.BFSSMOLL2G0.potentialOperator M a).HasTemperateGrowth := by
  have hc (i : SpaceIndex) (B : ColorIndex N) :
      (fun x : Boson N => ((coordinate i B x : ℝ) : ℂ)).HasTemperateGrowth := by
    have hp : (fun x : Boson N => coordinate i B x).HasTemperateGrowth :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i, B) : Boson N →L[ℝ] ℝ).hasTemperateGrowth
    exact Complex.hasTemperateGrowth_ofReal.comp hp
  have hfun : FCP.BFSSMOLL2G0.potentialOperator M a = fun x =>
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex N, ∑ B : ColorIndex N, ∑ C : ColorIndex N,
        ∑ b : SpinIndex,
          (fun _ : Boson N => (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo i j a b : ℝ) : ℂ)) x •
            ((fun y : Boson N => ((coordinate i B y : ℝ) : ℂ)) x •
              ((fun y : Boson N => ((coordinate j C y : ℝ) : ℂ)) x •
                (fun _ : Boson N => M.theta b A) x)) := rfl
  rw [hfun]
  refine Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun j _ =>
    Function.HasTemperateGrowth.sum fun A _ => Function.HasTemperateGrowth.sum fun B _ =>
      Function.HasTemperateGrowth.sum fun C _ => Function.HasTemperateGrowth.sum fun b _ => ?_
  refine (Function.HasTemperateGrowth.const
    ((((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo i j a b : ℝ) : ℂ))).smul ?_
  refine (hc i B).smul ?_
  refine (hc j C).smul ?_
  exact Function.HasTemperateGrowth.const (M.theta b A)

/-! ### The divergence term and the native identities -/

/-- `Z` defined by the divergence of the native mixed term. -/
def Zn (x : Boson N) : Op :=
  (16 * Complex.I)⁻¹ • ∑ d : SpaceIndex × ColorIndex N, ∑ α : SpinIndex,
    ContinuousLinearMap.adjoint (Tn M α d) ∘L
      fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M α) x (ed d)

theorem hdiv_native (x : Boson N) :
    ∑ d : SpaceIndex × ColorIndex N, ∑ α : SpinIndex, ContinuousLinearMap.adjoint (Tn M α d) ∘L
      fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M α) x (ed d) = (16 * Complex.I) • Zn M x := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h : (16 * Complex.I) ≠ 0 := by simp
  simp only [Zn, smul_smul, mul_inv_cancel₀ h, one_smul]

set_option maxHeartbeats 2000000 in
/-- **Native charge identity (unit weight).** For a Schwartz `ψ`, the literal native charge
`Σ_{i,A,b} (−i γ^i_{ab}) θ_b^A ∂_{(i,A)} ψ + potentialOperator ψ` satisfies the H identity with
the native `u = un` and `Z = Zn`. -/
theorem native_charge_ibp (psi : 𝓢(Boson N, Fermion N)) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson N,
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
          (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (dpart (i, A) psi x)) +
          FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 =
      ∫ x : Boson N, ((1 / 2 : ℝ) * ∑ d : SpaceIndex × ColorIndex N, ‖dpart d psi x‖ ^ 2 +
        un M x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Zn M x (psi x)⟫_ℂ) := by
  have hint (α : SpinIndex) : (∫ x : Boson N,
      ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
        (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (dpart (i, A) psi x)) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2) =
      ∫ x : Boson N, ‖(-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
        ∑ d : SpaceIndex × ColorIndex N, Tn M α d (dpart d psi x) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun K => ‖K + FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2)
        (kinetic_eq M α (fun d => dpart d psi x)))
  rw [Finset.sum_congr rfl fun α _ => hint α]
  exact charge_ibp psi (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) (B_growth M) (un M) (Zn M)
    (hT_native M) (hBB_native M) (hskew_native M) (hdiv_native M)

set_option maxHeartbeats 2000000 in
/-- **Native charge identity (weighted).** -/
theorem native_charge_ibp_weighted (psi : 𝓢(Boson N, Fermion N)) {W : Boson N → ℝ}
    (hW : W.HasTemperateGrowth) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson N, W x *
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
          (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (dpart (i, A) psi x)) +
          FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 =
      (∫ x : Boson N, W x * ((1 / 2 : ℝ) * ∑ d : SpaceIndex × ColorIndex N, ‖dpart d psi x‖ ^ 2 +
        un M x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Zn M x (psi x)⟫_ℂ)) +
      (1 / 2 : ℝ) * ∑ d : SpaceIndex × ColorIndex N,
        (∫ x : Boson N, FCP.BFSSFixed52ChargeIBPWeighted.dW W d x * RCLike.re ⟪psi x, dpart d psi x⟫_ℂ) -
      (1 / 32 : ℝ) * ∑ d : SpaceIndex × ColorIndex N, ∑ e : SpaceIndex × ColorIndex N,
        (∫ x : Boson N, FCP.BFSSFixed52ChargeIBPWeighted.dW W d x *
          RCLike.re ⟪psi x, Aop (Tn M) d e (dpart e psi x)⟫_ℂ) -
      (1 / (16 * Real.sqrt 2) : ℝ) * ∑ d : SpaceIndex × ColorIndex N,
        (∫ x : Boson N, FCP.BFSSFixed52ChargeIBPWeighted.dW W d x *
          RCLike.re (Complex.I * ⟪psi x, Gd psi (Tn M) (B_growth M) d x⟫_ℂ)) := by
  have hint (α : SpinIndex) : (∫ x : Boson N, W x *
      ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
        (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (dpart (i, A) psi x)) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2) =
      ∫ x : Boson N, W x * ‖(-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
        ∑ d : SpaceIndex × ColorIndex N, Tn M α d (dpart d psi x) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun K => W x * ‖K + FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2)
        (kinetic_eq M α (fun d => dpart d psi x)))
  rw [Finset.sum_congr rfl fun α _ => hint α]
  exact FCP.BFSSFixed52ChargeIBPWeighted.charge_ibp_weighted psi (Tn M)
    (FCP.BFSSMOLL2G0.potentialOperator M) (B_growth M) (un M) (Zn M)
    (hT_native M) (hBB_native M) (hskew_native M) (hdiv_native M) hW

#print axioms hT_native
#print axioms hskew_native
#print axioms hBB_native
#print axioms native_charge_ibp
#print axioms native_charge_ibp_weighted

end FCP.BFSSFixed52NativeClifford
