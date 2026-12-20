import BFSSFixed52NativePotential

/-! FIXED52 O3 (native Yukawa).

* `dB_coord`: coordinate derivative of the native `potentialOperator`, for every `AlgebraData N`.
* `gamma_g2`: `Σ_α γ^k_{αc} γ2^{kj}_{αb} = [k ≠ j] γ^j_{cb}`.
* `div_formula`: the native divergence term `Σ_d Σ_α T_α^d (∂_d B_α) w` in closed form.
* `color_pair`, `Zn_paired`: for the paired `SU(2)` data, `Zn = coreZ (originalTrialK)` at the
  trial coordinates.

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace FCP.BFSSFixed52NativeYukawa

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52NativeClifford
open FCP.BFSSFixed52NativePotential FCP.BFSSFixed52ChargeIBP

variable {N : ℕ} (M : AlgebraData N)

theorem coord_hasFDerivAt (i : SpaceIndex) (B : ColorIndex N) (x : Boson N) :
    HasFDerivAt (fun y : Boson N => coordinate i B y)
      (EuclideanSpace.proj (𝕜 := ℝ) (i, B) : Boson N →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (i, B) : Boson N →L[ℝ] ℝ).hasFDerivAt

/-- Derivative of one coefficient `pc` in the direction `v`. -/
theorem pc_hasFDerivAt (a : SpinIndex) (i j : SpaceIndex) (A B C : ColorIndex N) (b : SpinIndex)
    (x : Boson N) :
    HasFDerivAt (fun y => pc M a i j A B C b y)
      (((1 / 2 : ℝ) * M.structureConstant A B C * g2 M i j a b) •
        (coordinate i B x • (EuclideanSpace.proj (𝕜 := ℝ) (j, C) : Boson N →L[ℝ] ℝ) +
          coordinate j C x • (EuclideanSpace.proj (𝕜 := ℝ) (i, B) : Boson N →L[ℝ] ℝ))) x := by
  have h := ((coord_hasFDerivAt i B x).mul (coord_hasFDerivAt j C x)).const_mul
    ((1 / 2 : ℝ) * M.structureConstant A B C * g2 M i j a b)
  convert h using 1
  · funext y
    simp only [pc, Pi.mul_apply]
    ring

theorem pc_fderiv_apply (a : SpinIndex) (i j : SpaceIndex) (A B C : ColorIndex N) (b : SpinIndex)
    (x v : Boson N) :
    fderiv ℝ (fun y => pc M a i j A B C b y) x v =
      (1 / 2 : ℝ) * M.structureConstant A B C * g2 M i j a b *
        (coordinate i B v * coordinate j C x + coordinate i B x * coordinate j C v) := by
  rw [(pc_hasFDerivAt M a i j A B C b x).fderiv]
  change (1 / 2 * M.structureConstant A B C * g2 M i j a b) *
    (coordinate i B x * coordinate j C v + coordinate j C x * coordinate i B v) = _
  ring

theorem B_differentiable (a : SpinIndex) (x : Boson N) :
    DifferentiableAt ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) x :=
  ((B_growth M a).1.differentiable (by simp)).differentiableAt

/-- Evaluate the derivative of the potential operator field on a vector. -/
theorem fderiv_B_apply (a : SpinIndex) (x v : Boson N) (w : Fermion N) :
    fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) x v w =
      fderiv ℝ (fun y => FCP.BFSSMOLL2G0.potentialOperator M a y w) x v := by
  have h := applyL.fderiv_of_bilinear (differentiableAt_const w) (B_differentiable M a x)
  change _ = fderiv ℝ (fun y => applyL w (FCP.BFSSMOLL2G0.potentialOperator M a y)) x v
  rw [h]
  simp

theorem dB_idx (a : SpinIndex) (x v : Boson N) (w : Fermion N) :
    fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) x v w =
      ∑ p : Idx N, ((fderiv ℝ (fun y => cI M a p y) x v : ℝ) : ℂ) • M.theta p.2.2.2.2.2 p.2.2.1 w := by
  rw [fderiv_B_apply]
  have hfun : (fun y => FCP.BFSSMOLL2G0.potentialOperator M a y w) =
      fun y => ∑ p : Idx N, ((cI M a p y : ℝ) : ℂ) • M.theta p.2.2.2.2.2 p.2.2.1 w := by
    funext y
    exact B_idx M a y w
  have hterm (p : Idx N) : HasFDerivAt (fun y => ((cI M a p y : ℝ) : ℂ) • M.theta p.2.2.2.2.2 p.2.2.1 w)
      ((Complex.ofRealCLM.comp (fderiv ℝ (fun y => cI M a p y) x)).smulRight
        (M.theta p.2.2.2.2.2 p.2.2.1 w)) x := by
    have hc : HasFDerivAt (fun y => cI M a p y) (fderiv ℝ (fun y => cI M a p y) x) x :=
      (pc_hasFDerivAt M a _ _ _ _ _ _ x).differentiableAt.hasFDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hc).smul_const _
  have hs := HasFDerivAt.sum (u := Finset.univ) fun p _ => hterm p
  rw [hfun]
  have hs' : HasFDerivAt (fun y => ∑ p : Idx N, ((cI M a p y : ℝ) : ℂ) • M.theta p.2.2.2.2.2 p.2.2.1 w)
      (∑ p : Idx N, (Complex.ofRealCLM.comp (fderiv ℝ (fun y => cI M a p y) x)).smulRight
        (M.theta p.2.2.2.2.2 p.2.2.1 w)) x := by
    convert hs using 1
    funext y
    simp
  rw [hs'.fderiv]
  simp

theorem coord_ed (i : SpaceIndex) (B : ColorIndex N) (k : SpaceIndex) (D : ColorIndex N) :
    coordinate i B (ed (k, D) : Boson N) = if i = k ∧ B = D then 1 else 0 := by
  simp [coordinate, ed]

theorem structureConstant_antisymm (A B C : ColorIndex N) :
    M.structureConstant A C B = -M.structureConstant A B C := by
  simp only [AlgebraData.structureConstant, AlgebraData.bracket]
  rw [← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.mul_neg, ← smul_neg, neg_sub]

theorem g2_antisymm (i j : SpaceIndex) (a b : SpinIndex) : g2 M j i a b = -g2 M i j a b := by
  simp only [g2, AlgebraData.gammaTwo]
  rw [show M.gamma j * M.gamma i - M.gamma i * M.gamma j = -(M.gamma i * M.gamma j - M.gamma j * M.gamma i) by
    abel, smul_neg]
  rfl

theorem dB_coord (a : SpinIndex) (k : SpaceIndex) (D : ColorIndex N) (x : Boson N) (w : Fermion N) :
    fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) x (ed (k, D)) w =
      ∑ j : SpaceIndex, ∑ A : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex,
        ((M.structureConstant A D C * g2 M k j a b * coordinate j C x : ℝ) : ℂ) • M.theta b A w := by
  rw [dB_idx]
  simp only [cI, pc_fderiv_apply, coord_ed, Fintype.sum_prod_type]
  simp only [mul_add, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, ite_and, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, mul_one]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [structureConstant_antisymm M A D C, g2_antisymm M k j a b, ← add_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.coe_smul]
  congr 1
  ring

theorem gamma_g2_mat (k j : SpaceIndex) :
    M.gamma k * M.gammaTwo k j = if k = j then 0 else M.gamma j := by
  by_cases h : k = j
  · subst h
    simp [AlgebraData.gammaTwo]
  · have hsq := gamma_sq M k
    have han := gamma_anti M (Ne.symm h)
    simp only [h, ↓reduceIte, AlgebraData.gammaTwo, Matrix.mul_smul, Matrix.mul_sub, ← mul_assoc, hsq,
      one_mul]
    rw [mul_assoc (M.gamma k), han, mul_neg, ← mul_assoc, hsq, one_mul, sub_neg_eq_add,
      ← two_smul ℝ (M.gamma j), smul_smul]
    norm_num

theorem gamma_g2 (k j : SpaceIndex) (c b : SpinIndex) :
    (∑ α : SpinIndex, gam M k α c * g2 M k j α b) = if k = j then 0 else gam M j c b := by
  have hm := congrFun (congrFun (gamma_g2_mat M k j) c) b
  have hs : ∀ α, gam M k α c = gam M k c α := fun α => by
    have := congrFun (congrFun (M.gamma_symmetric k) c) α
    simpa [gam, Matrix.transpose_apply] using this
  simp only [Matrix.mul_apply] at hm
  simp_rw [hs]
  simp only [gam, g2]
  rw [hm]
  split_ifs <;> rfl

/-- Reorder the eight sums of the divergence term. -/
theorem reorder8 (F : SpaceIndex → ColorIndex N → SpinIndex → SpinIndex → SpaceIndex → ColorIndex N →
    ColorIndex N → SpinIndex → Fermion N) :
    (∑ k : SpaceIndex, ∑ D : ColorIndex N, ∑ α : SpinIndex, ∑ c : SpinIndex, ∑ j : SpaceIndex,
      ∑ A : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex, F k D α c j A C b) =
    ∑ j : SpaceIndex, ∑ C : ColorIndex N, ∑ D : ColorIndex N, ∑ A : ColorIndex N, ∑ c : SpinIndex,
      ∑ b : SpinIndex, ∑ k : SpaceIndex, ∑ α : SpinIndex, F k D α c j A C b := by
  let e : (SpaceIndex × ColorIndex N × SpinIndex × SpinIndex × SpaceIndex × ColorIndex N × ColorIndex N ×
      SpinIndex) ≃ (SpaceIndex × ColorIndex N × ColorIndex N × ColorIndex N × SpinIndex × SpinIndex ×
      SpaceIndex × SpinIndex) :=
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2,
        p.1, p.2.2.1)
      invFun := fun q => (q.2.2.2.2.2.2.1, q.2.2.1, q.2.2.2.2.2.2.2, q.2.2.2.2.1, q.1, q.2.2.2.1, q.2.1,
        q.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hL : (∑ k : SpaceIndex, ∑ D : ColorIndex N, ∑ α : SpinIndex, ∑ c : SpinIndex, ∑ j : SpaceIndex,
      ∑ A : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex, F k D α c j A C b) =
      ∑ p : SpaceIndex × ColorIndex N × SpinIndex × SpinIndex × SpaceIndex × ColorIndex N × ColorIndex N ×
        SpinIndex, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hR : (∑ j : SpaceIndex, ∑ C : ColorIndex N, ∑ D : ColorIndex N, ∑ A : ColorIndex N, ∑ c : SpinIndex,
      ∑ b : SpinIndex, ∑ k : SpaceIndex, ∑ α : SpinIndex, F k D α c j A C b) =
      ∑ q : SpaceIndex × ColorIndex N × ColorIndex N × ColorIndex N × SpinIndex × SpinIndex × SpaceIndex ×
        SpinIndex, F q.2.2.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.2 q.2.2.2.2.1 q.1 q.2.2.2.1 q.2.1 q.2.2.2.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem sum_ne_eight (j : SpaceIndex) (g : ℝ) :
    (∑ k : SpaceIndex, if k = j then (0 : ℝ) else g) = 8 * g := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun k : SpaceIndex => ¬k = j).card = 8 := by
    rw [Finset.filter_ne' Finset.univ j, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  rw [this]
  norm_num

/-- The divergence term of the native charge, for any `AlgebraData N`. -/
theorem div_formula (x : Boson N) (w : Fermion N) :
    (∑ d : SpaceIndex × ColorIndex N, ∑ α : SpinIndex,
      Tn M α d (fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M α) x (ed d) w)) =
    ∑ j : SpaceIndex, ∑ C : ColorIndex N, ∑ D : ColorIndex N, ∑ A : ColorIndex N, ∑ c : SpinIndex,
      ∑ b : SpinIndex, ((8 * Real.sqrt 2 * M.structureConstant A D C * coordinate j C x * gam M j c b : ℝ) : ℂ) •
        M.theta c D (M.theta b A w) := by
  rw [Fintype.sum_prod_type]
  simp_rw [dB_coord, Tn_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [reorder8]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  have hk : ∀ k : SpaceIndex, (∑ α : SpinIndex, Real.sqrt 2 * (gam M k α c *
      (M.structureConstant A D C * g2 M k j α b * coordinate j C x))) =
      Real.sqrt 2 * M.structureConstant A D C * coordinate j C x *
        ∑ α : SpinIndex, gam M k α c * g2 M k j α b := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  have hr : (∑ k : SpaceIndex, ∑ α : SpinIndex, Real.sqrt 2 * (gam M k α c *
      (M.structureConstant A D C * g2 M k j α b * coordinate j C x))) =
      8 * Real.sqrt 2 * M.structureConstant A D C * coordinate j C x * gam M j c b := by
    simp_rw [hk, gamma_g2, mul_ite, mul_zero]
    rw [sum_ne_eight]
    ring
  exact_mod_cast hr

section Paired

/-- The paired native algebra data. -/
abbrev MP : AlgebraData 2 := FCP.BFSSSU2GaugeG1A.pairedAlgebraData

theorem sum_color3 {β : Type*} [AddCommMonoid β] (g : ColorIndex 2 → β) :
    (∑ A : ColorIndex 2, g A) = g (0 : Fin 3) + g (1 : Fin 3) + g (2 : Fin 3) :=
  Fin.sum_univ_three g

/-- Two different colors anticommute inside the symmetric `γ^j` contraction. -/
theorem anti_pair (j : SpaceIndex) (A D : ColorIndex 2) (hAD : A ≠ D) (w : Fermion 2) :
    (∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) • MP.theta c D (MP.theta b A w)) =
      -∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) • MP.theta c A (MP.theta b D w) := by
  have hs : ∀ c b, gam MP j c b = gam MP j b c := fun c b => by
    have := congrFun (congrFun (MP.gamma_symmetric j) c) b
    simpa [gam, Matrix.transpose_apply] using this.symm
  have hcar : ∀ c b, MP.theta c D (MP.theta b A w) = -MP.theta b A (MP.theta c D w) := fun c b => by
    have h := car_apply MP c b D A w
    have hn : ¬(c = b ∧ D = A) := fun h' => hAD h'.2.symm
    simp only [hn, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  simp_rw [hcar, smul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp_rw [hs]

theorem color_pair (j : SpaceIndex) (C : FCP.BFSSFixed52.TrialColor) (w : Fermion 2) :
    (∑ D : ColorIndex 2, ∑ A : ColorIndex 2, ∑ c : SpinIndex, ∑ b : SpinIndex,
      ((FCP.BFSSSU2.epsilon3 A D C * gam MP j c b : ℝ) : ℂ) • MP.theta c D (MP.theta b A w)) =
    (-2 : ℂ) • ∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) •
      MP.theta c (C + 1 : FCP.BFSSFixed52.TrialColor) (MP.theta b (C + 2 : FCP.BFSSFixed52.TrialColor) w) := by
  set T : ColorIndex 2 → ColorIndex 2 → Fermion 2 := fun A D =>
    ∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) • MP.theta c D (MP.theta b A w) with hT
  have hfac : ∀ D A, (∑ c : SpinIndex, ∑ b : SpinIndex,
      ((FCP.BFSSSU2.epsilon3 A D C * gam MP j c b : ℝ) : ℂ) • MP.theta c D (MP.theta b A w)) =
      ((FCP.BFSSSU2.epsilon3 A D C : ℝ) : ℂ) • T A D := by
    intro D A
    simp only [hT, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  simp_rw [hfac]
  have hgoal : (∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) •
      MP.theta c (C + 1 : FCP.BFSSFixed52.TrialColor) (MP.theta b (C + 2 : FCP.BFSSFixed52.TrialColor) w)) =
      T (C + 2 : FCP.BFSSFixed52.TrialColor) (C + 1 : FCP.BFSSFixed52.TrialColor) := rfl
  rw [hgoal]
  have hTa : ∀ A D : ColorIndex 2, A ≠ D → T A D = -T D A := fun A D h => anti_pair j A D h w
  fin_cases C
  all_goals
    simp only [sum_color3]
    simp [FCP.BFSSSU2.epsilon3]
  · rw [hTa (1 : Fin 3) (2 : Fin 3) (by decide), two_smul]
    abel
  · rw [hTa (2 : Fin 3) (0 : Fin 3) (by decide), two_smul]
    abel
  · rw [hTa (0 : Fin 3) (1 : Fin 3) (by decide), two_smul]
    abel

/-- The paired Yukawa contraction `S j C = Σ γ^j_{cb} θ_c^{C+1} θ_b^{C+2} w`. -/
def Sy (w : Fermion 2) (j : SpaceIndex) (C : FCP.BFSSFixed52.TrialColor) : Fermion 2 :=
  ∑ c : SpinIndex, ∑ b : SpinIndex, ((gam MP j c b : ℝ) : ℂ) •
    MP.theta c (C + 1 : FCP.BFSSFixed52.TrialColor) (MP.theta b (C + 2 : FCP.BFSSFixed52.TrialColor) w)

theorem Zn_paired_apply (x : Boson 2) (w : Fermion 2) :
    Zn MP x w = ∑ j : SpaceIndex, ∑ C : FCP.BFSSFixed52.TrialColor,
      (2 * Complex.I * ((x (j, C) : ℝ) : ℂ)) • Sy w j C := by
  simp only [Zn, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Tn_adjoint]
  rw [div_formula]
  have hcol : ∀ (j : SpaceIndex) (C : FCP.BFSSFixed52.TrialColor),
      (∑ D : ColorIndex 2, ∑ A : ColorIndex 2, ∑ c : SpinIndex, ∑ b : SpinIndex,
        ((8 * Real.sqrt 2 * MP.structureConstant A D C * coordinate j C x * gam MP j c b : ℝ) : ℂ) •
          MP.theta c D (MP.theta b A w)) =
      ((16 * x (j, C) : ℝ) : ℂ) • ((-2 : ℂ) • Sy w j C) := by
    intro j C
    rw [Sy, ← color_pair j C w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    rw [FCP.BFSSIBIG1BOriginalSignedCross.pairedColor_structureConstant]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [coordinate]
    push_cast
    have h2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, h2]; norm_num
    linear_combination (8 * (FCP.BFSSSU2.epsilon3 A D C : ℂ) * ((x (j, C) : ℝ) : ℂ) *
      ((gam MP j c b : ℝ) : ℂ)) * h2c
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [hcol, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, Complex.inv_I]
  push_cast
  ring

theorem smul_mul_smul_apply (r : ℝ) (P Q : Fermion 2 →L[ℂ] Fermion 2) (w : Fermion 2) :
    ((r • P) * (r • Q)) w = ((r * r : ℝ) : ℂ) • P (Q w) := by
  show (r • P) ((r • Q) w) = _
  simp only [smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul, Complex.coe_smul]

theorem coreZ_paired_apply (x : Boson 2) (w : Fermion 2) :
    FCP.BFSSFixed52.coreZ (FCP.BFSSFixed52.originalTrialK MP) (FCP.BFSSFixed52.trialCoordinates x) w =
      ∑ j : SpaceIndex, ∑ C : FCP.BFSSFixed52.TrialColor,
        (2 * Complex.I * ((x (j, C) : ℝ) : ℂ)) • Sy w j C := by
  simp only [FCP.BFSSFixed52.coreZ, sum_apply, FCP.BFSSFixed52.trialCoordinates]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun C _ => ?_
  simp only [FCP.BFSSFixed52.originalTrialK, smul_apply, sum_apply, smul_mul_smul_apply, Sy]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [h2, ← Complex.coe_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [gam]
  push_cast
  ring

/-- **Native Yukawa core.** For the paired `SU(2)` data, the operator `Zn` produced by the native
divergence term equals the Kotler polynomial core `coreZ (originalTrialK)` at the trial coordinates. -/
theorem Zn_paired (x : Boson 2) :
    Zn MP x = FCP.BFSSFixed52.coreZ (FCP.BFSSFixed52.originalTrialK MP) (FCP.BFSSFixed52.trialCoordinates x) :=
  ContinuousLinearMap.ext fun w => by rw [Zn_paired_apply, coreZ_paired_apply]

end Paired

#print axioms dB_coord
#print axioms gamma_g2
#print axioms div_formula
#print axioms color_pair
#print axioms Zn_paired

end FCP.BFSSFixed52NativeYukawa
