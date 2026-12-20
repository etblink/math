import BFSSFixed52NativePotential

/-! FIXED52 O3 (native Yukawa): the derivative of the native potential operator. -/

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

end FCP.BFSSFixed52NativeYukawa
