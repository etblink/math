import BFSSFixed52NativeClifford
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG1BOriginalSignedCross
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores

/-! FIXED52 O3 (native potential): the native `u` is the trial invariant `u`.

`BFSSFixed52NativeClifford` proves the charge identities with the explicit scalar `un` defined by
`Σ_α B_α† B_α = 16 un`. Here:

* `trace_gamma4`: `tr(γ^i γ^j γ^k γ^l) = 16 (δ_ij δ_kl − δ_ik δ_jl + δ_il δ_jk)` (Clifford +
  cyclicity), hence `g2_g2`: `Σ_{a,b} (γ_{ij})_{ab} (γ_{kl})_{ab} = 16 (δ_ik δ_jl − δ_il δ_jk)`;
* for any `AlgebraData N`, `un x = ¼ Σ_{i,j} Σ_A (Σ_{B,C} f_ABC x_{iB} x_{jC})²`;
* for `pairedAlgebraData` (`f = √2 ε`, IBI-G1B): `un x = invariantU (trialCoordinates x)`. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace FCP.BFSSFixed52NativePotential

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52NativeClifford

variable {N : ℕ} (M : AlgebraData N)

def cδ (a b : SpaceIndex) : ℝ := if a = b then 2 else 0

theorem gamma_swap (a b : SpaceIndex) : M.gamma a * M.gamma b = cδ a b • (1 : GammaMatrix) - M.gamma b * M.gamma a := by
  have h := M.gamma_clifford a b
  rw [eq_sub_iff_add_eq, h, cδ]
  split_ifs
  · rw [two_nsmul, two_smul]
  · simp

theorem trace_gamma2 (a b : SpaceIndex) :
    Matrix.trace (M.gamma a * M.gamma b) = if a = b then 16 else 0 := by
  have h := congrArg Matrix.trace (gamma_swap M a b)
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_mul_comm (M.gamma b)] at h
  simp only [Fintype.card_fin, smul_eq_mul, cδ] at h
  norm_num at h
  split_ifs at h ⊢ <;> linarith

theorem trace_gamma4 (i j k l : SpaceIndex) :
    Matrix.trace (M.gamma i * M.gamma j * M.gamma k * M.gamma l) =
      (if i = j then 1 else 0) * (if k = l then 16 else 0) -
        (if i = k then 1 else 0) * (if j = l then 16 else 0) +
        (if i = l then 1 else 0) * (if j = k then 16 else 0) := by
  set T := Matrix.trace (M.gamma i * M.gamma j * M.gamma k * M.gamma l)
  have e1 : T = cδ k l * Matrix.trace (M.gamma i * M.gamma j) -
      Matrix.trace (M.gamma i * M.gamma j * M.gamma l * M.gamma k) := by
    simp only [T]
    rw [mul_assoc (M.gamma i * M.gamma j), gamma_swap M k l, Matrix.mul_sub, Matrix.mul_smul,
      mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, mul_assoc (M.gamma i * M.gamma j)]
  have e2 : Matrix.trace (M.gamma i * M.gamma j * M.gamma l * M.gamma k) =
      cδ j l * Matrix.trace (M.gamma i * M.gamma k) -
        Matrix.trace (M.gamma i * M.gamma l * M.gamma j * M.gamma k) := by
    rw [mul_assoc (M.gamma i), gamma_swap M j l, Matrix.mul_sub, Matrix.mul_smul, mul_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc]
  have e3 : Matrix.trace (M.gamma i * M.gamma l * M.gamma j * M.gamma k) =
      cδ i l * Matrix.trace (M.gamma j * M.gamma k) - T := by
    rw [gamma_swap M i l, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [T]
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [e2, e3] at e1
  rw [trace_gamma2, trace_gamma2, trace_gamma2] at e1
  simp only [cδ] at e1
  split_ifs at e1 ⊢ <;> linarith

/-- `Σ_{a,b} (γ_{ij})_{ab} (γ_{kl})_{ab} = 16 (δ_ik δ_jl − δ_il δ_jk)`. -/
theorem g2_g2 (i j k l : SpaceIndex) :
    (∑ a : SpinIndex, ∑ b : SpinIndex, g2 M i j a b * g2 M k l a b) =
      (if i = k then 1 else 0) * (if j = l then 16 else 0) -
        (if i = l then 1 else 0) * (if j = k then 16 else 0) := by
  have hT : (M.gammaTwo k l).transpose = -M.gammaTwo k l := by
    simp only [AlgebraData.gammaTwo, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      (M.gamma_symmetric k).eq, (M.gamma_symmetric l).eq]
    rw [← smul_neg, neg_sub]
  have h1 : (∑ a : SpinIndex, ∑ b : SpinIndex, g2 M i j a b * g2 M k l a b) =
      -Matrix.trace (M.gammaTwo i j * M.gammaTwo k l) := by
    rw [← Matrix.trace_neg, ← Matrix.mul_neg, ← hT]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, g2]
  have h2 : Matrix.trace (M.gammaTwo i j * M.gammaTwo k l) = (1 / 2) * ((1 / 2) *
      (Matrix.trace (M.gamma i * M.gamma j * M.gamma k * M.gamma l) -
        Matrix.trace (M.gamma i * M.gamma j * M.gamma l * M.gamma k) -
        (Matrix.trace (M.gamma j * M.gamma i * M.gamma k * M.gamma l) -
          Matrix.trace (M.gamma j * M.gamma i * M.gamma l * M.gamma k)))) := by
    rw [AlgebraData.gammaTwo, AlgebraData.gammaTwo, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, smul_eq_mul, smul_eq_mul]
    simp only [← mul_assoc]
  rw [h1, h2, trace_gamma4, trace_gamma4, trace_gamma4, trace_gamma4]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hik, hjl, hil, hjk, hij, hkl, eq_comm] <;>
    norm_num

/-- Regroup a potential index as `((A, b), (i, j, B, C))`. -/
def eIdx : Idx N ≃ (ColorIndex N × SpinIndex) × (SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N) where
  toFun p := ((p.2.2.1, p.2.2.2.2.2), (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1))
  invFun r := (r.2.1, r.2.2.1, r.1.1, r.2.2.2.1, r.2.2.2.2, r.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coefficient of `θ_b^A` in `B_a`: `Σ_{i,j,B,C} pc`. -/
def cK (a : SpinIndex) (A : ColorIndex N) (b : SpinIndex) (x : Boson N) : ℝ :=
  ∑ r : SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N, pc M a r.1 r.2.1 A r.2.2.1 r.2.2.2 b x

theorem un_grouped (x : Boson N) :
    un M x = (1 / 32 : ℝ) * ∑ a : SpinIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex, (cK M a A b x) ^ 2 := by
  unfold un
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp (F : Idx N → ℝ) : (∑ p : Idx N, F p) =
      ∑ Ab : ColorIndex N × SpinIndex, ∑ r : SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N,
        F ((eIdx (N := N)).symm (Ab, r)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (eIdx (N := N)) F _ (fun p => by simp)).trans rfl
  rw [hp]
  simp_rw [hp]
  set F : ColorIndex N × SpinIndex → SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N → ℝ :=
    fun Ab r => cI M a ((eIdx (N := N)).symm (Ab, r)) x with hF
  have hinner (Ab : ColorIndex N × SpinIndex) (r : SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N) :
      (∑ Ab' : ColorIndex N × SpinIndex, ∑ r' : SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N,
        (if ((eIdx (N := N)).symm (Ab, r)).2.2.2.2.2 = ((eIdx (N := N)).symm (Ab', r')).2.2.2.2.2 ∧
            ((eIdx (N := N)).symm (Ab, r)).2.2.1 = ((eIdx (N := N)).symm (Ab', r')).2.2.1
          then cI M a ((eIdx (N := N)).symm (Ab, r)) x * cI M a ((eIdx (N := N)).symm (Ab', r')) x
          else 0)) = F Ab r * ∑ r' : SpaceIndex × SpaceIndex × ColorIndex N × ColorIndex N, F Ab r' := by
    rw [Fintype.sum_eq_single Ab]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      have hcond : ((eIdx (N := N)).symm (Ab, r)).2.2.2.2.2 = ((eIdx (N := N)).symm (Ab, r')).2.2.2.2.2 ∧
          ((eIdx (N := N)).symm (Ab, r)).2.2.1 = ((eIdx (N := N)).symm (Ab, r')).2.2.1 := ⟨rfl, rfl⟩
      simp only [hcond, and_self, ↓reduceIte, hF]
    · intro Ab' hne
      refine Finset.sum_eq_zero fun r' _ => ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd (show Ab' = Ab from Prod.ext h.2.symm h.1.symm) hne
  simp_rw [hinner, ← Finset.sum_mul, ← sq]
  rw [Fintype.sum_prod_type]
  rfl

/-- `S_A(i, j) = Σ_{B,C} f_ABC x_{iB} x_{jC}`. -/
def Sc (A : ColorIndex N) (i j : SpaceIndex) (x : Boson N) : ℝ :=
  ∑ B : ColorIndex N, ∑ C : ColorIndex N, M.structureConstant A B C * coordinate i B x * coordinate j C x

theorem cK_eq (a : SpinIndex) (A : ColorIndex N) (b : SpinIndex) (x : Boson N) :
    cK M a A b x = (1 / 2 : ℝ) * ∑ i : SpaceIndex, ∑ j : SpaceIndex, g2 M i j a b * Sc M A i j x := by
  simp only [cK, Fintype.sum_prod_type, Sc, Finset.mul_sum, pc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun B _ => Finset.sum_congr rfl fun C _ => ?_
  ring

theorem sq_double {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) :
    (∑ i, ∑ j, X i j) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, X i j * X k l := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

theorem push_in4 {β ι : Type*} [Fintype β] [Fintype ι] (F : β → ι → ι → ι → ι → ℝ) :
    (∑ b, ∑ i, ∑ j, ∑ k, ∑ l, F b i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, ∑ b, F b i j k l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem sumsq_cK (A : ColorIndex N) (x : Boson N) :
    (∑ a : SpinIndex, ∑ b : SpinIndex, (cK M a A b x) ^ 2) =
      4 * ((∑ i : SpaceIndex, ∑ j : SpaceIndex, Sc M A i j x * Sc M A i j x) -
        ∑ i : SpaceIndex, ∑ j : SpaceIndex, Sc M A i j x * Sc M A j i x) := by
  have hsq (a b : SpinIndex) : (cK M a A b x) ^ 2 = (1 / 4 : ℝ) *
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex, ∑ l : SpaceIndex,
        (g2 M i j a b * g2 M k l a b) * (Sc M A i j x * Sc M A k l x) := by
    rw [cK_eq, mul_pow, sq_double]
    norm_num
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hsq, ← Finset.mul_sum]
  have hmove : (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      ∑ l : SpaceIndex, (g2 M i j a b * g2 M k l a b) * (Sc M A i j x * Sc M A k l x)) =
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex, ∑ l : SpaceIndex,
        (∑ a : SpinIndex, ∑ b : SpinIndex, g2 M i j a b * g2 M k l a b) * (Sc M A i j x * Sc M A k l x) := by
    simp_rw [push_in4 (fun b i j k l => (g2 M i j _ b * g2 M k l _ b) * (Sc M A i j x * Sc M A k l x))]
    rw [push_in4]
    simp_rw [Finset.sum_mul]
  rw [hmove]
  simp_rw [g2_g2]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq]
  simp only [← Finset.mul_sum]
  ring

theorem un_general (x : Boson N) :
    un M x = (1 / 8 : ℝ) * ∑ A : ColorIndex N, ((∑ i : SpaceIndex, ∑ j : SpaceIndex, Sc M A i j x * Sc M A i j x) -
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, Sc M A i j x * Sc M A j i x) := by
  rw [un_grouped]
  have h : (∑ a : SpinIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex, (cK M a A b x) ^ 2) =
      ∑ A : ColorIndex N, ∑ a : SpinIndex, ∑ b : SpinIndex, (cK M a A b x) ^ 2 := Finset.sum_comm
  rw [h]
  simp_rw [sumsq_cK, ← Finset.mul_sum]
  ring

/-! ### The paired SU(2) data -/

theorem sum_color (f : ColorIndex 2 → ℝ) :
    (∑ A : ColorIndex 2, f A) = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

theorem Sc_paired (A : ColorIndex 2) (i j : SpaceIndex) (x : Boson 2) :
    Sc FCP.BFSSSU2GaugeG1A.pairedAlgebraData A i j x =
      Real.sqrt 2 * ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
        FCP.BFSSSU2.epsilon3 A B C * coordinate i B x * coordinate j C x := by
  simp only [Sc, FCP.BFSSIBIG1BOriginalSignedCross.pairedColor_structureConstant, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
  ring

theorem cross_antisym (A : ColorIndex 2) (i j : SpaceIndex) (x : Boson 2) :
    (∑ B : ColorIndex 2, ∑ C : ColorIndex 2, FCP.BFSSSU2.epsilon3 A B C * coordinate j B x * coordinate i C x) =
      -∑ B : ColorIndex 2, ∑ C : ColorIndex 2, FCP.BFSSSU2.epsilon3 A B C * coordinate i B x * coordinate j C x := by
  have hA : ∀ A' : Fin 3, A' = 0 ∨ A' = 1 ∨ A' = 2 := by decide
  rcases hA A with h | h | h <;> subst h <;> simp [sum_color, FCP.BFSSSU2.epsilon3] <;> ring

theorem lagrange (i j : SpaceIndex) (x : Boson 2) :
    (∑ A : ColorIndex 2, (∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
      FCP.BFSSSU2.epsilon3 A B C * coordinate i B x * coordinate j C x) ^ 2) =
      (∑ a : ColorIndex 2, coordinate i a x ^ 2) * (∑ b : ColorIndex 2, coordinate j b x ^ 2) -
        (∑ a : ColorIndex 2, coordinate i a x * coordinate j a x) ^ 2 := by
  simp [sum_color, FCP.BFSSSU2.epsilon3]
  ring

theorem swap22 {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
  have h1 : (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : (∑ i, ∑ a, ∑ j, ∑ b, F i j a b) = ∑ a, ∑ i, ∑ j, ∑ b, F i j a b := Finset.sum_comm
  have h3 : (∑ a, ∑ i, ∑ j, ∑ b, F i j a b) = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h4 : (∑ a, ∑ i, ∑ b, ∑ j, F i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, h2, h3, h4]

/-- The Gram entries of a boson configuration. -/
def Gr (x : Boson 2) (a b : ColorIndex 2) : ℝ := ∑ i : SpaceIndex, coordinate i a x * coordinate i b x

theorem un_paired_gram (x : Boson 2) :
    un FCP.BFSSSU2GaugeG1A.pairedAlgebraData x =
      (1 / 2 : ℝ) * ∑ a : ColorIndex 2, ∑ b : ColorIndex 2, (Gr x a a * Gr x b b - Gr x a b * Gr x a b) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [un_general]
  simp_rw [Sc_paired]
  -- write the cross components as `cr`
  set cr : ColorIndex 2 → SpaceIndex → SpaceIndex → ℝ := fun A i j =>
    ∑ B : ColorIndex 2, ∑ C : ColorIndex 2, FCP.BFSSSU2.epsilon3 A B C * coordinate i B x * coordinate j C x
    with hcr
  have hstep : (∑ A : ColorIndex 2, ((∑ i : SpaceIndex, ∑ j : SpaceIndex,
      Real.sqrt 2 * cr A i j * (Real.sqrt 2 * cr A i j)) -
      ∑ i : SpaceIndex, ∑ j : SpaceIndex, Real.sqrt 2 * cr A i j * (Real.sqrt 2 * cr A j i))) =
      4 * ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex 2, cr A i j ^ 2 := by
    rw [Finset.mul_sum]
    rw [show (∑ A : ColorIndex 2, ((∑ i : SpaceIndex, ∑ j : SpaceIndex,
        Real.sqrt 2 * cr A i j * (Real.sqrt 2 * cr A i j)) -
        ∑ i : SpaceIndex, ∑ j : SpaceIndex, Real.sqrt 2 * cr A i j * (Real.sqrt 2 * cr A j i))) =
        ∑ A : ColorIndex 2, ∑ i : SpaceIndex, ∑ j : SpaceIndex, 4 * cr A i j ^ 2 by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show cr A j i = -cr A i j from cross_antisym A i j x]
      linear_combination (2 * cr A i j ^ 2) * h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hstep]
  simp_rw [hcr, lagrange]
  -- expand products of color sums
  have hpt (i j : SpaceIndex) : (∑ a : ColorIndex 2, coordinate i a x ^ 2) * (∑ b : ColorIndex 2, coordinate j b x ^ 2) -
      (∑ a : ColorIndex 2, coordinate i a x * coordinate j a x) ^ 2 =
      ∑ a : ColorIndex 2, ∑ b : ColorIndex 2, (coordinate i a x ^ 2 * coordinate j b x ^ 2 -
        coordinate i a x * coordinate j a x * (coordinate i b x * coordinate j b x)) := by
    rw [Finset.sum_mul_sum, sq (∑ a : ColorIndex 2, _), Finset.sum_mul_sum]
    simp only [← Finset.sum_sub_distrib]
  simp_rw [hpt]
  have hswap : (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ a : ColorIndex 2, ∑ b : ColorIndex 2,
      (coordinate i a x ^ 2 * coordinate j b x ^ 2 -
        coordinate i a x * coordinate j a x * (coordinate i b x * coordinate j b x))) =
      ∑ a : ColorIndex 2, ∑ b : ColorIndex 2, (Gr x a a * Gr x b b - Gr x a b * Gr x a b) := by
    have e1 : ∀ a b : ColorIndex 2, Gr x a a * Gr x b b - Gr x a b * Gr x a b =
        ∑ i : SpaceIndex, ∑ j : SpaceIndex, (coordinate i a x ^ 2 * coordinate j b x ^ 2 -
          coordinate i a x * coordinate j a x * (coordinate i b x * coordinate j b x)) := by
      intro a b
      simp only [Gr, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e1]
    exact swap22 _
  rw [hswap]
  ring

/-- **The native `u` is the trial invariant `u`** for the paired SU(2) data. -/
theorem un_paired (x : Boson 2) :
    un FCP.BFSSSU2GaugeG1A.pairedAlgebraData x =
      FCP.BFSSFixed52.invariantU (FCP.BFSSFixed52.trialCoordinates x) := by
  have hU : FCP.BFSSFixed52.invariantU (FCP.BFSSFixed52.trialCoordinates x) =
      ∑ a : Fin 3, ∑ b ∈ Finset.Ioi a, (Gr x a a * Gr x b b - Gr x a b ^ 2) := rfl
  have h0 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (0 : Fin 3), f b = f 1 + f 2 := by
    rw [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h1 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (1 : Fin 3), f b = f 2 := by
    rw [show Finset.Ioi (1 : Fin 3) = {2} by decide, Finset.sum_singleton]
  have h2 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (2 : Fin 3), f b = 0 := by
    rw [show Finset.Ioi (2 : Fin 3) = ∅ by decide, Finset.sum_empty]
  have hs (a b : ColorIndex 2) : Gr x b a = Gr x a b := by
    simp only [Gr]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [un_paired_gram, hU, Fin.sum_univ_three, h0, h1, h2]
  simp only [sum_color]
  rw [hs (1 : Fin 3) (0 : Fin 3), hs (2 : Fin 3) (0 : Fin 3), hs (2 : Fin 3) (1 : Fin 3)]
  ring

#print axioms trace_gamma4
#print axioms g2_g2
#print axioms un_general
#print axioms un_paired

end FCP.BFSSFixed52NativePotential
