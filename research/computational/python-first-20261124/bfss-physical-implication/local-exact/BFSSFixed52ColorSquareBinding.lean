import diagnostics.Fixed52ExchangeChunks.SeedKBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ColorSquareBinding
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52
open scoped BigOperators

open private colorSquare phiNumerator in phiOperator

abbrev Col := Fin 3
abbrev ColorMatrixR := Col → Col → ℝ

def ColumnOrthogonal (R : ColorMatrixR) : Prop :=
  ∀ a b : Col, (∑ d : Col, R d a * R d b) = if a = b then 1 else 0

def RowOrthogonal (R : ColorMatrixR) : Prop :=
  ∀ a b : Col, (∑ d : Col, R a d * R b d) = if a = b then 1 else 0

def RotatedCoordinates (R : ColorMatrixR) (x y : TrialCoordinates) : Prop :=
  ∀ i a, y i a = ∑ b : Col, R a b * x i b

variable {A : Type*} [Ring A] [Algebra ℝ A]

def mix (R : ColorMatrixR) (P : Col → A) (d : Col) : A :=
  ∑ a : Col, R a d • P a

def mixBoth (R : ColorMatrixR) (E : Col → Col → A) (d c : Col) : A :=
  mix R (fun b => mix R (fun a => E a b) d) c

def mixedK (R : ColorMatrixR) (K : TrialColor → SpaceIndex → A)
    (a : TrialColor) (i : SpaceIndex) : A :=
  mix R (fun b => K b i) a

private theorem row_recover (R : ColorMatrixR) (hR : ColumnOrthogonal R)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y)
    (i : SpaceIndex) (d : Col) :
    (∑ a : Col, R a d * y i a) = x i d := by
  change ∀ i a, y i a = ∑ b : Col, R a b * x i b at hxy
  change ∀ a b : Col, (∑ d : Col, R d a * R d b) = if a = b then 1 else 0 at hR
  simp only [hxy, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hR]
  simp

theorem mixed_pair_sum (R : ColorMatrixR) (hrow : RowOrthogonal R)
    (P Q : Col → A) :
    (∑ d : Col, mix R P d * mix R Q d) = ∑ a : Col, P a * Q a := by
  change ∀ a b : Col, (∑ d : Col, R a d * R b d) = if a = b then 1 else 0 at hrow
  calc
    _ = ∑ d : Col, ∑ a : Col, ∑ b : Col,
        (R a d * R b d) • (P a * Q b) := by
      apply Finset.sum_congr rfl
      intro d _
      unfold mix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul] <;>
        rw [mul_comm (R b d) (R a d)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hrow]
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]

theorem mixBoth_square_sum (R : ColorMatrixR) (hR : RowOrthogonal R)
    (E : Col → Col → A) :
    (∑ d : Col, ∑ c : Col, (mixBoth R E d c)^2) =
      ∑ d : Col, ∑ c : Col, (E d c)^2 := by
  simp only [pow_two, mixBoth]
  calc
    _ = ∑ d : Col, ∑ b : Col,
        mix R (fun a => E a b) d * mix R (fun a => E a b) d := by
      apply Finset.sum_congr rfl
      intro d _
      exact mixed_pair_sum R hR _ _
    _ = ∑ b : Col, ∑ d : Col,
        mix R (fun a => E a b) d * mix R (fun a => E a b) d := Finset.sum_comm
    _ = ∑ b : Col, ∑ a : Col, E a b * E a b := by
      apply Finset.sum_congr rfl
      intro b _
      exact mixed_pair_sum R hR _ _
    _ = _ := Finset.sum_comm

def antisym (E : Col → Col → A) (d c : Col) : A := E d c - E c d

private theorem mixBoth_transpose (R : ColorMatrixR) (E : Col → Col → A) (d c : Col) :
    mixBoth R (fun a b => E b a) d c = mixBoth R E c d := by
  simp only [mixBoth, mix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem antisym_mixBoth (R : ColorMatrixR) (E : Col → Col → A) (d c : Col) :
    antisym (mixBoth R E) d c = mixBoth R (antisym E) d c := by
  unfold antisym
  rw [← mixBoth_transpose R E d c]
  simp only [mixBoth, mix, smul_sub, Finset.sum_sub_distrib]

def strictSquare (E : Col → Col → A) : A :=
  ∑ d : Col, ∑ c ∈ Finset.Ioi d, (E d c)^2

theorem strictSquare_half_full (E : Col → Col → A)
    (hd : ∀ d, E d d = 0) (ha : ∀ d c, E c d = -E d c) :
    strictSquare E = (1 / 2 : ℝ) • (∑ d : Col, ∑ c : Col, (E d c)^2) := by
  have h0 : Finset.Ioi (0 : Col) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Col) = {2} := by decide
  have h2 : Finset.Ioi (2 : Col) = ∅ := by decide
  have hfull : (∑ d : Col, ∑ c : Col, (E d c)^2) =
      (2 : ℝ) • strictSquare E := by
    simp only [strictSquare, Fin.sum_univ_three, h0, h1, h2, hd,
      zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (by decide : (1 : Col) ∉ ({2} : Finset Col)),
      ha 0 1, ha 0 2, ha 1 2, neg_sq, zero_add, add_zero]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  rw [hfull, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem antisym_strictSquare_invariant (R : ColorMatrixR) (hR : RowOrthogonal R)
    (E : Col → Col → A) :
    strictSquare (antisym (mixBoth R E)) = strictSquare (antisym E) := by
  have diag (F : Col → Col → A) (d : Col) : antisym F d d = 0 := sub_self _
  have anti (F : Col → Col → A) (d c : Col) : antisym F c d = -antisym F d c := by
    simp only [antisym, neg_sub]
  rw [strictSquare_half_full _ (diag _) (anti _),
      strictSquare_half_full _ (diag _) (anti _)]
  simp only [antisym_mixBoth, mixBoth_square_sum R hR]

private theorem colorEntry_mixK (R : ColorMatrixR) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) (d c : Col) :
    colorEntry (mixedK R K) x d c = mix R (fun b => colorEntry K x d b) c := by
  simp only [colorEntry, mixedK, mix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private theorem colorEntry_recover (R : ColorMatrixR) (hR : ColumnOrthogonal R)
    (K : TrialColor → SpaceIndex → A) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) (d b : Col) :
    colorEntry K x d b = mix R (fun a => colorEntry K y a b) d := by
  simp only [colorEntry, mix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul, row_recover R hR hxy]

theorem colorEntry_mixBoth (R : ColorMatrixR) (hR : ColumnOrthogonal R)
    (K : TrialColor → SpaceIndex → A) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) (d c : Col) :
    colorEntry (mixedK R K) x d c = mixBoth R (colorEntry K y) d c := by
  rw [colorEntry_mixK]
  unfold mixBoth
  congr 1
  funext b
  exact colorEntry_recover R hR K hxy d b

theorem colorSquare_mixedK (R : ColorMatrixR) (hR : ColumnOrthogonal R) (hr : RowOrthogonal R)
    (K : TrialColor → SpaceIndex → A) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) :
    colorSquare (mixedK R K) x = colorSquare K y := by
  change strictSquare (antisym (colorEntry (mixedK R K) x)) =
    strictSquare (antisym (colorEntry K y))
  have h : colorEntry (mixedK R K) x = mixBoth R (colorEntry K y) :=
    funext (fun d => funext (colorEntry_mixBoth R hR K hxy d))
  rw [h]
  exact antisym_strictSquare_invariant R hr _

theorem coreZ_mixedK (R : ColorMatrixR) (K : TrialColor → SpaceIndex → A)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y) :
    coreZ (mixedK R K) x = coreZ K y := by
  change ∀ i a, y i a = ∑ b : Col, R a b * x i b at hxy
  simp only [coreZ, mixedK, mix, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ a : Col, ∑ b : Col, ∑ i : SpaceIndex,
        (x i a * R b a) • K b i := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ b : Col, ∑ a : Col, ∑ i : SpaceIndex,
        (x i a * R b a) • K b i := Finset.sum_comm
    _ = ∑ b : Col, ∑ i : SpaceIndex, ∑ a : Col,
        (R b a * x i a) • K b i := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_comm]
    _ = _ := by
      simp only [← Finset.sum_smul, ← hxy]

theorem lowFamilies_mixedK (R : ColorMatrixR) (hR : ColumnOrthogonal R) (hr : RowOrthogonal R)
    (K : TrialColor → SpaceIndex → A) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) (hs : invariantS x = invariantS y) (p : ℕ) :
    familyOperator (mixedK R K) .S p x = familyOperator K .S p y ∧
      familyOperator (mixedK R K) .Phi p x = familyOperator K .Phi p y := by
  have hz := coreZ_mixedK R K hxy
  have hb := colorSquare_mixedK R hR hr K hxy
  constructor <;> simp only [familyOperator, coreY, phiOperator, phiNumerator, hz, hb, hs]

#print axioms mixed_pair_sum
#print axioms mixBoth_square_sum
#print axioms antisym_mixBoth
#print axioms strictSquare_half_full
#print axioms antisym_strictSquare_invariant
#print axioms colorEntry_mixBoth
#print axioms colorSquare_mixedK
#print axioms coreZ_mixedK
#print axioms lowFamilies_mixedK

end
end FCP.BFSSFixed52ColorSquareBinding
