import BMNMassRows
set_option autoImplicit false
namespace FCP.BMNR1
noncomputable section
open scoped Matrix
open OAI.BFSSQuantum

def cubicRow (s : Fin 3) (i j k : Axis) : ℝ :=
  realDot (realBracketTwo i j (unitV s)) (realMass k (unitV s))

theorem cubic_skew {N : ℕ} (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (s : Fin 3) (i j k : Axis) : cubicRow s i j k = -cubicRow s j i k := by
  have h : M.gammaTwo i j = - M.gammaTwo j i := by
    rw [AlgebraData.gammaTwo, AlgebraData.gammaTwo, ← smul_neg, neg_sub]
  unfold cubicRow
  rw [← unit_gammaTwo_row M hG i j, ← unit_gammaTwo_row M hG j i, h]
  simp [Matrix.vecMul_neg, realDot]

def cyc (T : Axis → Axis → Axis → ℝ) (i j k : Axis) :=
  T i j k + T j k i + T k i j

def spike (i j k : Axis) : ℝ := if i = 0 ∧ j = 1 ∧ k = 2 then -6 else 0

def model (i j k : Axis) : ℝ := spike i j k - spike j i k

theorem all_cyclic {N : ℕ} (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (s : Fin 3) (i j k : Axis) : cyc (cubicRow s) i j k = cyc model i j k := by
  let F := fun a b c => cyc (cubicRow s) a b c - cyc model a b c
  have rot (a b c) : F a b c = F b c a := by unfold F cyc; ring
  have sw (a b c) : F a b c = -F b a c := by
    unfold F cyc model
    rw [cubic_skew M hG s a b c, cubic_skew M hG s b c a, cubic_skew M hG s c a b]
    ring
  have rep (a b) : F a a b = 0 := by linarith only [sw a a b]
  have ord (a b c : Axis) (hab : a < b) (hbc : b < c) : F a b c = 0 := by
    have z (x y w : Axis) (hx : ¬(x = 0 ∧ y = 1 ∧ w = 2)) : spike x y w = 0 :=
      ite_eq_right hx
    unfold F cyc model
    rw [cubic_skew M hG s c a b, ← sub_eq_add_neg,
      z b a c (by rintro ⟨rfl, rfl, rfl⟩; exact absurd hab (by decide)), z b c a (by rintro ⟨rfl, rfl, rfl⟩; exact absurd hab (by decide)), z c b a (by rintro ⟨rfl, rfl, rfl⟩; exact absurd hab (by decide)),
      z c a b (by rintro ⟨rfl, rfl, rfl⟩; exact absurd hbc (by decide)), z a c b (by rintro ⟨rfl, rfl, rfl⟩; exact absurd hbc (by decide))]
    simp only [sub_zero, add_zero, sub_self, cubicRow, unit_cyclic_sorted s a b c hab hbc, spike]
  apply sub_eq_zero.mp
  change F i j k = 0
  rcases lt_trichotomy i j with h|h|h
  · rcases lt_trichotomy j k with u|u|u
    · exact ord i j k h u
    · subst k; rw [rot, rep]
    · rcases lt_trichotomy i k with v|v|v
      · rw [sw, rot j i k, ord i k j v u, neg_zero]
      · subst k; rw [rot, rot j, rep]
      · rw [rot, rot j, ord k i j v h]
  · subst j; exact rep i k
  · rw [sw, neg_eq_zero]
    rcases lt_trichotomy i k with u|u|u
    · exact ord j i k h u
    · subst k; rw [rot, rep]
    · rcases lt_trichotomy j k with v|v|v
      · rw [sw, rot i j k, ord j k i v u, neg_zero]
      · subst k; rw [rot, rot i, rep]
      · rw [rot, rot i, ord k j i v h]

#print axioms cubic_skew
#print axioms all_cyclic
