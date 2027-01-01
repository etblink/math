import BMNOddRemainder

/-! At the lower bound the high-weight mass and selected auxiliary
residual vanish, term by term. Strict positivity of m is required. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators

theorem saturation (m S : ℝ) (s e r : ℤ → ℝ)
    (hm : 0 < m) (hs : ∀ n, 0 ≤ s n) (he : ∀ n, 0 ≤ e n)
    (hr : ∀ n, 0 ≤ r n) (hparseval : HasSum s S)
    (hfinite : ∀ F : Finset ℤ, ∑ n ∈ F, e n ≤ 2*m*S)
    (hcomponent : ∀ n, e n = 4*m*|weight n| * s n + r n) :
    (∀ n, ¬(n = 0 ∨ n = -1) → s n = 0) ∧ ∀ n, r n = 0 := by
  obtain ⟨hhigh, hres, hb⟩ := sum_remainder m S s e r hm.le hs he hr hparseval (2*m*S) hfinite hcomponent
  have hh0 : 0 ≤ ∑' n, highPart n (s n) := tsum_nonneg (fun n => highPart_nonneg n (hs n))
  have hr0 : 0 ≤ ∑' n, r n := tsum_nonneg hr
  have hh : (∑' n, highPart n (s n)) = 0 := by
    by_contra hn
    have hp : 0 < 4*m*(∑' n, highPart n (s n)) :=
      mul_pos (mul_pos (by norm_num) hm) (lt_of_le_of_ne hh0 (Ne.symm hn))
    linarith only [hp, hr0, hb]
  have hz : (∑' n, r n) = 0 := by rw [hh, mul_zero, add_zero] at hb; linarith only [hb, hr0]
  constructor
  · intro n hn
    have h := hhigh.le_tsum n (fun j _ => highPart_nonneg j (hs j))
    rw [hh, highPart, ite_eq_right hn] at h
    exact le_antisymm h (hs n)
  · intro n
    have h := hres.le_tsum n (fun j _ => hr j)
    rw [hz] at h
    exact le_antisymm h (hr n)

end FCP.BMNOdd
#print axioms FCP.BMNOdd.saturation
