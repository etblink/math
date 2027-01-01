import BMNFormOrthogonality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The numerical half-odd-integer bound and its one-sided Fourier consumer.
All input Parseval and pulled-back projection premises stay explicit. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators
open Filter Topology

noncomputable def weight (n : ℤ) : ℝ := (n : ℝ) + 1 / 2

def highPart (n : ℤ) (s : ℝ) : ℝ :=
  if n = 0 ∨ n = -1 then 0 else s

theorem weight_abs (n : ℤ) : (1 / 2 : ℝ) ≤ |weight n| := by
  unfold weight
  by_cases hn : 0 ≤ n
  · have h : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hn' : n ≤ -1 := by omega
    have h : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem high_weight_abs (n : ℤ) (hn : ¬(n = 0 ∨ n = -1)) :
    (3 / 2 : ℝ) ≤ |weight n| := by
  unfold weight
  by_cases ha : 0 ≤ n
  · have hb : 1 ≤ n := by omega
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hb : n ≤ -2 := by omega
    have h : (n : ℝ) ≤ -2 := by exact_mod_cast hb
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem highPart_nonneg (n : ℤ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ highPart n s := by
  unfold highPart
  split <;> linarith

theorem highPart_le (n : ℤ) {s : ℝ} (hs : 0 ≤ s) : highPart n s ≤ s := by
  unfold highPart
  split <;> linarith

/-- Exact selected auxiliary residual on each half-odd-integer component.
The three forms have the same common energy q. -/
theorem selected_auxiliary (n : ℤ) (m s q : ℝ) :
    q - m * weight n * s =
      4 * m * |weight n| * s +
        (if 0 ≤ weight n then q - 5 * m * weight n * s
          else q + 3 * m * weight n * s) := by
  split
  · rename_i h
    rw [abs_of_nonneg h]
    ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

theorem weight_remainder (n : ℤ) (m s : ℝ) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    2 * m * s + 4 * m * highPart n s ≤ 4 * m * |weight n| * s := by
  unfold highPart
  split
  · have h := mul_le_mul_of_nonneg_left (weight_abs n) (show 0 ≤ 4*m*s by positivity)
    nlinarith only [h]
  · rename_i hnot
    have h := mul_le_mul_of_nonneg_left (high_weight_abs n hnot) (show 0 ≤ 4*m*s by positivity)
    nlinarith only [h]

/-- No completeness of the output modes is assumed. The finite output bounds
produce summability and a one-sided bound. s is the component input norm
square; residual is the nonnegative selected auxiliary energy. -/
theorem sum_remainder (m S : ℝ) (s e residual : ℤ → ℝ)
    (hm : 0 ≤ m) (hs : ∀ n, 0 ≤ s n) (he : ∀ n, 0 ≤ e n)
    (hr : ∀ n, 0 ≤ residual n)
    (hparseval : HasSum s S) (E : ℝ)
    (hfinite : ∀ F : Finset ℤ, ∑ n ∈ F, e n ≤ E)
    (hcomponent : ∀ n, e n = 4*m*|weight n| * s n + residual n) :
    (Summable fun n => highPart n (s n)) ∧ Summable residual ∧
    2*m*S + 4*m*(∑' n, highPart n (s n)) + (∑' n, residual n) ≤ E := by
  have hpoint (n : ℤ) :
      2*m*s n + 4*m*highPart n (s n) + residual n ≤ e n := by
    rw [hcomponent]
    linarith only [weight_remainder n m (s n) hm (hs n)]
  have hhigh : Summable (fun n => highPart n (s n)) :=
    Summable.of_nonneg_of_le (fun n => highPart_nonneg n (hs n))
      (fun n => highPart_le n (hs n)) hparseval.summable
  have hres : Summable residual :=
    summable_of_sum_le hr (fun F => (Finset.sum_le_sum (fun n _ => show residual n ≤ e n by
      linarith only [hpoint n, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm) (hs n),
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm) (highPart_nonneg n (hs n))])).trans (hfinite F))
  have hes : Summable e := summable_of_sum_le he hfinite
  have hb := hasSum_le hpoint (((hparseval.mul_left (2*m)).add
      (hhigh.hasSum.mul_left (4*m))).add hres.hasSum) hes.hasSum
  exact ⟨hhigh, hres, hb.trans (Real.tsum_le_of_sum_le he hfinite)⟩

variable {V E F : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Application to a core with charge D, auxA and auxB, input inclusion I and
mode projections P, given the three literal component forms. -/
theorem odd_core_remainder (D auxA auxB : V →ₗ[ℂ] E) (I : V →ₗ[ℂ] F)
    (P : ℤ → V →ₗ[ℂ] V)
    (idem : ∀ i f, P i (P i f) = P i f)
    (disjoint : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (f : V) (m : ℝ) (hm : 0 ≤ m) (q : ℤ → ℝ)
    (hparseval : HasSum (fun n => ‖I (P n f)‖ ^ 2) (‖I f‖ ^ 2))
    (hD : ∀ n, ‖D (P n f)‖ ^ 2 = q n - m*weight n*‖I (P n f)‖ ^ 2)
    (hA : ∀ n, ‖auxA (P n f)‖ ^ 2 = q n - 5*m*weight n*‖I (P n f)‖ ^ 2)
    (hB : ∀ n, ‖auxB (P n f)‖ ^ 2 = q n + 3*m*weight n*‖I (P n f)‖ ^ 2) :
    2*m*‖I f‖ ^ 2 + 4*m*(∑' n, highPart n (‖I (P n f)‖ ^ 2)) +
      (∑' n, if 0 ≤ weight n then ‖auxA (P n f)‖ ^ 2 else ‖auxB (P n f)‖ ^ 2)
      ≤ ‖D f‖ ^ 2 := by
  let s := fun n => ‖I (P n f)‖ ^ 2
  let e := fun n => ‖D (P n f)‖ ^ 2
  let r := fun n => if 0 ≤ weight n then ‖auxA (P n f)‖ ^ 2 else ‖auxB (P n f)‖ ^ 2
  have h := sum_remainder m (‖I f‖ ^ 2) s e r hm (fun n => sq_nonneg _)
    (fun n => sq_nonneg _) (fun n => by dsimp [r]; split <;> exact sq_nonneg _)
    hparseval (‖D f‖ ^ 2) (fun S => finite_form_bound D P idem disjoint symm S f)
    (fun n => by dsimp [e, s, r]; rw [hD, hA, hB]; exact selected_auxiliary n m _ _)
  exact h.2.2

/-- Scalar graph-limit consumer for the strengthened bound, including the
high-weight norm square. No generator-domain premise is used. -/
theorem limit_remainder (m S T E : ℝ) (s t e : ℕ → ℝ)
    (hs : Tendsto s atTop (nhds S)) (ht : Tendsto t atTop (nhds T))
    (he : Tendsto e atTop (nhds E))
    (h : ∀ n, 2*m*s n + 4*m*t n ≤ e n) :
    2*m*S + 4*m*T ≤ E := by
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul hs).add
    (tendsto_const_nhds.mul ht)) he h

end FCP.BMNOdd
#print axioms FCP.BMNOdd.weight_abs
#print axioms FCP.BMNOdd.high_weight_abs
#print axioms FCP.BMNOdd.highPart_nonneg
#print axioms FCP.BMNOdd.highPart_le
#print axioms FCP.BMNOdd.selected_auxiliary
#print axioms FCP.BMNOdd.weight_remainder
#print axioms FCP.BMNOdd.sum_remainder
#print axioms FCP.BMNOdd.odd_core_remainder
#print axioms FCP.BMNOdd.limit_remainder
