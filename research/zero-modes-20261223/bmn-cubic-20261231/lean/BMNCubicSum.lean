import BMNCubic
set_option autoImplicit false
namespace FCP.BMNR1
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [Module ℂ E] in
theorem rotate_sum {I : Type*} [Fintype I] (f : I → I → I → E) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def pairC (T : Axis → Axis → Axis → ℝ) (W : Axis → Axis → Axis → E) :=
  ∑ i, ∑ j, ∑ k, (T i j k : ℂ) • W i j k

theorem pair_cyc (T : Axis → Axis → Axis → ℝ) (W : Axis → Axis → Axis → E)
    (hr : ∀ i j k, W i j k = W j k i) :
    pairC (cyc T) W = (3 : ℂ) • pairC T W := by
  let f := fun i j k => (T i j k : ℂ) • W i j k
  have a (i j k) : (cyc T i j k : ℂ) • W i j k = f i j k + f j k i + f k i j := by
    simp only [cyc, Complex.ofReal_add, add_smul, f, ← hr j k i, ← hr i j k]
  unfold pairC
  simp only [a, Finset.sum_add_distrib]
  rw [rotate_sum (fun i j k => f j k i), rotate_sum f]
  unfold f
  module

theorem cubic_contraction {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (s : Fin 3) (W : Axis → Axis → Axis → E)
    (hr : ∀ i j k, W i j k = W j k i) (hs : W 1 0 2 = -W 0 1 2) :
    (1 / 2 : ℂ) • pairC (cubicRow s) W = (-6 : ℂ) • W 0 1 2 := by
  have e : cyc (cubicRow s) = cyc model := funext fun i => funext fun j =>
    funext fun k => all_cyclic M hG s i j k
  have h := pair_cyc (cubicRow s) W hr
  rw [e, pair_cyc model W hr] at h
  have hm : pairC model W = (-12 : ℂ) • W 0 1 2 := by
    simp only [pairC, model, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    simp [spike, ite_and, apply_ite, hs]
    module
  rw [hm] at h
  calc
    _ = (1 / 6 : ℂ) • ((3 : ℂ) • pairC (cubicRow s) W) := by module
    _ = _ := by rw [← h]; module

#print axioms cubic_contraction
