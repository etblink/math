import GraphParseval
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNOdd
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exact_odd_excess (I D A B : V →ₗ[ℂ] E) (Z : V → E) (P : ℤ → V →ₗ[ℂ] V)
    (hZ : ∀ f g, inner ℂ (D f) (D g) = inner ℂ (I f) (Z g))
    (idem : ∀ i f, P i (P i f) = P i f)
    (disj : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (f : V) (hin : HasSum (fun i => I (P i f)) (I f))
    (ho : ∀ i j, i ≠ j → (inner ℂ (I (P i f)) (I (P j f))).re = 0)
    (m : ℝ) (q : ℤ → ℝ)
    (hD : ∀ n, ‖D (P n f)‖ ^ 2 = q n - m*weight n*‖I (P n f)‖ ^ 2)
    (hA : ∀ n, ‖A (P n f)‖ ^ 2 = q n - 5*m*weight n*‖I (P n f)‖ ^ 2)
    (hB : ∀ n, ‖B (P n f)‖ ^ 2 = q n + 3*m*weight n*‖I (P n f)‖ ^ 2) :
    HasSum (fun n => 4*m*(|weight n| - 1/2)*‖I (P n f)‖^2 +
        (if 0 ≤ weight n then ‖A (P n f)‖^2 else ‖B (P n f)‖^2))
      (‖D f‖^2 - 2*m*‖I f‖^2) := by
  have he := (graph_parseval D I P idem disj symm (restriction_closable I D Z hZ) f hin).2
  have hi := input_parseval_of_hasSum _ _ hin ho
  refine (he.sub (hi.mul_left (2*m))).congr_fun ?_
  intro n
  rw [hD, hA, hB, selected_auxiliary n m _ (q n)]
  ring
end FCP.BMNOdd
#print axioms FCP.BMNOdd.exact_odd_excess
