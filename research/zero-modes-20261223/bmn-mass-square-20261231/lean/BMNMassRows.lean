import BMNMassSpinBase

/-! The normalized real rows of the original charge, including the
diagonal gammaTwo case. These are conditional only on the source gamma
identification, as in the preceding R1 certificate. -/
set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators Matrix

theorem unit_gamma_row {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (i : Axis) (s : Fin 3) :
    unitV s ᵥ* M.gamma i = realA i (unitV s) := by
  rw [unitV_eq_smul, Matrix.smul_vecMul, literal_gamma_row M hG,
    realA_smul, realA, gamma_act]

theorem unit_gammaTwo_row {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (i j : Axis) (s : Fin 3) :
    unitV s ᵥ* M.gammaTwo i j = realBracketTwo i j (unitV s) := by
  by_cases hij : i = j
  · subst j
    simp [OAI.BFSSQuantum.AlgebraData.gammaTwo, realBracketTwo]
  · rw [unitV_eq_smul, Matrix.smul_vecMul, literal_gammaTwo_row M hG i j hij,
      realBracketTwo_smul, realBracketTwo_eq]
    simp [bracketTwo, hij]

theorem unit_cyclic_sorted (s : Fin 3) (i j k : Axis) (hij : i < j) (hjk : j < k) :
    realDot (realBracketTwo i j (unitV s)) (realMass k (unitV s)) +
      realDot (realBracketTwo j k (unitV s)) (realMass i (unitV s)) -
      realDot (realBracketTwo i k (unitV s)) (realMass j (unitV s)) =
      if i = 0 ∧ j = 1 ∧ k = 2 then -6 else 0 := by
  have hik := lt_trans hij hjk
  simp only [realBracketTwo, ne_of_lt hij, ne_of_lt hjk, ne_of_lt hik, ite_false,
    unitV_eq_smul, realBracket_smul, realMass_smul, realDot_smul_both]
  have h := real_cyclic_mass s i j k hij hjk
  split_ifs at h ⊢ <;> push_cast at h <;> linarith only [h]

end FCP.BMNR1
#print axioms FCP.BMNR1.unit_gamma_row
#print axioms FCP.BMNR1.unit_gammaTwo_row
#print axioms FCP.BMNR1.unit_cyclic_sorted
