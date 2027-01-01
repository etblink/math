import BMNMassRows

/-! Exact negative controls: the unweighted mass Gram and reversed cubic
sign are false, not merely unprovable by the same tactics. -/
set_option autoImplicit false
namespace FCP.BMNR1

theorem mass_gram_not_unweighted :
    realDot (realMass 0 (unitV 0)) (realMass 0 (unitV 0)) ≠ 1 := by
  rw [unit_mass_gram]
  norm_num [weight]

theorem mass_gram_not_unnormalized :
    realDot (realMass 0 (unitV 0)) (realMass 0 (unitV 0)) ≠ 16 := by
  rw [unit_mass_gram]
  norm_num [weight]

theorem cubic_sign_not_reversed :
    realDot (realBracketTwo 0 1 (unitV 0)) (realMass 2 (unitV 0)) +
      realDot (realBracketTwo 1 2 (unitV 0)) (realMass 0 (unitV 0)) -
      realDot (realBracketTwo 0 2 (unitV 0)) (realMass 1 (unitV 0)) ≠ 6 := by
  rw [unit_cyclic_sorted 0 0 1 2 (by decide) (by decide)]
  norm_num

end FCP.BMNR1
#print axioms FCP.BMNR1.mass_gram_not_unweighted
#print axioms FCP.BMNR1.mass_gram_not_unnormalized
#print axioms FCP.BMNR1.cubic_sign_not_reversed
