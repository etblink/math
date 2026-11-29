import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18AStarBivectorCommutant

/-! G18B: extend the qualified real star commutant by taking real
and imaginary entries. No new Clifford basis or compact-group construction. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18B
noncomputable section
open OAI.BFSSGamma
open FCP.BFSSP3AuxHardyG18A

abbrev CMat := Matrix Spin Spin ℂ

/-- Real and imaginary components separately commute with the real bivectors. -/
theorem complex_star_commutant_scalar (G : Space → Mat)
    (hG : ∀ i j, G i * G j + G j * G i =
      (if i = j then 2 else 0) • (1 : Mat))
    (T : CMat)
    (hc : ∀ i : Space,
      T * (G i * G 8).map Complex.ofReal =
        (G i * G 8).map Complex.ofReal * T) :
    ∃ z : ℂ, T = z • (1 : CMat) := by
  let R : Mat := fun a b => (T a b).re
  let J : Mat := fun a b => (T a b).im
  have hr (i : Space) : R * (G i * G 8) = (G i * G 8) * R := by
    apply Matrix.ext
    intro a b
    have h := congrArg (fun A : CMat => (A a b).re) (hc i)
    change ((T * (G i * G 8).map Complex.ofReal) a b).re =
      (((G i * G 8).map Complex.ofReal * T) a b).re at h
    simp only [Matrix.mul_apply, Complex.re_sum, Matrix.map_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero] at h
    simpa only [Matrix.mul_apply] using h
  have hj (i : Space) : J * (G i * G 8) = (G i * G 8) * J := by
    apply Matrix.ext
    intro a b
    have h := congrArg (fun A : CMat => (A a b).im) (hc i)
    change ((T * (G i * G 8).map Complex.ofReal) a b).im =
      (((G i * G 8).map Complex.ofReal * T) a b).im at h
    simp only [Matrix.mul_apply, Complex.im_sum, Matrix.map_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, zero_add, add_zero] at h
    simpa only [Matrix.mul_apply] using h
  have hR := star_commutant_scalar G hG R hr
  have hJ := star_commutant_scalar G hG J hj
  refine ⟨⟨Matrix.trace R / 16, Matrix.trace J / 16⟩, ?_⟩
  apply Matrix.ext
  intro a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply Complex.ext
    · change (T a a).re = Matrix.trace R / 16
      have h := congrArg (fun A : Mat => A a a) hR
      simpa only [R, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
    · change (T a a).im = Matrix.trace J / 16
      have h := congrArg (fun A : Mat => A a a) hJ
      simpa only [J, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero]
    apply Complex.ext
    · change (T a b).re = 0
      have h := congrArg (fun A : Mat => A a b) hR
      simpa only [R, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero] using h
    · change (T a b).im = 0
      have h := congrArg (fun A : Mat => A a b) hJ
      simpa only [J, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero] using h

#print axioms complex_star_commutant_scalar
end
end FCP.BFSSP3AuxHardyG18B
