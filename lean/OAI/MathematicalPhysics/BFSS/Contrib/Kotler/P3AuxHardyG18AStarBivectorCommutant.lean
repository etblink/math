import OAI.MathematicalPhysics.BFSS.GammaWords

/-! G18A: real scalar commutant of eight ninth-axis Clifford bivectors.
Reuse the short-word trace basis, not a global spin group construction. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18A
noncomputable section
open OAI.BFSSGamma

variable (G : Space → Mat)
variable (hG : ∀ i j, G i * G j + G j * G i =
  (if i = j then 2 else 0) • (1 : Mat))

include hG

/-- Commutation with the star bivectors equates all single-gamma conjugations. -/
theorem star_conjugations_equal (T : Mat)
    (hc : ∀ i : Space, T * (G i * G 8) = (G i * G 8) * T)
    (i : Space) :
    G i * T * G i = G 8 * T * G 8 := by
  have hh : T * G i = G i * (G 8 * T * G 8) := by
    calc
      _ = (T * (G i * G 8)) * G 8 := by
        simp only [mul_assoc, gamma_sq G hG, mul_one]
      _ = ((G i * G 8) * T) * G 8 := by rw [hc i]
      _ = _ := by simp only [mul_assoc]
  calc
    _ = G i * (T * G i) := mul_assoc _ _ _
    _ = G i * (G i * (G 8 * T * G 8)) := by rw [hh]
    _ = _ := by rw [← mul_assoc (G i) (G i), gamma_sq G hG, one_mul]

/-- The real commutant is scalar, with its trace fixing the scalar. -/
theorem star_commutant_scalar (T : Mat)
    (hc : ∀ i : Space, T * (G i * G 8) = (G i * G 8) * T) :
    T = (Matrix.trace T / 16) • (1 : Mat) := by
  apply matrix_eq_of_trace_words G hG
  intro a
  let s := shortSet a
  change Matrix.trace (word G s * T) =
    Matrix.trace (word G s * ((Matrix.trace T / 16) • (1 : Mat)))
  by_cases hs0 : s = ∅
  · have hw : word G s = 1 := by simp [hs0, word]
    rw [hw, one_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
    have hdim : Matrix.trace (1 : Mat) = 16 := by
      norm_num [Matrix.trace_one, Spin]
    rw [hdim]
    ring
  · have hs : s.card ≤ 4 := shortSet_card a
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
    have hlt : s.card < (Finset.univ : Finset Space).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have htrace (k : Space) :
        Matrix.trace (word G s * T) =
          wordSign k s * Matrix.trace (word G s * (G k * T * G k)) := by
      calc
        _ = Matrix.trace (G k * (word G s * T) * G k) :=
          (trace_conj G hG k _).symm
        _ = _ := by
          rw [OAI.BFSSGamma.conj_mul G hG k, word_conj G hG k, smul_mul_assoc,
            Matrix.trace_smul, smul_eq_mul]
    have hsign : wordSign i s = -wordSign j s := by
      simp [wordSign_eq, hi, hj]
    have hti := htrace i
    have htj := htrace j
    rw [star_conjugations_equal G hG T hc i, hsign] at hti
    rw [star_conjugations_equal G hG T hc j] at htj
    have ht : Matrix.trace (word G s * T) = 0 := by linarith
    have he : (∅ : Finset Space) ≠ s := Ne.symm hs0
    have hw : Matrix.trace (word G s) = 0 := by
      have hh := trace_reverseWord_word G hG (s := ∅) (t := s) (by simp) hs
      simpa [reverseWord, he] using hh
    rw [mul_smul_comm, mul_one, Matrix.trace_smul, hw, smul_zero, ht]

#print axioms star_conjugations_equal
#print axioms star_commutant_scalar
end
end FCP.BFSSP3AuxHardyG18A
