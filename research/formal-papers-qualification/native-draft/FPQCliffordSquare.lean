import FPQGammaFrame

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators
open Matrix

namespace FPQCliffordSquare
open FPQMatrixCarrier FPQGammaCoordinates FPQGammaFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 0

-- BEGIN EXACT ORIGINAL CLIFFORD DATA
/-- Each row's column of the unique nonzero entry. -/
private def perm : Fin 9 → Fin 16 → Fin 16
  | 0 => ![
    9, 8, 11, 10, 13, 12, 15, 
    14, 1, 0, 3, 2, 5, 4, 
    7, 6
  ]
  | 1 => ![
    11, 10, 9, 8, 15, 14, 13, 
    12, 3, 2, 1, 0, 7, 6, 
    5, 4
  ]
  | 2 => ![
    14, 15, 12, 13, 10, 11, 8, 
    9, 6, 7, 4, 5, 2, 3, 
    0, 1
  ]
  | 3 => ![
    10, 11, 8, 9, 14, 15, 12, 
    13, 2, 3, 0, 1, 6, 7, 
    4, 5
  ]
  | 4 => ![
    12, 13, 14, 15, 8, 9, 10, 
    11, 4, 5, 6, 7, 0, 1, 
    2, 3
  ]
  | 5 => ![
    15, 14, 13, 12, 11, 10, 9, 
    8, 7, 6, 5, 4, 3, 2, 
    1, 0
  ]
  | 6 => ![
    13, 12, 15, 14, 9, 8, 11, 
    10, 5, 4, 7, 6, 1, 0, 
    3, 2
  ]
  | 7 => ![
    8, 9, 10, 11, 12, 13, 14, 
    15, 0, 1, 2, 3, 4, 5, 
    6, 7
  ]
  | 8 => ![
    0, 1, 2, 3, 4, 5, 6, 
    7, 8, 9, 10, 11, 12, 13, 
    14, 15
  ]

/-- The exact ±1 coefficient in that entry. -/
private def sign : Fin 9 → Fin 16 → ℤ
  | 0 => ![
    1, -1, 1, -1, 1, -1, 1, 
    -1, -1, 1, -1, 1, -1, 1, 
    -1, 1
  ]
  | 1 => ![
    1, 1, -1, -1, 1, 1, -1, 
    -1, -1, -1, 1, 1, -1, -1, 
    1, 1
  ]
  | 2 => ![
    1, -1, -1, 1, 1, -1, -1, 
    1, -1, 1, 1, -1, -1, 1, 
    1, -1
  ]
  | 3 => ![
    1, -1, -1, 1, -1, 1, 1, 
    -1, -1, 1, 1, -1, 1, -1, 
    -1, 1
  ]
  | 4 => ![
    1, -1, 1, -1, -1, 1, -1, 
    1, -1, 1, -1, 1, 1, -1, 
    1, -1
  ]
  | 5 => ![
    1, 1, 1, 1, -1, -1, -1, 
    -1, -1, -1, -1, -1, 1, 1, 
    1, 1
  ]
  | 6 => ![
    1, 1, -1, -1, -1, -1, 1, 
    1, -1, -1, 1, 1, 1, 1, 
    -1, -1
  ]
  | 7 => ![
    1, 1, 1, 1, 1, 1, 1, 
    1, 1, 1, 1, 1, 1, 1, 
    1, 1
  ]
  | 8 => ![
    1, 1, 1, 1, 1, 1, 1, 
    1, -1, -1, -1, -1, -1, -1, 
    -1, -1
  ]

/-- The nine integer signed-permutation gamma matrices. -/
private def gammaInt (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => if perm a i = j then sign a i else 0

/-- Integer symmetry certificate, checked at all 9*16*16 entries. -/
private theorem gammaInt_symm_entries :
    ∀ a : Fin 9, ∀ i j : Fin 16, gammaInt a i j = gammaInt a j i := by
  -- Expose the sparse integer entries before requesting a decidable certificate.
  change ∀ a : Fin 9, ∀ i j : Fin 16,
    (if perm a i = j then sign a i else 0) =
    (if perm a j = i then sign a j else 0)
  decide

/-- Sparse matrix multiplication: exactly one nonzero term per row. -/
private theorem gammaInt_mul_apply (a b : Fin 9) (i j : Fin 16) :
    (gammaInt a * gammaInt b) i j =
      if perm b (perm a i) = j then
        sign a i * sign b (perm a i)
      else 0 := by
  classical
  change (∑ k : Fin 16,
      (if perm a i = k then sign a i else 0) *
      (if perm b k = j then sign b k else 0)) = _
  rw [Finset.sum_eq_single (perm a i)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- All 9*9*16*16 signed-permutation Clifford identities, over integers. -/
private theorem signedPerm_clifford :
    ∀ a b : Fin 9, ∀ i j : Fin 16,
      (if perm b (perm a i) = j then
        sign a i * sign b (perm a i) else 0) +
      (if perm a (perm b i) = j then
        sign b i * sign a (perm b i) else 0) =
        (if a = b then (2 : ℤ) else 0) *
          (if i = j then (1 : ℤ) else 0) := by
  decide

private theorem gammaInt_clifford (a b : Fin 9) :
    gammaInt a * gammaInt b + gammaInt b * gammaInt a =
      if a = b then (1 + 1 : Matrix (Fin 16) (Fin 16) ℤ) else 0 := by
  ext i j
  have h := signedPerm_clifford a b i j
  rw [Matrix.add_apply, gammaInt_mul_apply, gammaInt_mul_apply]
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simpa [hab, hij, Matrix.add_apply, Matrix.one_apply] using h

-- END EXACT ORIGINAL CLIFFORD DATA

private def gamma (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  (gammaInt a).map (Int.castRingHom ℝ)

-- BEGIN EXPANDED ORIGINAL CLIFFORD PROOF
/-- Exact real Euclidean Clifford anticommutation required by BFSS. -/
theorem gamma_clifford (a b : Fin 9) :
    gamma a * gamma b + gamma b * gamma a =
      (if a = b then 2 else 0) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have h := congrArg
    (fun M : Matrix (Fin 16) (Fin 16) ℤ => M.map (Int.castRingHom ℝ))
    (gammaInt_clifford a b)
  -- Supply the additivity argument explicitly: the generic
  -- Matrix.map_add rewrite left the ring hom's map_add obligation open.
  have hmap_add (X Y : Matrix (Fin 16) (Fin 16) ℤ) :
      (X + Y).map (Int.castRingHom ℝ) =
        X.map (Int.castRingHom ℝ) + Y.map (Int.castRingHom ℝ) := by
    ext i j
    simp [Matrix.add_apply]
  -- Explicitly transport the integer identity matrix to the real one.
  have hmap_one :
      (1 : Matrix (Fin 16) (Fin 16) ℤ).map (Int.castRingHom ℝ) =
        (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    ext i j
    simp [Matrix.one_apply]
  rw [hmap_add, Matrix.map_mul, Matrix.map_mul] at h
  by_cases hab : a = b
  · subst b
    -- After substituting b, Lean leaves an `if True` under the map.
    -- Reduce the actual `ite_true` form before rewriting mapped addition.
    simp only [ite_true] at h
    rw [hmap_add, hmap_one] at h
    simpa [gamma, two_smul] using h
  · simpa [gamma, hab] using h

-- END EXPANDED ORIGINAL CLIFFORD PROOF

theorem gamma_eq (a : Fin 9) : gamma a = gammaMatrix a := rfl

theorem gamma_anticomm (a b : Fin 9) :
    gammaMatrix a * gammaMatrix b + gammaMatrix b * gammaMatrix a =
      (if a = b then (2 : ℝ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have h := gamma_clifford a b
  rw [gamma_eq, gamma_eq] at h
  by_cases hab : a = b <;> simpa [hab, two_smul] using h

/-- The original Clifford matrix of any direction squares to the squared Euclidean norm. -/
theorem frame_square (u : E) :
    matrixOf (frame u) * matrixOf (frame u) =
      (‖u‖ ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  classical
  let S : Matrix (Fin 16) (Fin 16) ℝ := ∑ a, u a • gammaMatrix a
  have hexpand : S * S = ∑ a : Fin 9, ∑ b : Fin 9,
      (u a * u b) • (gammaMatrix a * gammaMatrix b) := by
    dsimp [S]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm (u b) (u a)]
  have hflip : S * S = ∑ a : Fin 9, ∑ b : Fin 9,
      (u a * u b) • (gammaMatrix b * gammaMatrix a) := by
    rw [hexpand, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm (u b) (u a)]
  have hrow (a : Fin 9) :
      (∑ b : Fin 9, (u a * u b) •
        (gammaMatrix a * gammaMatrix b + gammaMatrix b * gammaMatrix a)) =
      (2 * (u a)^2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    simp_rw [gamma_anticomm]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, smul_smul]
      rw [show u a * u a * 2 = 2 * (u a)^2 by ring]
    · intro b _ hab
      simp [Ne.symm hab]
    · simp
  have hdouble : S * S + S * S =
      (2 * ‖u‖ ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := calc
    _ = (∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) • (gammaMatrix a * gammaMatrix b)) +
        ∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) • (gammaMatrix b * gammaMatrix a) :=
      congrArg₂ (· + ·) hexpand hflip
    _ = ∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) •
        (gammaMatrix a * gammaMatrix b + gammaMatrix b * gammaMatrix a) := by
      simp only [← Finset.sum_add_distrib, ← smul_add]
    _ = ∑ a : Fin 9, (2 * (u a)^2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
      simp_rw [hrow]
    _ = _ := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [frame_matrix]
  change S * S = _
  ext i j
  have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M i j) hdouble
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

#print axioms FPQCliffordSquare.gamma_eq
#print axioms FPQCliffordSquare.gamma_anticomm
#print axioms FPQCliffordSquare.frame_square
end FPQCliffordSquare
