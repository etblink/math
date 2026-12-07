import FPQMatrixCarrier
import Mathlib.Analysis.InnerProductSpace.Orthonormal

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQGammaCoordinates
open FPQMatrixCarrier

set_option maxRecDepth 20000
set_option maxHeartbeats 0

-- BEGIN EXACT ORIGINAL DATA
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

-- END EXACT ORIGINAL DATA

private theorem row_gram (a b : Fin 9) (i : Fin 16) :
    (∑ j : Fin 16, gammaInt a i j * gammaInt b i j) =
      if perm a i = perm b i then sign a i * sign b i else 0 := by
  rw [Finset.sum_eq_single (perm a i)]
  · by_cases h : perm a i = perm b i
    · simp [gammaInt, h]
    · simp [gammaInt, h, Ne.symm h]
  · intro j _ hj
    simp [gammaInt, Ne.symm hj]
  · simp

private theorem sparse_gram :
    ∀ a b : Fin 9, (∑ i : Fin 16,
      if perm a i = perm b i then sign a i * sign b i else 0) =
        if a = b then (16 : ℤ) else 0 := by
  decide

theorem integer_gram (a b : Fin 9) :
    (∑ i : Fin 16, ∑ j : Fin 16, gammaInt a i j * gammaInt b i j) =
      if a = b then (16 : ℤ) else 0 := by
  simp_rw [row_gram]
  exact sparse_gram a b

/-- This is the original real cast, with the original BFSS carrier aliases expanded. -/
def gammaMatrix (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  (gammaInt a).map (Int.castRingHom ℝ)

noncomputable def gammaCoords (a : Fin 9) : F :=
  WithLp.toLp 2 (fun p => (gammaMatrix a p.1 p.2) / 4)

theorem matrixOf_gamma (a : Fin 9) : matrixOf (gammaCoords a) = gammaMatrix a := by
  ext i j
  change 4 * (gammaMatrix a i j / 4) = gammaMatrix a i j
  ring

theorem gamma_matrix_symmetric (a : Fin 9) : (gammaMatrix a).IsSymm := by
  change (gammaMatrix a).transpose = gammaMatrix a
  ext i j
  change ((gammaInt a j i : ℤ) : ℝ) = (gammaInt a i j : ℝ)
  exact congrArg (fun x : ℤ => (x : ℝ)) (gammaInt_symm_entries a j i)

theorem gamma_coords_orthonormal : Orthonormal ℝ gammaCoords := by
  rw [orthonormal_iff_ite]
  intro a b
  have h := congrArg (fun z : ℤ => (z : ℝ)) (integer_gram a b)
  push_cast at h
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Real.inner_apply]
  change (∑ i : Fin 16, ∑ j : Fin 16,
    ((gammaInt a i j : ℝ) / 4) * ((gammaInt b i j : ℝ) / 4)) = _
  calc
    _ = (∑ i : Fin 16, ∑ j : Fin 16,
      (gammaInt a i j : ℝ) * (gammaInt b i j : ℝ)) / 16 := by
        simp only [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by
      rw [h]
      by_cases hab : a = b <;> norm_num [hab]

#print axioms FPQGammaCoordinates.integer_gram
#print axioms FPQGammaCoordinates.matrixOf_gamma
#print axioms FPQGammaCoordinates.gamma_matrix_symmetric
#print axioms FPQGammaCoordinates.gamma_coords_orthonormal
end FPQGammaCoordinates
