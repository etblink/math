import WordParity
namespace FCP.BMNFinite
set_option maxRecDepth 20000
set_option maxHeartbeats 0
-- The following two tables are copied from SU2RealGammaProbe.lean.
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


def rowPerm (i : Fin 9) (p : Fin 16) : Fin 16 := perm i p
def rowSign (i : Fin 9) (p : Fin 16) : ℤ := sign i p
def partner (i j : Fin 9) (p : Fin 16) : Fin 16 := perm j (perm i p)
def coeff (i j : Fin 9) (p : Fin 16) : ℤ := sign i p * sign j (perm i p)
def pairList (i j : Fin 9) : List (Fin 16 × Fin 16 × Bool) :=
  (List.finRange 16).filterMap fun p =>
    if p < partner i j p then some (p,partner i j p,coeff i j p < 0) else none

def labels (L : List (Fin 16 × Fin 16 × Bool)) : List (Fin 16) :=
  L.flatMap fun p => [p.1,p.2.1]
def negative (L : List (Fin 16 × Fin 16 × Bool)) : Bool :=
  L.foldr (fun p b => p.2.2 ^^ b) false

/-- Each plane has eight disjoint signed pairs, of positive total oriented
    volume relative to the paired spin order. -/
theorem table_normal : ∀ i j : Fin 9, i < j →
    (pairList i j).length = 8 ∧
    (labels (pairList i j)).Nodup ∧
    normalize (labels (pairList i j)) =
      (negative (pairList i j), List.finRange 16) := by
  decide

theorem table_entries : ∀ i j : Fin 9, i < j →
    ∀ p : Fin 16, partner i j (partner i j p) = p ∧
      partner i j p ≠ p ∧
      (coeff i j p = 1 ∨ coeff i j p = -1) ∧
      coeff i j (partner i j p) = -coeff i j p := by
  decide

variable {A : Type*} [Ring A]
def factors (d : Fin 16 → A) (L : List (Fin 16 × Fin 16 × Bool)) : List A :=
  L.map fun p => signed p.2.2 (d p.1 * d p.2.1)

theorem factors_word (d : Fin 16 → A) (L : List (Fin 16 × Fin 16 × Bool)) :
    (factors d L).prod = signed (negative L) (word d (labels L)) := by
  induction L with
  | nil => simp [factors,negative,labels]
  | cons p L ih =>
    simp only [factors, List.map_cons, List.prod_cons, negative, List.foldr_cons,
      labels,List.flatMap_cons,List.cons_append,List.nil_append,word_cons]
    change signed p.2.2 (d p.1*d p.2.1) * (factors d L).prod = _
    rw [ih, signed_mul_left,signed_mul_right,signed_signed,mul_assoc]
    rfl

/-- Pure CAR identity, valid in every ring representation of the
    normalized anticommuting Majoranas, no matrix enumeration. -/
theorem exact_plane_volume (d : Fin 16 → A)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) :
    (factors d (pairList i j)).prod = word d (List.finRange 16) := by
  obtain ⟨_, hn, hc⟩ := table_normal i j h
  rw [factors_word, signed_norm_eval d ha _ _ hn, hc]
  cases negative (pairList i j) <;> rfl

#print axioms table_normal
#print axioms table_entries
#print axioms factors_word
#print axioms exact_plane_volume
end FCP.BMNFinite
