import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sparse integer certificates for the three spinors used by BMN R1.
The signed-permutation tables are copied verbatim from
FCP.BFSSGamma9 (SU2RealGammaProbe.lean, blob b9b8192055c70f0d001d7982669b9823c55562ed).
The source binding is in a separate module.
Tables: copyright (c) 2026 Evan T. Kotler, SPDX-License-Identifier: Apache-2.0.
No unbounded operator or BFSS-domain assertion occurs in this file. -/

set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators

abbrev Axis := Fin 9
abbrev Spin := Fin 16
abbrev Vec := Spin → ℤ

def perm : Fin 9 → Fin 16 → Fin 16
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
def sign : Fin 9 → Fin 16 → ℤ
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


/-- Row action of one gamma on an integer column. -/
def act (i : Axis) (v : Vec) : Vec := fun a => sign i a * v (perm i a)

def tAct (v : Vec) : Vec := act 0 (act 1 (act 2 v))

def weight (i : Axis) : ℤ := if i < 3 then 2 else -1

def mass (i : Axis) (v : Vec) : Vec := fun a => weight i * act i (tAct v) a

def bracket (i j : Axis) (v : Vec) : Vec := fun a => -act i (act j v) a

def dot (v w : Vec) : ℤ := ∑ a, v a * w a

def r (v : Vec) (i j : Axis) : ℤ := dot (act i v) (mass j v)

def skewKM (v : Vec) (p q : Spin) : ℤ :=
  2 * ∑ i : Axis, (act i v p * mass i v q - act i v q * mass i v p)

/-- Matrix coefficients of a gamma word via its action on the coordinate vector. -/
def basis (a : Spin) : Vec := fun b => if b = a then 1 else 0

def tEntry (p q : Spin) : ℤ := tAct (basis q) p

def twoEntry (i j : Axis) (p q : Spin) : ℤ := act i (act j (basis q)) p

def u : Vec := ![1,0,0,0,1,0,0,0,0,0,-1,0,0,0,-1,0]

def auxA : Vec := act 0 (act 2 u)

def auxB : Vec := act 0 (act 3 u)

def v : Fin 3 → Vec
  | 0 => u
  | 1 => auxA
  | 2 => auxB

/-- The entries of four skew planes, unnormalized by the squared spinor norm 4. -/
def planeCoeff (k : Fin 3) (i j : Axis) : ℤ :=
  if i = 0 ∧ j = 1 then ![8,-8,8] k
  else if i = 3 ∧ j = 4 then -4
  else if (i = 5 ∧ j = 6) ∨ (i = 7 ∧ j = 8) then ![-4,-4,4] k
  else 0

def rExpected (k : Fin 3) (i j : Axis) : ℤ :=
  planeCoeff k i j - planeCoeff k j i

theorem spinor_norm (k : Fin 3) : dot (v k) (v k) = 4 := by
  fin_cases k <;> decide

theorem auxiliary_block_rotation (a : Spin) : auxB a = -act 5 (act 7 u) a := by
  fin_cases a <;> decide

theorem torus_fixed_34 (a : Spin) : act 0 (act 1 u) a = act 3 (act 4 u) a := by
  fin_cases a <;> decide

theorem torus_fixed_56 (a : Spin) : act 0 (act 1 u) a = act 5 (act 6 u) a := by
  fin_cases a <;> decide

theorem torus_fixed_78 (a : Spin) : act 0 (act 1 u) a = act 7 (act 8 u) a := by
  fin_cases a <;> decide

theorem rotation_table (k : Fin 3) (i j : Axis) :
    r (v k) i j = rExpected k i j := by
  revert j
  fin_cases k <;> fin_cases i <;> decide

theorem mass_gram (k : Fin 3) (i j : Axis) :
    dot (mass i (v k)) (mass j (v k)) =
      if i = j then 4 * weight i ^ 2 else 0 := by
  revert j
  fin_cases k <;> fin_cases i <;> decide

/-- The bracket/mass cross term at distinct ordered axes. -/
def cyclic (v : Vec) (i j k : Axis) : ℤ :=
  dot (bracket i j v) (mass k v) + dot (bracket j k v) (mass i v) -
    dot (bracket i k v) (mass j v)

theorem cyclic_mass (s : Fin 3) (i j k : Axis) :
    i < j → j < k →
    cyclic (v s) i j k = if i = 0 ∧ j = 1 ∧ k = 2 then -24 else 0 := by
  revert j k
  fin_cases s <;> fin_cases i <;> decide

/-- Doubled skew contraction, using the four nonzero plane coefficients.
The common fermion mass term is -3*4*T; spin coefficients use upper entries. -/
theorem skew_contraction (k : Fin 3) (p q : Spin) :
    skewKM (v k) p q =
      -12 * tEntry p q -
      (planeCoeff k 0 1 * twoEntry 0 1 p q +
       planeCoeff k 3 4 * twoEntry 3 4 p q +
       planeCoeff k 5 6 * twoEntry 5 6 p q +
       planeCoeff k 7 8 * twoEntry 7 8 p q) := by
  revert q
  fin_cases k <;> fin_cases p <;> decide

end FCP.BMNR1

#print axioms FCP.BMNR1.spinor_norm
#print axioms FCP.BMNR1.auxiliary_block_rotation
#print axioms FCP.BMNR1.torus_fixed_34
#print axioms FCP.BMNR1.torus_fixed_56
#print axioms FCP.BMNR1.torus_fixed_78
#print axioms FCP.BMNR1.rotation_table
#print axioms FCP.BMNR1.mass_gram
#print axioms FCP.BMNR1.cyclic_mass

#print axioms FCP.BMNR1.skew_contraction
