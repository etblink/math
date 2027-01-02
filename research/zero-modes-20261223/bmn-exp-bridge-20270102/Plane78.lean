import PhysicalSpin
import ExpBridge
import Sparse
namespace FCP.BMNFinite
noncomputable section
open NormedSpace
open scoped BigOperators
abbrev Mode78 := Fin 3 × Fin 8

/-- Here the second coordinate is the upper/lower half of the spin label,
not the real/imaginary component of the physical paired mode. -/
def plane78Equiv : (Mode78 × Fin 2) ≃ Index :=
  (Equiv.prodAssoc (Fin 3) (Fin 8) (Fin 2)).trans
    ((Equiv.refl (Fin 3)).prodCongr
      ((Equiv.prodComm (Fin 8) (Fin 2)).trans finProdFinEquiv))

def raw78 (p q : Index) : ℤ :=
  if p.1 = q.1 ∧ partner 7 8 p.2 = q.2 then coeff 7 8 p.2 else 0

def rawHalf (p q : Mode78 × Fin 2) : ℤ :=
  if p.1 = q.1 then
    if p.2 = 0 ∧ q.2 = 1 then -1
    else if p.2 = 1 ∧ q.2 = 0 then 1
    else 0
  else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem raw78_certificate : ∀ p q : Mode78 × Fin 2,
    raw78 (plane78Equiv p) (plane78Equiv q) = rawHalf p q := by
  decide

def coeff78 (p q : Index) : ℝ := (raw78 p q : ℝ)/2

theorem coeff78_reindex (p q : Mode78 × Fin 2) :
    coeff78 (plane78Equiv p) (plane78Equiv q) = -halfCoeff p q := by
  rw [coeff78, raw78_certificate]
  unfold rawHalf halfCoeff
  split <;> try norm_num
  split <;> try norm_num
  split <;> norm_num

def modeList : List Mode78 :=
  (List.finRange 3).flatMap fun c => (List.finRange 8).map fun s => (c,s)

def pairOfMode (k : Mode78) : Pair :=
  (plane78Equiv (k,0), plane78Equiv (k,1), true)

/-- The exact finite lists from the previous ordered CAR proof. -/
theorem pairs78_certificate : allPairs 7 8 = modeList.map pairOfMode := by decide

theorem modeList_certificate : modeList.Nodup ∧ modeList.toFinset = Finset.univ := by decide

variable {A : Type*} [Ring A] [Algebra ℝ A]

omit [Algebra ℝ A] in
theorem sum78 (d : Index → A) :
    (spinFactors d 7 8).sum = -(∑ k : Mode78,
      d (plane78Equiv (k,0))*d (plane78Equiv (k,1))) := by
  rw [spinFactors, pairs78_certificate, List.map_map]
  rw [← List.sum_toFinset _ modeList_certificate.1, modeList_certificate.2]
  rw [← Finset.sum_neg_distrib]
  rfl

theorem contraction78 (d : Index → A)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p)) :
    contraction coeff78 d = (1/4 : ℝ) • (spinFactors d 7 8).sum := by
  rw [contraction_reindex plane78Equiv, sum78]
  simp_rw [coeff78_reindex]
  unfold contraction
  simp_rw [neg_div, neg_smul, Finset.sum_neg_distrib]
  rw [smul_neg]
  apply congrArg Neg.neg
  change contraction halfCoeff (fun p => d (plane78Equiv p)) = _
  apply half_contraction
  intro k
  apply ha
  intro h
  have he := plane78Equiv.injective h
  have he' := congrArg Prod.snd he
  exact (by decide : (1 : Fin 2) ≠ 0) he'

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Same generator and same angle, no central phase and no inverse ambiguity. -/
theorem spin78_exp (d : Index → B) (hs : ∀ p, d p*d p = 1)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p)) (t : ℝ) :
    spinAction d 7 8 t = exp (t • contraction coeff78 d) := by
  rw [spinAction, action_exp _ (spinFactors_commute d ha 7 8 (by decide))
    (spinFactors_sq d hs ha 7 8 (by decide)), contraction78 d ha, smul_smul]
  congr 1
  rw [show t / 4 = t * (1 / 4) by ring]

#print axioms raw78_certificate
#print axioms coeff78_reindex
#print axioms pairs78_certificate
#print axioms modeList_certificate
#print axioms sum78
#print axioms contraction78
#print axioms spin78_exp
end
end FCP.BMNFinite
