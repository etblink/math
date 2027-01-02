import CARPlane
import PlaneTable
namespace FCP.BMNFinite
noncomputable section
abbrev Index := Fin 3 × Fin 16
abbrev Pair := Index × Index × Bool

def colorPairs (i j : Fin 9) (c : Fin 3) : List Pair :=
  (pairList i j).map fun p => ((c,p.1),(c,p.2.1),p.2.2)
def allPairs (i j : Fin 9) : List Pair :=
  colorPairs i j 0 ++ colorPairs i j 1 ++ colorPairs i j 2

def disjoint (p q : Pair) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2.1 ∧ p.2.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1

instance (p q : Pair) : Decidable (disjoint p q) := by unfold disjoint; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allPairs_cert_bool : ∀ i j : Fin 9, i < j →
    (allPairs i j).length = 24 ∧
    (allPairs i j).all (fun p => decide (p.1 ≠ p.2.1)) = true ∧
    (allPairs i j).Pairwise disjoint := by
  decide

theorem allPairs_certificate (i j : Fin 9) (h : i < j) :
    (allPairs i j).length = 24 ∧
    (∀ p ∈ allPairs i j, p.1 ≠ p.2.1) ∧
    (allPairs i j).Pairwise disjoint := by
  obtain ⟨hl,hn,hp⟩ := allPairs_cert_bool i j h
  exact ⟨hl,fun p hmem => of_decide_eq_true (List.all_eq_true.mp hn p hmem),hp⟩

variable {A : Type*} [Ring A] [Algebra ℝ A]

def bivector (d : Index → A) (p : Pair) : A :=
  signed p.2.2 (d p.1 * d p.2.1)

def spinFactors (d : Index → A) (i j : Fin 9) : List A :=
  (allPairs i j).map (bivector d)

def spinAction (d : Index → A) (i j : Fin 9) (t : ℝ) : A :=
  action (spinFactors d i j) t

def volume (d : Index → A) : A :=
  word (fun p => d (0,p)) (List.finRange 16) *
  word (fun p => d (1,p)) (List.finRange 16) *
  word (fun p => d (2,p)) (List.finRange 16)

omit [Algebra ℝ A] in
theorem spinFactors_sq (d : Index → A) (hs : ∀ p, d p*d p=1)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) :
    ∀ K ∈ spinFactors d i j, K*K = -1 := by
  intro K hK
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hK
  have hh := (allPairs_certificate i j h).2.1 p hp
  have he := pair_sq (d p.1) (d p.2.1) (hs _) (hs _) (ha _ _ hh.symm)
  unfold bivector
  cases p.2.2 <;> simp [he]

omit [Algebra ℝ A] in
theorem spinFactors_commute (d : Index → A)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) :
    (spinFactors d i j).Pairwise Commute := by
  apply List.pairwise_map.mpr
  apply (allPairs_certificate i j h).2.2.imp
  intro p q hd
  have hc := disjoint_pair_commutes d ha hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  show Commute (bivector d p) (bivector d q)
  unfold bivector
  cases p.2.2 <;> cases q.2.2 <;> simp [hc, hc.neg_left, hc.neg_right]

theorem spin_add (d : Index → A) (hs : ∀ p, d p*d p=1)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) (s t : ℝ) :
    spinAction d i j (s+t) = spinAction d i j s * spinAction d i j t :=
  action_add _ (spinFactors_commute d ha i j h) (spinFactors_sq d hs ha i j h) s t

theorem spin_full (d : Index → A)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) :
    spinAction d i j (2*Real.pi) = volume d := by
  rw [spinAction, action_full]
  unfold spinFactors allPairs colorPairs volume
  simp only [List.map_append, List.map_map, List.prod_append]
  change (factors (fun p => d (0,p)) (pairList i j)).prod *
    (factors (fun p => d (1,p)) (pairList i j)).prod *
    (factors (fun p => d (2,p)) (pairList i j)).prod = _
  rw [exact_plane_volume _ (fun p q hpq => ha _ _ (fun h => hpq (congrArg Prod.snd h))) i j h,
      exact_plane_volume _ (fun p q hpq => ha _ _ (fun h => hpq (congrArg Prod.snd h))) i j h,
      exact_plane_volume _ (fun p q hpq => ha _ _ (fun h => hpq (congrArg Prod.snd h))) i j h]

theorem spin_double_full (d : Index → A) (i j : Fin 9) (h : i < j) :
    spinAction d i j (4*Real.pi) = 1 := by
  rw [spinAction, action_double_full, spinFactors, List.length_map,
    (allPairs_certificate i j h).1]
  norm_num

theorem spin_periodic (d : Index → A) (hs : ∀ p, d p*d p=1)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) (t : ℝ) :
    spinAction d i j (t+4*Real.pi) = spinAction d i j t := by
  rw [spin_add d hs ha i j h, spin_double_full d i j h, mul_one]

variable [StarRing A] [StarModule ℝ A]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem spinFactors_star (d : Index → A) (hst : ∀ p, star (d p) = d p)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (i j : Fin 9) (h : i < j) :
    ∀ K ∈ spinFactors d i j, star K = -K := by
  intro K hK
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hK
  have hh := (allPairs_certificate i j h).2.1 p hp
  have he := ha p.2.1 p.1 hh.symm
  unfold bivector
  cases p.2.2 <;> simp [star_mul, hst, he]

theorem spin_unitary (d : Index → A) (hs : ∀ p, d p*d p=1)
    (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p))
    (hst : ∀ p, star (d p) = d p)
    (i j : Fin 9) (h : i < j) (t : ℝ) :
    spinAction d i j t * star (spinAction d i j t) = 1 ∧
    star (spinAction d i j t) * spinAction d i j t = 1 :=
  action_unitary _ (spinFactors_commute d ha i j h) (spinFactors_sq d hs ha i j h)
    (spinFactors_star d hst ha i j h) t

#print axioms allPairs_certificate
#print axioms spinFactors_sq
#print axioms spinFactors_commute
#print axioms spin_add
#print axioms spin_full
#print axioms spin_double_full
#print axioms spin_periodic
#print axioms spinFactors_star
#print axioms spin_unitary
end
end FCP.BMNFinite
