import Table
import Mathlib.Analysis.Real.Sqrt
namespace FCP.BMNFinite
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (i j : Fin 9) (d : Fin 16 → A)
def entry (p : Fin 16) : A :=
  (coeff i j p : ℝ) • (d p * d (partner i j p))
def upper (p : Fin 16) : A :=
  if p < partner i j p then entry i j d p else 0
def term (r : Fin 16 × Fin 16 × Bool) : A :=
  let v := (Real.sqrt 2 • d r.1) * (Real.sqrt 2 • d r.2.1)
  if r.2.2 then -v else v

theorem upper_sum (h : i < j) :
    ((pairList i j).map (term d)).sum = ∑ p, (upper i j d p + upper i j d p) := by
  have aux (L : List (Fin 16)) :
      ((L.filterMap fun p => if p < partner i j p then
        some (p,partner i j p,decide (coeff i j p < 0)) else none).map (term d)).sum =
      (L.map fun p => upper i j d p + upper i j d p).sum := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.filterMap_cons,List.map_cons,List.sum_cons]
      by_cases a : p < partner i j p
      · simp only [a,ite_true]
        simp only [List.map_cons,List.sum_cons,ih]
        congr 1
        rcases (table_entries i j h p).2.2.1 with e|e <;>
          simp [term,upper,a,entry,e,smul_smul,
            Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),two_smul]
      · simp only [a,ite_false]
        simpa [upper,a] using ih
  rw [pairList,aux,← List.sum_toFinset _ (List.nodup_finRange 16)]
  simp

theorem ordered (h : i < j) (ha : ∀ p q, p ≠ q → d p*d q = -(d q*d p)) :
    ((pairList i j).map (term d)).sum =
      ∑ p, ∑ q : Fin 16, (if partner i j p = q then (coeff i j p : ℝ) else 0) • (d p*d q) := by
  let e : Equiv.Perm (Fin 16) := ⟨partner i j,partner i j,
    fun p => (table_entries i j h p).1,fun p => (table_entries i j h p).1⟩
  rw [upper_sum i j d h,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [← Equiv.sum_comp e (upper i j d)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (partner i j p)]
  · obtain ⟨inv,ne,_,sg⟩ := table_entries i j h p
    change upper i j d p + upper i j d (partner i j p) = _
    rcases lt_or_gt_of_ne ne with a|a
    · simp [upper,inv,a,not_lt.mpr a.le,entry,sg,ha _ _ ne]
    · simp [upper,inv,a,not_lt.mpr a.le,entry]
  · intro q _ hq
    simp [Ne.symm hq]
  · simp
#print axioms upper_sum
#print axioms ordered
end
end FCP.BMNFinite
