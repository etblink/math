import ColorRows
namespace FCP.BMNFinite
open Real
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
theorem at_zero (L : List A) : HasDerivAt (action L) ((1/4 : ℝ) • L.sum) 0 := by
  induction L with
  | nil => simpa using! (hasDerivAt_const (0 : ℝ) (1 : A))
  | cons K L ih =>
    have hf : HasDerivAt (factor K) ((1/4 : ℝ) • K) 0 := by
      have d := (hasDerivAt_id' (0 : ℝ)).div_const 4
      simpa using! ((d.cos.smul_const (1:A)).add (d.sin.smul_const K))
    simpa [factor_zero,action_zero,smul_add] using! hf.mul ih

theorem finite_commute (L : List A) (hc : L.Pairwise Commute)
    (hq : ∀ K ∈ L, K*K = -1) (F : A) (hf : Commute F L.sum) (t : ℝ) :
    Commute F (action L t) := by
  let g := fun s : ℝ => action L s * F * action L (-s)
  have dz : HasDerivAt g 0 0 := by
    have d := at_zero L
    have dn := d.scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
    have e := (d.mul_const F).mul dn
    simpa [g, Function.comp_def, action_zero, smul_mul_assoc,mul_smul_comm,hf.eq] using! e
  have dg (s : ℝ) : HasDerivAt g 0 s := by
    have e := ((dz.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (by simp)).const_mul
      (action L s)).mul_const (action L (-s))
    have he : (fun x => action L s * g (x-s) * action L (-s)) = g := by
      funext x
      unfold g
      rw [← mul_assoc,← mul_assoc,← action_add L hc hq,show s+(x-s)=x by ring,
        mul_assoc _ (action L (-(x-s))),← action_add L hc hq,show -(x-s)+ -s= -x by ring]
    simpa only [Function.comp_def,he,smul_zero,mul_zero,zero_mul] using! e
  have he := is_const_of_deriv_eq_zero (fun s => (dg s).differentiableAt)
    (fun s => (dg s).deriv) t 0
  have eq : action L t * F * action L (-t) = F := by simpa [g,action_zero] using! he
  show F * action L t = action L t * F
  have e := congrArg (fun a => a * action L t) eq
  simpa only [mul_assoc,← action_add L hc hq,neg_add_cancel,action_zero,mul_one] using! e.symm
end FCP.BMNFinite
namespace FCP.BMNFinite
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (F : A) (d : Index → A) (U : Fin 3 → Fin 3 → ℂ)
variable (hu : ∀ b e, ∑ a, U b a * U e a = if b = e then 1 else 0)
variable (hd : ∀ a p, F * d (a,p) = ∑ b, U b a • (d (b,p) * F))
include hu hd
theorem contraction (p q : Fin 16) :
    Commute F (∑ a : Fin 3, d (a,p)*d (a,q)) := by
  show F * _ = _ * F
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [← mul_assoc F,hd,Finset.sum_mul,smul_mul_assoc]
  simp only [mul_assoc,hd,Finset.mul_sum,mul_smul_comm,smul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,hu]

theorem total (i j : Fin 9) : Commute F (spinFactors d i j).sum := by
  unfold spinFactors allPairs colorPairs
  simp only [List.map_append,List.sum_append,List.map_map]
  generalize pairList i j = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    have rearr (a b c d e f : A) : a+b+(c+d)+(e+f) = (a+c+e)+(b+d+f) := by abel
    rw [rearr]
    apply Commute.add_right _ ih
    have e := contraction F d U hu hd p.1 p.2.1
    rw [Fin.sum_univ_three] at e
    simp only [Function.comp_apply,bivector]
    cases p.2.2
    · exact e
    · simp only [signed_true,← neg_add]
      exact e.neg_right
end FCP.BMNFinite
namespace FCP.BMNFinite
open OAI.BFSSQuantum
theorem spin_gauge (M : AlgebraData 2) (F : Op) (U : Fin 3 → Fin 3 → ℂ)
    (hu : ∀ b e, ∑ a, U b a * U e a = if b = e then 1 else 0)
    (hd : ∀ a p, F * M.theta p a = ∑ b, U b a • (M.theta p b * F))
    (i j : Fin 9) (h : i < j) (t : ℝ) :
    Commute F (sourceSpin M i j t) := by
  apply finite_commute _ (spinFactors_commute _ (source_swap M) i j h)
    (spinFactors_sq _ (source_sq M) (source_swap M) i j h)
  apply total F (sourceMajorana M) U hu
  intro a p
  simp only [sourceMajorana,normal,theta,mul_smul_comm,smul_mul_assoc,hd,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _
#print axioms at_zero
#print axioms finite_commute
#print axioms contraction
#print axioms total
#print axioms spin_gauge
end FCP.BMNFinite
