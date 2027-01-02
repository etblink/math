import Joint
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum Real
variable (i j : Fin 9)
def rot (t : ℝ) (x : Boson 2) : Boson 2 :=
  WithLp.toLp 2 fun p =>
    if p.1 = i then cos t * x (i,p.2) - sin t * x (j,p.2)
    else if p.1 = j then sin t * x (i,p.2) + cos t * x (j,p.2)
    else x p

theorem rot_zero (x : Boson 2) : rot i j 0 x = x := by
  ext ⟨k,c⟩
  by_cases a : k = i
  · subst k; simp [rot]
  by_cases b : k = j
  · subst k; simp [rot,a]
  simp [rot,a,b]

theorem rot_add (h : i < j) (s t : ℝ) (x : Boson 2) :
    rot i j (s+t) x = rot i j t (rot i j s x) := by
  ext ⟨k,c⟩
  by_cases a : k = i
  · subst k; simp [rot,h.ne.symm,cos_add,sin_add]; ring
  by_cases b : k = j
  · subst k; simp [rot,h.ne.symm,cos_add,sin_add]; ring
  simp [rot,a,b]

def orb (h : i < j) (t : ℝ) : Boson 2 ≃L[ℝ] Boson 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := rot i j t
    invFun := rot i j (-t)
    left_inv := fun x => by rw [← rot_add i j h,add_neg_cancel,rot_zero]
    right_inv := fun x => by rw [← rot_add i j h,neg_add_cancel,rot_zero]
    map_add' := by
      intro x y
      ext ⟨k,c⟩
      simp [rot]
      split_ifs <;> ring
    map_smul' := by
      intro r x
      ext ⟨k,c⟩
      simp [rot]
      split_ifs <;> ring }

theorem rot_turn (x : Boson 2) : rot i j (2*π) x = x := by
  ext ⟨k,c⟩
  by_cases a : k = i
  · subst k; simp [rot]
  by_cases b : k = j
  · subst k; simp [rot,a]
  simp [rot,a,b]

def pull (h : i < j) (t : ℝ) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 where
  toFun f := {
    toFun := fun x => f (orb i j h t x)
    contDiff' := f.contDiff.comp (orb i j h t).contDiff
    hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (orb i j h t).toHomeomorph
    tsupport_subset' := by intro x hx; trivial }
  map_add' _ _ := by apply DFunLike.ext; intro x; rfl
  map_smul' _ _ := by apply DFunLike.ext; intro x; rfl

def combined (M : AlgebraData 2) (h : i < j) (t : ℝ) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  (TestFunction.postcompCLM (sourceSpin M i j t)).toLinearMap.comp (pull i j h t)

variable (M : AlgebraData 2) (h : i < j)
theorem combined_apply (t : ℝ) (f : SmoothCore 2) (x : Boson 2) :
    combined i j M h t f x = sourceSpin M i j t (f (rot i j t x)) := rfl

theorem combined_add (s t : ℝ) (f : SmoothCore 2) :
    combined i j M h (s+t) f = combined i j M h s (combined i j M h t f) := by
  apply DFunLike.ext
  intro x
  simp only [combined_apply,rot_add i j h,sourceSpin_add M i j h,mul_apply_eq_comp]

theorem combined_zero (f : SmoothCore 2) : combined i j M h 0 f = f := by
  apply DFunLike.ext
  intro x
  rw [combined_apply,rot_zero,sourceSpin,spinAction,action_zero]
  rfl

theorem combined_turn (ht : M.theta = FCP.BFSSSU2GaugeG1A.pairedTheta)
    (f : SmoothCore 2) (x : Boson 2) :
    combined i j M h (2*π) f x = parity24 (f x) := by
  rw [combined_apply,rot_turn,paired_turn M ht i j h]

theorem combined_odd (ht : M.theta = FCP.BFSSSU2GaugeG1A.pairedTheta)
    (f : SmoothCore 2) (hf : ∀ x, parity24 (f x) = -f x) (t : ℝ) :
    combined i j M h (t+2*π) f = -combined i j M h t f := by
  have e : combined i j M h (2*π) f = -f := by
    apply DFunLike.ext
    intro x
    rw [combined_turn i j M h ht,hf]
    rfl
  rw [combined_add,e,map_neg]
#print axioms combined_add
#print axioms combined_zero
#print axioms combined_turn
#print axioms combined_odd
end
end FCP.BMNFinite
