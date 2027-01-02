import Velocity
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
variable (i j : SpaceIndex)
theorem vel_sum (h : i < j) (x : Boson 2) :
    vel i j x = ∑ c : ColorIndex 2,
      (x (i,c) • EuclideanSpace.single (j,c) (1:ℝ) -
       x (j,c) • EuclideanSpace.single (i,c) (1:ℝ)) := by
  ext ⟨k,b⟩
  have eval (w : ColorIndex 2 → Boson 2) :
      (∑ c, w c) (k,b) = ∑ c, w c (k,b) :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) (k,b)) w Finset.univ
  rw [eval,Finset.sum_eq_single b]
  · by_cases a : k = i
    · subst k; simp [vel,EuclideanSpace.single,h.ne]
    by_cases l : k = j
    · subst k; simp [vel,EuclideanSpace.single,h.ne.symm]
    simp [vel,EuclideanSpace.single,a,l]
  · intro c _ hc
    simp [EuclideanSpace.single,Ne.symm hc]
  · simp

def coreRate (M : AlgebraData 2) : Module.End ℂ (SmoothCore 2) :=
  (TestFunction.postcompCLM ((1/4:ℝ) • (spinFactors (sourceMajorana M) i j).sum : Op)).toLinearMap +
  ∑ c : ColorIndex 2, ((position i c).comp (coordinateDerivative j c) -
    (position j c).comp (coordinateDerivative i c))

theorem coreRate_apply (M : AlgebraData 2) (h : i < j) (f : SmoothCore 2) (x : Boson 2) :
    coreRate i j M f x = rate i j M f x := by
  unfold coreRate rate
  rw [vel_sum i j h,map_sum]
  simp only [map_sub,map_smul,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.sub_apply,
    LinearMap.comp_apply]
  let E : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun u => u x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ev (u : ColorIndex 2 → SmoothCore 2) :
      (∑ c, u c) x = ∑ c, u c x := map_sum E u Finset.univ
  have plus (u v : SmoothCore 2) : (u+v) x = u x + v x := rfl
  have minus (u v : SmoothCore 2) : (u-v) x = u x - v x := rfl
  have aux (a b : SpaceIndex) (c : ColorIndex 2) :
      position a c (coordinateDerivative b c f) x =
        x (a,c) • fderiv ℝ (f : Boson 2 → Fermion 2) x (EuclideanSpace.single (b,c) 1) := by
    change (x (a,c) : ℂ) • coordinateDerivative b c f x = _
    rw [coordinateDerivative_apply,Complex.coe_smul]
  rw [plus,ev]
  simp only [minus,aux]
  rfl

theorem rate_invariant {M : AlgebraData 2} (G : M.GaugeData) (h : i < j)
    (f : G.invariantCore) : coreRate i j M f.val ∈ G.invariantCore := by
  apply (physical_iff G _).mpr
  intro g
  apply (constraint_iff _ _ _).mpr
  intro x
  rw [coreRate_apply i j M h,coreRate_apply i j M h]
  have e : (fun t => combined i j M h t f.val (G.boson g x)) =
      fun t => G.fermion g (combined i j M h t f.val x) := by
    funext t
    exact (constraint_iff _ _ _).mp ((physical_iff G _).mp
      (invariant_rotation G i j h t f.val f.prop) g) x
  have a := combined_velocity i j M h f.val (G.boson g x)
  rw [e] at a
  exact a.unique (((G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (combined_velocity i j M h f.val x))

theorem smooth_velocity (M : AlgebraData 2) (h : i < j) (f : SmoothCore 2) (x : Boson 2) :
    HasDerivAt (fun t => combined i j M h t f x) (coreRate i j M f x) 0 := by
  rw [coreRate_apply i j M h]
  exact combined_velocity i j M h f x

theorem smooth_velocity_at (M : AlgebraData 2) (h : i < j) (f : SmoothCore 2)
    (x : Boson 2) (s : ℝ) :
    HasDerivAt (fun t => combined i j M h t f x)
      (coreRate i j M (combined i j M h s f) x) s := by
  have d := (smooth_velocity i j M h (combined i j M h s f) x).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const s) (by simp)
  simpa only [Function.comp_def,← combined_add,sub_add_cancel,one_smul] using! d
#print axioms vel_sum
#print axioms coreRate_apply
#print axioms rate_invariant
#print axioms smooth_velocity
#print axioms smooth_velocity_at
end
end FCP.BMNFinite
