import CoreRate
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum
variable {M : AlgebraData 2} (G : M.GaugeData)
def angular (i j : SpaceIndex) (h : i < j) : Module.End ℂ G.invariantCore where
  toFun f := Complex.I • (⟨coreRate i j M f.val,rate_invariant i j G h f⟩ : G.invariantCore)
  map_add' f k := by
    apply Subtype.ext
    change Complex.I • coreRate i j M (f.val+k.val) = _
    rw [map_add,smul_add]
    rfl
  map_smul' z f := by
    apply Subtype.ext
    change Complex.I • coreRate i j M (z • f.val) = _
    rw [map_smul,smul_comm]
    rfl

theorem same_rate (i j a b : SpaceIndex) (h : i < j) (k : a < b) (f : G.invariantCore)
    (he : ∀ t, physicalRotation G i j h t f = physicalRotation G a b k t f) :
    angular G i j h f = angular G a b k f := by
  have eq : coreRate i j M f.val = coreRate a b M f.val := by
    apply DFunLike.ext
    intro x
    have e : (fun t => combined i j M h t f.val x) =
        fun t => combined a b M k t f.val x := by
      funext t
      exact congrArg (fun v : G.invariantCore => v.val x) (he t)
    have d := smooth_velocity i j M h f.val x
    rw [e] at d
    exact d.unique (smooth_velocity a b M k f.val x)
  exact Subtype.ext (congrArg (fun u : SmoothCore 2 => Complex.I • u) eq)

theorem weight (i j : SpaceIndex) (h : i < j) (f : G.invariantCore) (k : ℝ)
    (he : ∀ t : ℝ, physicalRotation G i j h t f =
      Complex.exp ((t : ℂ) * (-Complex.I * k)) • f) :
    angular G i j h f = (k : ℂ) • f := by
  have eq : coreRate i j M f.val = (-Complex.I * k) • f.val := by
    apply DFunLike.ext
    intro x
    have e : (fun t => combined i j M h t f.val x) =
        fun t : ℝ => Complex.exp ((t : ℂ) * (-Complex.I * k)) • f.val x := by
      funext t
      exact congrArg (fun v : G.invariantCore => v.val x) (he t)
    have d := smooth_velocity i j M h f.val x
    rw [e] at d
    apply d.unique
    simpa using! (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const
      (-Complex.I * k)).cexp.smul_const (f.val x))
  apply Subtype.ext
  change Complex.I • coreRate i j M f.val = (k : ℂ) • f.val
  rw [eq,smul_smul,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
#print axioms angular
#print axioms same_rate
#print axioms weight
end
end FCP.BMNFinite
