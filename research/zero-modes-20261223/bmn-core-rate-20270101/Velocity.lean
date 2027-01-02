import GaugeBind
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum Real
variable (i j : SpaceIndex)
def vel (x : Boson 2) : Boson 2 := WithLp.toLp 2 fun p =>
  if p.1 = i then -x (j,p.2) else if p.1 = j then x (i,p.2) else 0
def supportPlane (x : Boson 2) : Boson 2 := WithLp.toLp 2 fun p =>
  if p.1 = i ∨ p.1 = j then x p else 0

theorem rot_velocity (x : Boson 2) :
    HasDerivAt (fun t => rot i j t x) (vel i j x) 0 := by
  have e : (fun t => rot i j t x) =
      fun t => x + (cos t - 1) • supportPlane i j x + sin t • vel i j x := by
    funext t
    ext ⟨k,c⟩
    by_cases a : k = i
    · subst k; simp [rot,supportPlane,vel]; ring
    by_cases b : k = j
    · subst k; simp [rot,supportPlane,vel,a]; ring
    simp [rot,supportPlane,vel,a,b]
  rw [e]
  simpa using! (((hasDerivAt_const (0:ℝ) x).add
    (((hasDerivAt_cos 0).sub_const 1).smul_const (supportPlane i j x))).add
    ((hasDerivAt_sin 0).smul_const (vel i j x)))

theorem pull_velocity (f : SmoothCore 2) (x : Boson 2) :
    HasDerivAt (fun t => f (rot i j t x))
      (fderiv ℝ (f : Boson 2 → Fermion 2) x (vel i j x)) 0 := by
  have d := (f.contDiff.differentiable (by simp) x).hasFDerivAt
  have e : HasFDerivAt (f : Boson 2 → Fermion 2) (fderiv ℝ (f : Boson 2 → Fermion 2) x)
      (rot i j 0 x) := by rw [rot_zero]; exact d
  exact e.comp_hasDerivAt 0 (rot_velocity i j x)

def rate (M : AlgebraData 2) (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  ((1/4:ℝ) • (spinFactors (sourceMajorana M) i j).sum : Op) (f x) +
  fderiv ℝ (f : Boson 2 → Fermion 2) x (vel i j x)

theorem combined_velocity (M : AlgebraData 2) (h : i < j) (f : SmoothCore 2) (x : Boson 2) :
    HasDerivAt (fun t => combined i j M h t f x) (rate i j M f x) 0 := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fermion 2) (Fermion 2) ℝ ℝ
  have ds : HasDerivAt (sourceSpin M i j)
      ((1/4:ℝ) • (spinFactors (sourceMajorana M) i j).sum) 0 := at_zero _
  have dr := R.hasFDerivAt.comp_hasDerivAt 0 ds
  have e := dr.clm_apply (pull_velocity i j f x)
  have hz : sourceSpin M i j 0 = 1 := action_zero _
  simp only [Function.comp_apply, hz, rot_zero] at e
  exact e

theorem physical_velocity {M : AlgebraData 2} (G : M.GaugeData) (h : i < j)
    (f : G.invariantCore) (x : Boson 2) :
    HasDerivAt (fun t => (physicalRotation G i j h t f).val x) (rate i j M f.val x) 0 :=
  combined_velocity i j M h f.val x
#print axioms rot_velocity
#print axioms pull_velocity
#print axioms combined_velocity
#print axioms physical_velocity
end
end FCP.BMNFinite
