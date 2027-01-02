import GaugeSpin
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
variable (B : Boson 2 ≃ₗᵢ[ℝ] Boson 2) (F : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)

def constraint : FullL2 2 →ₗ[ℂ] FullL2 2 :=
  Lp.compMeasurePreservingₗ ℂ B B.measurePreserving -
  ContinuousLinearMap.compLpₗ 2 (MeasureTheory.volume : Measure (Boson 2))
    F.toContinuousLinearEquiv.toContinuousLinearMap

theorem constraint_iff (f : SmoothCore 2) :
    constraint B F (coreToL2 f) = 0 ↔ ∀ x, f (B x) = F (f x) := by
  have hb := Lp.coeFn_compMeasurePreserving (coreToL2 f) B.measurePreserving
  have hf := ContinuousLinearMap.coeFn_compLp
    F.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f)
  have ha := (coreToL2_ae f).comp_tendsto B.measurePreserving.quasiMeasurePreserving.tendsto_ae
  rw [constraint,LinearMap.sub_apply,sub_eq_zero,Lp.ext_iff]
  constructor
  · intro he
    have e : (fun x => f (B x)) =ᵐ[MeasureTheory.volume] (fun x => F (f x)) := by
      filter_upwards [hb,hf,ha,coreToL2_ae f,he] with y b c a v z
      exact a.symm.trans (b.symm.trans (z.trans (c.trans (congrArg F v))))
    exact congrFun ((Continuous.ae_eq_iff_eq MeasureTheory.volume
      (f.continuous.comp B.continuous) (F.continuous.comp f.continuous)).mp e)
  · intro he
    filter_upwards [hb,hf,ha,coreToL2_ae f] with y b c a v
    exact b.trans (a.trans ((he y).trans ((congrArg F v.symm).trans c.symm)))

theorem preserve (M : AlgebraData 2) (i j : Fin 9) (h : i < j) (t : ℝ)
    (C : Row →ₗ[ℝ] Row) (hb : ∀ x k, row (B x) k = C (row x k))
    (U : Fin 3 → Fin 3 → ℂ)
    (hu : ∀ b e, ∑ a, U b a * U e a = if b = e then 1 else 0)
    (hd : ∀ a p v, F (M.theta p a v) = ∑ b, U b a • M.theta p b (F v))
    (f : SmoothCore 2) (hf : constraint B F (coreToL2 f) = 0) :
    constraint B F (coreToL2 (combined i j M h t f)) = 0 := by
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : ∀ a p, T * M.theta p a = ∑ b, U b a • (M.theta p b * T) := by
    intro a p
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact hd a p v
  have hs := spin_gauge M T U hu hm i j h t
  apply (constraint_iff B F _).mpr
  apply combined_equivariant i j M h t B C F hb _ f ((constraint_iff B F f).mp hf)
  intro v
  exact DFunLike.congr_fun hs.eq.symm v
#print axioms constraint_iff
#print axioms preserve
end
end FCP.BMNFinite
