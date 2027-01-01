import SourceDilation

/-! Pointwise-to-Hilbert equivariance and positive-coupling transport
using only the original Core and the checked literal dilation modules. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

/-- The exact L² equality used by GaugeCore, for each pair of isometries. -/
theorem coreToL2_equivariant_iff (f : SmoothCore N)
    (T : Boson N ≃ₗᵢ[ℝ] Boson N) (A : Fermion N ≃ₗᵢ[ℂ] Fermion N) :
    Lp.compMeasurePreservingₗ ℂ T T.measurePreserving (coreToL2 f) =
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f) ↔
      ∀ x : Boson N, f (T x) = A (f x) := by
  have hb := Lp.coeFn_compMeasurePreserving (coreToL2 f) T.measurePreserving
  have hf := ContinuousLinearMap.coeFn_compLp
    A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f)
  have ha := (coreToL2_ae f).comp_tendsto T.measurePreserving.quasiMeasurePreserving.tendsto_ae
  constructor
  · intro h
    have he := Lp.ext_iff.mp h
    have heq : (fun x => f (T x)) =ᵐ[volume] (fun x => A (f x)) := by
      filter_upwards [hb,hf,ha,coreToL2_ae f,he] with y hyb hyf hya hy hye
      exact hya.symm.trans (hyb.symm.trans (hye.trans (hyf.trans (congrArg A hy))))
    exact fun x => congrFun ((Continuous.ae_eq_iff_eq volume
      (f.continuous.comp T.continuous) (A.continuous.comp f.continuous)).mp heq) x
  · intro h
    apply Lp.ext_iff.mpr
    filter_upwards [hb,hf,ha,coreToL2_ae f] with y hyb hyf hya hy
    exact hyb.trans (hya.trans ((h y).trans ((congrArg A hy).symm.trans hyf.symm)))

theorem dilate_L2_equivariant (s : ℝ) (hs : 0 < s) (f : SmoothCore N)
    (T : Boson N ≃ₗᵢ[ℝ] Boson N) (A : Fermion N ≃ₗᵢ[ℂ] Fermion N)
    (h : Lp.compMeasurePreservingₗ ℂ T T.measurePreserving (coreToL2 f) =
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f)) :
    Lp.compMeasurePreservingₗ ℂ T T.measurePreserving (coreToL2 (dilate s hs f)) =
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 (dilate s hs f)) := by
  apply (coreToL2_equivariant_iff _ T A).mpr
  exact dilate_equivariant s hs f T.toLinearEquiv.toLinearMap A.toLinearEquiv.toLinearMap
    ((coreToL2_equivariant_iff f T A).mp h)

theorem positive_cube_root (h : ℝ) (hh : 0 < h) :
    ∃ s : ℝ, 0 < s ∧ s^3 = h := by
  refine ⟨h ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hh _, ?_⟩
  calc
    (h ^ (1 / 3 : ℝ)) ^ 3 = (h ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = h ^ ((1 / 3 : ℝ) * (3 : ℝ)) := (Real.rpow_mul hh.le _ _).symm
    _ = h := by norm_num

theorem all_positive_coupling_transport (M : AlgebraData N) (h m : ℝ) (hh : 0 < h)
    (w : SpinIndex → ℝ) (c : SpaceIndex → SpinIndex → ℂ) :
    ∃ (s : ℝ) (hs : 0 < s), s^3 = h ∧ ∀ f : SmoothCore N,
      weightedK M w (dilate s hs f) +
        (h : ℂ) • weightedV M w (dilate s hs f) +
        (m : ℂ) • linearField M c (dilate s hs f) =
      (s : ℂ) • dilate s hs (sourceAllSpinorCharge M w f +
        ((m/s^2 : ℝ) : ℂ) • linearField M c f) := by
  obtain ⟨s, hs, he⟩ := positive_cube_root h hh
  refine ⟨s, hs, he, ?_⟩
  intro f
  rw [← he]
  exact massive_source_transport M s m hs w c f

end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.coreToL2_equivariant_iff
#print axioms FCP.BMNDilation.dilate_L2_equivariant
#print axioms FCP.BMNDilation.positive_cube_root
#print axioms FCP.BMNDilation.all_positive_coupling_transport
