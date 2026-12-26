import FarTrial
import FullRotations
import Reducing
import Wave

/-! LOCAL CANDIDATE, not qualified. Obligation W3, the part in the model: how rotations act on `h f` for an invariant `f`, the gauge invariance of `p`, and the norm of `h f` from below. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.Rotated
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
open private orbitalIsometry pairedRotationL2_ae orbitalMatrix from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action

local notation "avg" => pairedRotationHaarProjection
local notation "Smooth" => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The rotated coordinates: `(turn R x)_{kC} = Σ_l R_{lk} x_{lC}`. -/
def turn (R : Matrix SpaceIndex SpaceIndex ℝ) (x : Boson 2) : Boson 2 := WithLp.toLp 2 fun q => ∑ l : SpaceIndex, R l q.1 * x (l, q.2)

theorem turn_apply (R : Matrix SpaceIndex SpaceIndex ℝ) (x : Boson 2) (k : SpaceIndex) (C : ColorIndex 2) : turn R x (k, C) = ∑ l : SpaceIndex, R l k * x (l, C) := rfl

theorem isometry_eq (a : unitary (Matrix SpaceIndex SpaceIndex ℝ)) (x : Boson 2) : orbitalIsometry a x = turn (a : Matrix SpaceIndex SpaceIndex ℝ) x := by
  change (Matrix.toEuclideanCLM (n := SpaceIndex × ColorIndex 2) (𝕜 := ℝ)) (orbitalMatrix (a : Matrix SpaceIndex SpaceIndex ℝ)) x = _
  ext q
  obtain ⟨k, C⟩ := q
  change ((orbitalMatrix (a : Matrix SpaceIndex SpaceIndex ℝ)).mulVec x.ofLp) (k, C) = _
  rw [turn_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single C]
  · unfold orbitalMatrix; simp [Matrix.blockDiagonal_apply]
  · intro D _ hD
    unfold orbitalMatrix; simp [Matrix.blockDiagonal_apply, hD.symm]
  · intro hC; exact absurd (Finset.mem_univ C) hC

theorem turn_smooth (R : Matrix SpaceIndex SpaceIndex ℝ) : Smooth (turn R) := by
  unfold turn; fun_prop

/-- An element of the rotation group, on states. -/
abbrev act (g : PairedRotationGroup) : FullL2 2 →L[ℂ] FullL2 2 := pairedRotationAction g
/-- Its rotation of space. -/
abbrev space (g : PairedRotationGroup) : Matrix SpaceIndex SpaceIndex ℝ := ((g : RotationAmbient).1 : Matrix SpaceIndex SpaceIndex ℝ)

theorem fixed_all {v : FullL2 2} (h : avg v = v) (g : PairedRotationGroup) : act g v = v := by
  have := pairedRotationHaarProjection_mem_fixed v
  rw [h] at this; exact this g

/-- **Rotations of `h f`.** If `f` is invariant, only `h` is rotated. -/
theorem act_mul (g : PairedRotationGroup) {h : Boson 2 → ℂ} (hh : Smooth h) {f : SmoothCore 2} (hf : act g (coreToL2 f) = coreToL2 f) :
    act g (coreToL2 (smoothMultiplier h hh f)) = coreToL2 (smoothMultiplier (fun x => h (turn (space g) x)) (hh.comp (turn_smooth _)) f) := by
  apply Lp.ext
  have hq := (orbitalIsometry (g : RotationAmbient).1).measurePreserving.quasiMeasurePreserving
  have h1 := pairedRotationL2_ae (g : RotationAmbient) (coreToL2 (smoothMultiplier h hh f))
  have h2 := pairedRotationL2_ae (g : RotationAmbient) (coreToL2 f)
  have h3 := (coreToL2_ae (smoothMultiplier h hh f)).comp_tendsto hq.tendsto_ae
  have h4 := (coreToL2_ae f).comp_tendsto hq.tendsto_ae
  have h5 := coreToL2_ae (smoothMultiplier (fun x => h (turn (space g) x)) (hh.comp (turn_smooth _)) f)
  have h6 := coreToL2_ae f
  have h7 : (pairedRotationL2 (g : RotationAmbient) (coreToL2 f) : Boson 2 → Fermion 2) = (coreToL2 f : Boson 2 → Fermion 2) := congrArg (fun v : FullL2 2 => (v : Boson 2 → Fermion 2)) hf
  filter_upwards [h1, h2, h3, h4, h5, h6] with x k1 k2 k3 k4 k5 k6
  change (pairedRotationL2 (g : RotationAmbient) (coreToL2 (smoothMultiplier h hh f)) : Boson 2 → Fermion 2) x = _
  simp only [Function.comp] at k3 k4
  rw [k1, k3, k5, smoothMultiplier_apply, smoothMultiplier_apply, map_smul, ← k4, ← k2, h7, k6, isometry_eq]

/-! ### Gauge invariance. -/

open FCP.BFSSFixed52 FCP.BFSSFixed52ActualCoreBinding in
theorem p_gauge (a b : Fin 9) (g : GaugeGroup 2) (x : Boson 2) : Wave.p a b (pairedGaugeData.boson g x) = Wave.p a b x := by
  have hc := actualColor_coordinates g x
  have hw : ∀ A : Fin 3, Wave.w a b (pairedGaugeData.boson g x) A = ∑ C : Fin 3, (actualColor g A C : ℂ) * Wave.w a b x C := fun A => by
    have h1 : (pairedGaugeData.boson g x) (a, A) = ∑ C : Fin 3, actualColor g A C * x (a, C) := hc a A
    have h2 : (pairedGaugeData.boson g x) (b, A) = ∑ C : Fin 3, actualColor g A C * x (b, C) := hc b A
    unfold Wave.w
    rw [h1, h2]; push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun C _ => by ring
  have ho : ∀ C D : Fin 3, ∑ A : Fin 3, actualColor g A C * actualColor g A D = if C = D then 1 else 0 := actualColor_column g
  unfold Wave.p
  simp only [hw, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun C _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h3 : ∀ D : Fin 3, ∑ A : Fin 3, (actualColor g A C : ℂ) * Wave.w a b x C * ((actualColor g A D : ℂ) * Wave.w a b x D) = if C = D then Wave.w a b x C * Wave.w a b x D else 0 := fun D => by
    have h4 : ∑ A : Fin 3, (actualColor g A C : ℂ) * (actualColor g A D : ℂ) = if C = D then 1 else 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (ho C D)
      push_cast at this; rw [this]; split_ifs <;> simp
    calc _ = (∑ A : Fin 3, (actualColor g A C : ℂ) * (actualColor g A D : ℂ)) * (Wave.w a b x C * Wave.w a b x D) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ => by ring
      _ = _ := by rw [h4]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun D _ => h3 D, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ C)]

theorem h_smooth (a b : Fin 9) (m : ℕ) : Smooth (Wave.h a b m : Boson 2 → ℂ) := Wave.h_smooth a b m

/-- `h f` is gauge invariant. -/
theorem mul_invariant (a b : Fin 9) (m : ℕ) {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) : smoothMultiplier (Wave.h a b m) (h_smooth a b m) f ∈ pairedGaugeData.invariantCore :=
  FCP.Approximation.mem_invariantCore _ fun g x => by
    rw [smoothMultiplier_apply, smoothMultiplier_apply, map_smul]
    have h1 : f (pairedGaugeData.boson g x) = pairedGaugeData.fermion g (f x) := pairedGaugeData.invariantCore_equivariant ⟨f, hf⟩ g x
    rw [h1]; congr 1
    unfold Wave.h; rw [p_gauge]

#print axioms act_mul
#print axioms p_gauge
#print axioms mul_invariant
end
end FCP.Rotated
