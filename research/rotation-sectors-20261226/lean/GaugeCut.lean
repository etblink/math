import OddBound
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSUGC1FullCoreGaugeAction

/-! LOCAL CANDIDATE, not qualified. Obligation D5 of `PROOF_OBLIGATION_ODD`, colour transport.

For a gauge-invariant `f` and a cut-off `χ`, the gauge action takes `χ f` to `χ' f` with `χ'(g x) = χ(x)`, and the charge form does not change. So a cone about any colour direction may be replaced by the cone about a coordinate axis, for the same `f`. Rotation generators do not enter. -/
set_option autoImplicit false

namespace FCP.GaugeCut
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSUGC1

section General
variable {N : ℕ} (A : AlgebraData N) (G : A.GaugeData)

theorem action_norm (g : GaugeGroup N) (f : SmoothCore N) : ‖coreToL2 (core_action A G g f)‖ ^ 2 = ‖coreToL2 f‖ ^ 2 := by
  rw [coreToL2_norm_sq, coreToL2_norm_sq]
  have h1 : ∀ x, ‖core_action A G g f x‖ ^ 2 = ‖f (G.boson g⁻¹ x)‖ ^ 2 := fun x => by rw [core_action_apply, LinearIsometryEquiv.norm_map]
  simp only [h1]
  exact (G.boson g⁻¹).measurePreserving.integral_comp (G.boson g⁻¹).toHomeomorph.measurableEmbedding fun x => ‖f x‖ ^ 2

/-- The charge form is invariant under the gauge action, on every core function. -/
theorem form_action (g : GaugeGroup N) (f : SmoothCore N) : A.coreForm (core_action A G g f) = A.coreForm f := by
  unfold AlgebraData.coreForm
  refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  rw [core_action_commutes, action_norm]

/-- **Only the cut-off moves.** -/
theorem action_cut (g : GaugeGroup N) {f : SmoothCore N} (hf : ∀ x, f (G.boson g x) = G.fermion g (f x)) (χ χ' : Boson N → ℝ) (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ') (hc : ∀ x, χ' (G.boson g x) = χ x) :
    core_action A G g (realCutoff χ h f) = realCutoff χ' h' f := by
  apply DFunLike.ext; intro x
  obtain ⟨y, rfl⟩ := (G.boson g).surjective x
  rw [core_action_related]
  change G.fermion g ((χ y : ℂ) • f y) = (χ' (G.boson g y) : ℂ) • f (G.boson g y)
  rw [map_smul, hc, hf]

theorem form_cut (g : GaugeGroup N) {f : SmoothCore N} (hf : ∀ x, f (G.boson g x) = G.fermion g (f x)) (χ χ' : Boson N → ℝ) (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ') (hc : ∀ x, χ' (G.boson g x) = χ x) :
    A.coreForm (realCutoff χ h f) = A.coreForm (realCutoff χ' h' f) := by
  rw [← action_cut A G g hf χ χ' h h' hc, form_action]

theorem moment_cut (g : GaugeGroup N) {f : SmoothCore N} (hf : ∀ x, f (G.boson g x) = G.fermion g (f x)) (χ χ' : Boson N → ℝ) (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ') (hc : ∀ x, χ' (G.boson g x) = χ x) :
    ∫ x, ‖x‖ * ‖realCutoff χ h f x‖ ^ 2 = ∫ x, ‖x‖ * ‖realCutoff χ' h' f x‖ ^ 2 := by
  have h3 := (G.boson g).measurePreserving.integral_comp (G.boson g).toHomeomorph.measurableEmbedding fun x => ‖x‖ * ‖realCutoff χ' h' f x‖ ^ 2
  rw [← h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ‖x‖ * ‖(χ x : ℂ) • f x‖ ^ 2 = ‖G.boson g x‖ * ‖(χ' (G.boson g x) : ℂ) • f (G.boson g x)‖ ^ 2
  rw [hc, hf, LinearIsometryEquiv.norm_map, norm_smul, norm_smul, LinearIsometryEquiv.norm_map]
end General

/-! ### The colour element that carries a unit vector to the first axis. -/
open FCP.ValleyForm FCP.HalfTurnPhase FCP.ColourNet
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- The first colour axis. -/
abbrev e₀ : Fin 3 → ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ) 0

theorem along_e₀ (x : Boson 2) (i : Fin 9) : along e₀ x i = x (i, (0 : Fin 3)) := by
  change ∑ b : Fin 3, x (i, b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 b = _
  rw [Finset.sum_eq_single (0 : Fin 3) (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), mul_zero]) (by simp), Matrix.one_apply_eq, mul_one]

theorem to_axis_pos (n : Fin 3 → ℝ) (hn : ∑ b, n b ^ 2 = 1) (h0 : 0 ≤ n 0) : ∃ g : GaugeGroup 2, ∀ x, along e₀ ((G).boson g x) = along n x := by
  have hp : 0 < 2 * (1 + n 0) := by linarith
  have hs := Real.sq_sqrt hp.le
  let m : Fin 3 → ℝ := fun b => (n b + if b = 0 then 1 else 0) / √(2 * (1 + n 0))
  have hq' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by rw [← hn, Fin.sum_univ_three]
  have hm : ∑ b, m b ^ 2 = 1 := by
    simp only [m, div_pow, hs, ← Finset.sum_div, Fin.sum_univ_three]
    rw [div_eq_one_iff_eq hp.ne']; simp; linarith
  refine ⟨⟨FCP.Transport.half m, FCP.Transport.half_mem hm⟩, fun x => ?_⟩
  apply PiLp.ext; intro i
  rw [along_e₀]
  refine (FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates _ x i (0 : Fin 3)).trans ?_
  change ∑ b : Fin 3, FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨FCP.Transport.half m, FCP.Transport.half_mem hm⟩ 0 b * x (i, b) = ∑ b, x (i, b) * n b
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FCP.Transport.half_adjoint hm]
  have h4 : 1 + n 0 ≠ 0 := by linarith
  have h3 : 2 * m 0 * m b = n b + if b = 0 then 1 else 0 := by
    simp only [m, ite_true]
    rw [mul_assoc, div_mul_div_comm, ← sq, hs]
    field_simp; ring
  rw [h3]; simp only [eq_comm (a := (0 : Fin 3))]; ring

/-- Up to sign, every unit colour vector is carried to the first axis. -/
theorem to_axis (n : Fin 3 → ℝ) (hn : ∑ b, n b ^ 2 = 1) : ∃ g : GaugeGroup 2, ∀ x, ‖along e₀ ((G).boson g x)‖ = ‖along n x‖ := by
  by_cases h0 : 0 ≤ n 0
  · obtain ⟨g, h⟩ := to_axis_pos n hn h0
    exact ⟨g, fun x => by rw [h]⟩
  · obtain ⟨g, h⟩ := to_axis_pos (-n) (by simpa using hn) (by simp; linarith)
    exact ⟨g, fun x => by rw [h, along_neg]⟩

/-- The half-turns about heavy axes reverse the first colour. -/
theorem reverse {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (x : Boson 2) : ‖along e₀ ((G).boson (FCP.GaugeHalfTurn.element 0 h) x)‖ = ‖along e₀ x‖ := by
  have e : along e₀ ((G).boson (FCP.GaugeHalfTurn.element 0 h) x) = -along e₀ x := by
    apply PiLp.ext; intro i
    rw [along_e₀, PiLp.neg_apply, along_e₀]
    refine (FCP.OddComponent.gauge_coordinates 0 h x i 0).trans ?_
    have h0 : axis 0 u v 0 = 0 := axis_frozen 0 u v
    simp only [turnMatrix, h0, mul_zero, zero_mul, zero_sub, neg_mul, ite_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [e, norm_neg]

#print axioms form_cut
#print axioms moment_cut
#print axioms to_axis
#print axioms reverse
end
end FCP.GaugeCut
