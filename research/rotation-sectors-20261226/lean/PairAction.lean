import TopWeight
import GenRot

/-! LOCAL CANDIDATE, not qualified. Obligation E3 of `PROOF_OBLIGATION_EVEN`: a finite-dimensional space of pairs of core functions that is stable under the rotation generators, acting on both entries, is stable under the original rotations of space, spin and fermions, for the whole closed group. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.PairAction
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.WeightRestriction FCP.TopWeight FCP.SliceTypeBound
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
local notation "M" => pairedAlgebraData

/-- Both values at a point. -/
def evs {N : ℕ} (x : Boson N) : SmoothCore N × SmoothCore N →ₗ[ℂ] Fermion N × Fermion N := (FCP.PlaneCovariance.ev x).prodMap (FCP.PlaneCovariance.ev x)

theorem keeps_pair {N : ℕ} (T : ℝ → SmoothCore N ≃ₗ[ℂ] SmoothCore N) (D : SmoothCore N →ₗ[ℂ] SmoothCore N) (h0 : ∀ f x, T 0 f x = f x) (hd : ∀ f x t, HasDerivAt (fun s => T s f x) (T t (D f) x) t)
    (W : Submodule ℂ (SmoothCore N × SmoothCore N)) [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, (D x.1, D x.2) ∈ W) (t : ℝ) {x : SmoothCore N × SmoothCore N} (hx : x ∈ W) : (T t x.1, T t x.2) ∈ W :=
  FCP.ModuleAction.keeps evs (fun _ _ h => Prod.ext (DFunLike.ext _ _ fun y => congrArg Prod.fst (h y)) (DFunLike.ext _ _ fun y => congrArg Prod.snd (h y))) (fun s => (T s).toLinearMap.prodMap (T s).toLinearMap) (D.prodMap D)
    (fun f => Prod.ext (DFunLike.ext _ _ (h0 f.1)) (DFunLike.ext _ _ (h0 f.2))) (fun f y s => (hd f.1 y s).prodMk (hd f.2 y s)) W hW t hx

theorem pair_mem {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Fin 9 → Fin 9 → Module.End ℂ V} {W : Submodule ℂ (V × V)} (hW : Stable (both J) (fun _ => True) W) {G : V → V} {i j : Fin 9} (hG : ∀ f, G f = Complex.I • J i j f) (x : V × V) (hx : x ∈ W) : (G x.1, G x.2) ∈ W := by
  rw [hG, hG]; exact W.smul_mem Complex.I (hW i j trivial trivial x hx)

/-- One plane rotation, on both entries. -/
theorem kept (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (W : Submodule ℂ (SmoothCore 2 × SmoothCore 2)) [FiniteDimensional ℂ W] (hW : Stable (both (rot M)) (fun _ => True) W) {x : SmoothCore 2 × SmoothCore 2} (hx : x ∈ W) :
    (pairedPlaneCoreAction i t x.1, pairedPlaneCoreAction i t x.2) ∈ W :=
  keeps_pair (pairedPlaneCoreAction i) (FCP.ZeroModeInvariance.gen i) (FCP.ZeroModeInvariance.action_zero i) (FCP.AllDirections.action_velocity i hi) W (pair_mem hW (FCP.GenRot.gen_rot i hi)) t hx

/-- Both entries as states. -/
def two : SmoothCore 2 × SmoothCore 2 →ₗ[ℂ] FullL2 2 × FullL2 2 := (coreToL2 (N := 2)).prodMap (coreToL2 (N := 2))

theorem two_step (s : PairedPlaneStep) (W : Submodule ℂ (SmoothCore 2 × SmoothCore 2)) [FiniteDimensional ℂ W] (hW : Stable (both (rot M)) (fun _ => True) W) {u : FullL2 2 × FullL2 2} (hu : u ∈ W.map two) :
    (pairedPlaneStepAction s u.1, pairedPlaneStepAction s u.2) ∈ W.map two := by
  obtain ⟨x, hx, rfl⟩ := hu
  change (pairedPlaneStepAction s (coreToL2 x.1), pairedPlaneStepAction s (coreToL2 x.2)) ∈ W.map two
  unfold pairedPlaneStepAction
  split_ifs
  · rw [pairedPlaneL2Action_symm_core, pairedPlaneL2Action_symm_core]
    have e : ∀ f : SmoothCore 2, (pairedPlaneCoreAction s.1.val s.2.1).symm f = pairedPlaneCoreAction s.1.val (-s.2.1) f := fun f => by
      rw [LinearEquiv.symm_apply_eq]
      refine DFunLike.ext _ _ fun y => ?_
      rw [← FCP.ZeroModeInvariance.action_add, add_neg_cancel, FCP.ZeroModeInvariance.action_zero]
    rw [e, e]
    exact ⟨_, kept s.1.val s.1.property (-s.2.1) W hW hx, rfl⟩
  · rw [pairedPlaneL2Action_core, pairedPlaneL2Action_core]
    exact ⟨_, kept s.1.val s.1.property s.2.1 W hW hx, rfl⟩

theorem two_word (w : List PairedPlaneStep) (W : Submodule ℂ (SmoothCore 2 × SmoothCore 2)) [FiniteDimensional ℂ W] (hW : Stable (both (rot M)) (fun _ => True) W) {u : FullL2 2 × FullL2 2} (hu : u ∈ W.map two) :
    (pairedPlaneWordAction w u.1, pairedPlaneWordAction w u.2) ∈ W.map two := by
  induction w with
  | nil => exact hu
  | cons s w ih => exact two_step s W hW ih

/-- **E3.** The whole closed group, on both entries. -/
theorem two_group (g : PairedRotationGroup) (W : Submodule ℂ (SmoothCore 2 × SmoothCore 2)) [FiniteDimensional ℂ W] (hW : Stable (both (rot M)) (fun _ => True) W) {u : FullL2 2 × FullL2 2} (hu : u ∈ W.map two) :
    (pairedRotationL2 (g : RotationAmbient) u.1, pairedRotationL2 (g : RotationAmbient) u.2) ∈ W.map two := by
  have hf : FiniteDimensional ℂ (W.map two) := Module.Finite.map _ _
  have hc : IsClosed ((W.map two : Submodule ℂ (FullL2 2 × FullL2 2)) : Set (FullL2 2 × FullL2 2)) := Submodule.closed_of_finiteDimensional _
  exact closure_minimal (by rintro _ ⟨w, rfl⟩; exact two_word w W hW hu) hc (pairedRotationL2_orbit_mem_wordClosure g u.1 u.2)

#print axioms two_group

/-- **Relations carry over.** Let `p ≠ 0` and `v` be core functions with the highest-weight equations of the same type, each in a finite-dimensional stable space. A linear relation between rotated copies of `p` holds for `v`. -/
theorem relation {w : ℂ} {p v : SmoothCore 2} (hp : FCP.OddLevel.HW (rot M) w p) (hv : FCP.OddLevel.HW (rot M) w v) (p0 : p ≠ 0) {F₁ F₂ : Submodule ℂ (SmoothCore 2)} (f1 : FiniteDimensional ℂ F₁) (f2 : FiniteDimensional ℂ F₂)
    (s1 : Stable (rot M) (fun _ => True) F₁) (s2 : Stable (rot M) (fun _ => True) F₂) (h1 : p ∈ F₁) (h2 : v ∈ F₂) {n : ℕ} (g : Fin n → PairedRotationGroup) (c : Fin n → ℂ) (h : ∑ j, c j • pairedRotationL2 (g j : RotationAmbient) (coreToL2 p) = 0) :
    ∑ j, c j • pairedRotationL2 (g j : RotationAmbient) (coreToL2 v) = 0 := by
  have hf := graph_finite f1 f2 s1 s2 h1 h2
  have hs : Stable (both (rot M)) (fun _ => True) (graph (rot M) p v) := generated_stable _ _ _
  have hm : (coreToL2 p, coreToL2 v) ∈ (graph (rot M) p v).map two := ⟨(p, v), mem_generated _ _ _ rfl, rfl⟩
  have h3 : ∑ j, c j • (pairedRotationL2 (g j : RotationAmbient) (coreToL2 p), pairedRotationL2 (g j : RotationAmbient) (coreToL2 v)) ∈ (graph (rot M) p v).map two :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (two_group (g j) _ hs hm)
  obtain ⟨x, hx, h4⟩ := h3
  have e1 := congrArg Prod.fst h4
  have e2 := congrArg Prod.snd h4
  rw [Prod.fst_sum] at e1
  rw [Prod.snd_sum] at e2
  have h5 : x.1 = 0 := FCP.TypeStates.coreToL2_injective (e1.trans (h.trans (map_zero _).symm))
  have h6 : x.2 = 0 := transfer (FCP.FrameField.rot_rotations M) FCP.TypeStates.coreToL2_injective FCP.TypeStates.rot_symmetric hp hv p0 hf (y := x.2) (by rw [← h5]; exact hx)
  exact e2.symm.trans ((congrArg coreToL2 h6).trans (map_zero _))

#print axioms relation
end
end FCP.PairAction
