import NativeCoreTransport
namespace FCP.BMNMassCov
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators
variable {N : ℕ}

theorem nativeOrdered_symmetric (M : AlgebraData N) (a : SpinIndex) :
    CoreSymmetric (nativeOrdered M a) := by
  unfold nativeOrdered
  simp only [Finset.mul_sum, mul_smul_comm]
  apply coreSymmetric_sum
  intro c _
  apply coreSymmetric_sum
  intro b _
  apply coreSymmetric_sum
  intro i _
  apply coreSymmetric_real_smul
  exact coreSymmetric_comp (M.fermionAction_symmetric b c)
    (position_symmetric i c) (M.fermionAction_position_commute b c c i)

def nativeCharge (M : AlgebraData N) (r : ℝ) (a : SpinIndex) : Module.End ℂ (SmoothCore N) :=
  M.charge a + (r : ℂ) • nativeOrdered M a

theorem nativeCharge_symmetric (M : AlgebraData N) (r : ℝ) (a : SpinIndex) :
    CoreSymmetric (nativeCharge M r a) :=
  coreSymmetric_add (M.charge_symmetric a) (coreSymmetric_real_smul (nativeOrdered_symmetric M a) r)

abbrev MassGraphCarrier (N : ℕ) := FullL2 N × (SpinIndex → FullL2 N)

def nativeChargeVector (M : AlgebraData N) (r : ℝ) : SmoothCore N →ₗ[ℂ] (SpinIndex → FullL2 N) :=
  LinearMap.pi fun a => coreToL2.comp (nativeCharge M r a)

def nativeCoreGraph (M : AlgebraData N) (r : ℝ) : Submodule ℂ (MassGraphCarrier N) :=
  LinearMap.range (coreToL2.prod (nativeChargeVector M r))

def nativeClosedGraph (M : AlgebraData N) (r : ℝ) : Submodule ℂ (MassGraphCarrier N) :=
  (nativeCoreGraph M r).topologicalClosure

theorem nativeClosedGraph_pairing (M : AlgebraData N) (r : ℝ) {p : MassGraphCarrier N}
    (hp : p ∈ nativeClosedGraph M r) (a : SpinIndex) (f : SmoothCore N) :
    inner ℂ (coreToL2 (nativeCharge M r a f)) p.1 = inner ℂ (coreToL2 f) (p.2 a) := by
  let S : Set (MassGraphCarrier N) :=
    {p | inner ℂ (coreToL2 (nativeCharge M r a f)) p.1 = inner ℂ (coreToL2 f) (p.2 a)}
  have hc : IsClosed S := isClosed_eq
    (continuous_const.inner continuous_fst)
    (continuous_const.inner ((continuous_apply a).comp continuous_snd))
  have hs : (nativeCoreGraph M r : Set _) ⊆ S := by
    rintro p ⟨g, rfl⟩
    exact nativeCharge_symmetric M r a f g
  exact closure_minimal hs hc hp

theorem nativeClosedGraph_vertical (M : AlgebraData N) (r : ℝ) {y : SpinIndex → FullL2 N}
    (hy : ((0 : FullL2 N), y) ∈ nativeClosedGraph M r) : y = 0 := by
  funext a
  apply coreToL2_dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro f
  have h := nativeClosedGraph_pairing M r hy a f
  simpa only [inner_zero_right] using h.symm

theorem nativeClosedGraph_unique (M : AlgebraData N) (r : ℝ)
    {x : FullL2 N} {y z : SpinIndex → FullL2 N}
    (hy : (x,y) ∈ nativeClosedGraph M r) (hz : (x,z) ∈ nativeClosedGraph M r) : y = z := by
  have hd := (nativeClosedGraph M r).sub_mem hy hz
  have h : ((0 : FullL2 N), y - z) ∈ nativeClosedGraph M r := by
    simpa only [Prod.mk_sub_mk, sub_self] using hd
  exact sub_eq_zero.mp (nativeClosedGraph_vertical M r h)

def nativeGraphPullback (S : GammaMatrix) (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N)
    (p : MassGraphCarrier N) : MassGraphCarrier N :=
  (V.symm p.1, fun a => ∑ n : SpinIndex, (S n a : ℂ) • V.symm (p.2 n))

theorem nativeGraphPullback_continuous (S : GammaMatrix) (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N) :
    Continuous (nativeGraphPullback S V) := by
  have hU : Continuous (V.symm : FullL2 N → FullL2 N) := V.symm.continuous
  unfold nativeGraphPullback
  refine (hU.comp continuous_fst).prodMk (continuous_pi fun a => ?_)
  refine continuous_finsetSum Finset.univ fun n _ => ?_
  have hcoord : Continuous (fun p : MassGraphCarrier N => p.2 n) :=
    (continuous_apply n).comp continuous_snd
  have hinv : Continuous (fun p : MassGraphCarrier N => V.symm (p.2 n)) := hU.comp hcoord
  have hcoef : Continuous (fun _ : MassGraphCarrier N => (S n a : ℂ)) := continuous_const
  exact hcoef.smul hinv

theorem nativeGraphPullback_core (M : AlgebraData N) (r : ℝ) (S : GammaMatrix)
    (W : SmoothCore N ≃ₗ[ℂ] SmoothCore N) (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N)
    (hV : ∀ f, V.symm (coreToL2 f) = coreToL2 (W.symm f))
    (hW : ∀ a f, W (nativeCharge M r a f) =
      ∑ n : SpinIndex, (S n a : ℂ) • nativeCharge M r n (W f)) :
    Set.MapsTo (nativeGraphPullback S V) (nativeCoreGraph M r : Set _)
      (nativeCoreGraph M r : Set _) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨W.symm f, ?_⟩
  apply Prod.ext
  · exact (hV f).symm
  · funext a
    change coreToL2 (nativeCharge M r a (W.symm f)) =
      ∑ n : SpinIndex, (S n a : ℂ) • V.symm (coreToL2 (nativeCharge M r n f))
    have h := congrArg (fun g : SmoothCore N => W.symm g) (hW a (W.symm f))
    have hL2 := congrArg (fun g : SmoothCore N => coreToL2 g) h
    simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
      map_sum, map_smul, ← hV] using hL2

theorem nativeGraphPullback_closed (M : AlgebraData N) (r : ℝ) (S : GammaMatrix)
    (W : SmoothCore N ≃ₗ[ℂ] SmoothCore N) (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N)
    (hV : ∀ f, V.symm (coreToL2 f) = coreToL2 (W.symm f))
    (hW : ∀ a f, W (nativeCharge M r a f) =
      ∑ n : SpinIndex, (S n a : ℂ) • nativeCharge M r n (W f))
    {p : MassGraphCarrier N} (hp : p ∈ nativeClosedGraph M r) :
    nativeGraphPullback S V p ∈ nativeClosedGraph M r := by
  let C : Set (MassGraphCarrier N) := nativeCoreGraph M r
  let D : Set (MassGraphCarrier N) := nativeGraphPullback S V ⁻¹' closure C
  have hclosed : IsClosed D :=
    (isClosed_closure (s := C)).preimage (nativeGraphPullback_continuous S V)
  have hcore : C ⊆ D := by
    intro q hq
    exact subset_closure (nativeGraphPullback_core M r S W V hV hW hq)
  exact closure_minimal hcore hclosed hp

theorem nativeKernel_pullback (M : AlgebraData N) (r : ℝ) (S : GammaMatrix)
    (W : SmoothCore N ≃ₗ[ℂ] SmoothCore N) (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N)
    (hV : ∀ f, V.symm (coreToL2 f) = coreToL2 (W.symm f))
    (hW : ∀ a f, W (nativeCharge M r a f) =
      ∑ n : SpinIndex, (S n a : ℂ) • nativeCharge M r n (W f))
    {x : FullL2 N} (hx : (x,0) ∈ nativeClosedGraph M r) :
    (V.symm x,0) ∈ nativeClosedGraph M r := by
  have h := nativeGraphPullback_closed M r S W V hV hW hx
  have heq : nativeGraphPullback S V (x, 0) = (V.symm x, 0) := by
    apply Prod.ext
    · rfl
    · funext a
      simp [nativeGraphPullback]
  rwa [heq] at h
#print axioms nativeOrdered_symmetric
#print axioms nativeCharge_symmetric
#print axioms nativeClosedGraph_pairing
#print axioms nativeClosedGraph_vertical
#print axioms nativeClosedGraph_unique
#print axioms nativeGraphPullback_continuous
#print axioms nativeGraphPullback_core
#print axioms nativeGraphPullback_closed
#print axioms nativeKernel_pullback
end
end FCP.BMNMassCov
