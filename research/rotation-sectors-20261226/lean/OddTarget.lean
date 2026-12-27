import OddLevel
import EigenSplit
import DiscretePart
import PartialWaves
import AllDirections

/-! LOCAL CANDIDATE, not qualified. Target O1 of `PROOF_OBLIGATION_ODD`: for odd `ℓ > 0` the original self-adjoint Hamiltonian on the gauge-invariant states of rotation type `(ℓ,0,0,0)` has purely discrete, positive spectrum.

`S ℓ` is the closure of the core functions of that type, in the physical space. It is reduced by the Hamiltonian and stable under rotations, and it contains every gauge-invariant `L²` state that satisfies the highest-weight equations of `(ℓ,0,0,0)` weakly. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddTarget
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.TypeStates FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySplit FCP.OriginalEigenvectors FCP.PhysicalSpectrum FCP.OddSpace FCP.OddLevel FCP.FiniteCore FCP.EigenSplit FCP.ReducedSpectrum FCP.DiscretePart
open FCP.HeavySpace (exists_hamiltonian)
open FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
attribute [local irreducible] FCP.CoreRotation.rotation

variable (ℓ : {ℓ : ℤ // Odd ℓ})

/-! ### Eigenvectors. -/

theorem compact : IsCompactOperator (emb (coreToL2 (N := 2)) charges (phys ℓ)) := by
  refine emb_compact _ _ _ ((totallyBounded 1 2).subset ?_)
  rintro _ ⟨f, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨f, ⟨phys_le ℓ h1, ?_, ?_⟩, rfl⟩
  · have h4 : (M).coreForm f = 1 / 16 * ∑ α : SpinIndex, ‖coreToL2 (charges α f)‖ ^ 2 := rfl
    rw [h4]; linarith
  · rw [← coreToL2_norm_sq]; linarith

/-- A gauge-invariant function of finite type is one of type `(ℓ,0,0,0)` plus one orthogonal to all of them, also for the charge form. -/
theorem level_split {φ : SmoothCore 2} (hφ : φ ∈ fin) (hG : φ ∈ (G).invariantCore) : ∃ f ∈ phys ℓ, ∃ g : SmoothCore 2, φ = f + g ∧
    ∀ k ∈ level ℓ, inner ℂ (coreToL2 k) (coreToL2 g) = (0 : ℂ) ∧ ∑ α, inner ℂ (coreToL2 ((M).charge α k)) (coreToL2 ((M).charge α g)) = (0 : ℂ) := by
  obtain ⟨W, h1, h2, h3⟩ := hφ
  have : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨f, hf, g, -, h4, h5⟩ := split (W := W ⊓ (G).invariantCore) (R := single (rot M) ℓ) coreToL2_injective rot_symmetric (fun S hS _ => equations_stable (rot M) S hS ℓ) (fun T hT _ => equations_comm (rot M) T hT ℓ)
    (level ℓ) (level_iff ℓ) (fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩) ⟨h3, hG⟩
  refine ⟨f, ⟨hf.2, hf.1.2⟩, g, h4, fun k hk => ⟨h5 k hk, ?_⟩⟩
  obtain ⟨H, hH, -, -, hHr⟩ := exists_hamiltonian M
  have h6 := h5 _ (level_map ℓ H hHr hk)
  rw [hH, map_smul, map_sum, inner_smul_left, sum_inner] at h6
  have h7 := (mul_eq_zero.mp h6).resolve_left (by simp)
  rw [← h7]
  exact Finset.sum_congr rfl fun α _ => ((M).charge_symmetric α ((M).charge α k) g).symm

theorem level_eig_le (l : ℝ) : eig (coreToL2 (N := 2)) charges (phys ℓ) l ≤ eig (coreToL2 (N := 2)) charges (G).invariantCore l := by
  refine eig_le inf_le_right (fun φ hφ => ?_) l
  obtain ⟨ψ, h1, h2, h3, h4⟩ := FCP.Approximation.exists_approximation φ
  refine ⟨ψ, fun n => ?_, h3, h4⟩
  obtain ⟨f, hf, g, h5, h6⟩ := level_split ℓ (h1 n) (h2 hφ n)
  exact ⟨f, hf, g, h5, fun k hk => h6 k hk.1⟩

/-- The eigenvectors with eigenvalue `l`, in the physical space. -/
def F (l : ℝ) : Submodule ℂ P₀ := (eig (coreToL2 (N := 2)) charges (phys ℓ) l).comap (P₀).subtype

/-- The core functions of type `(ℓ,0,0,0)`, in the physical space. -/
def D : Submodule ℂ P₀ := ((phys ℓ).map coreToL2).comap (P₀).subtype

/-- **Their closure.** -/
def S : Submodule ℂ P₀ := (D ℓ).topologicalClosure

theorem eig_phys (l : ℝ) : eig (coreToL2 (N := 2)) charges (phys ℓ) l ≤ P₀ := fun u hu => by
  obtain ⟨x, rfl, -⟩ := (FCP.Partners.mem_eigenvectors l u).mp (level_eig_le ℓ l hu)
  exact (x : P₀).property

theorem carry {l : ℝ} {u : P₀} (h : IsEigen l (u : FullL2 2)) : ∃ x : (H₀).domain, (x : P₀) = u ∧ H₀ x = (l : ℂ) • u := by
  obtain ⟨x, h1, h2⟩ := h
  have h3 : (x : P₀) = u := Subtype.ext h1
  rw [← h3]; exact ⟨x, rfl, h2⟩

theorem F_isEigen (l : ℝ) (u : P₀) (hu : u ∈ F ℓ l) : IsEigen l (u : FullL2 2) := (FCP.Partners.mem_eigenvectors l u).mp (level_eig_le ℓ l hu)

theorem F_eigen : Eigen H₀ (F ℓ) := fun l u hu => carry (F_isEigen ℓ l u hu)

theorem core_phys : (phys ℓ).map coreToL2 ≤ P₀ := by
  rintro _ ⟨f, hf, rfl⟩; exact hf.2

/-- **Complete eigenvectors.** -/
theorem span_eq : Sp (F ℓ) = S ℓ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun l => ?_) (Submodule.isClosed_topologicalClosure _)
    exact pull_closure (core_phys ℓ) (eig_le_closure l)
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    unfold Sp F D
    rw [← pull_iSup (eig_phys ℓ)]
    refine pull_closure (iSup_le (eig_phys ℓ)) ?_
    rw [eig_complete (compact ℓ)]; exact Submodule.le_topologicalClosure _

theorem F_finite (l : ℝ) : FiniteDimensional ℂ (F ℓ l) := by
  have := eig_finite (compact ℓ) l
  exact pull_finite

theorem F_discrete (L : ℝ) : {l | l ≤ L ∧ F ℓ l ≠ ⊥}.Finite := (eig_discrete (compact ℓ) L).subset fun _ hl => ⟨hl.1, pull_bot hl.2⟩

theorem F_positive : ∃ ε > 0, ∀ l, F ℓ l ≠ ⊥ → ε ≤ l := by
  obtain ⟨ε, hε, h⟩ := FCP.OddSpectrum.odd_positive
  exact ⟨ε, hε, fun l hl => eig_ge (fun f hf => h f (phys_le ℓ hf)) (pull_bot hl)⟩

theorem F_infinite (hp : 0 < (ℓ : ℤ)) : {l | F ℓ l ≠ ⊥}.Infinite := by
  have h1 := FCP.PhysicalSpectrum.eig_infinite coreToL2_injective (compact ℓ) (phys_infinite ℓ hp)
  refine h1.mono fun l (hl : eig (coreToL2 (N := 2)) charges (phys ℓ) l ≠ ⊥) (h : F ℓ l = ⊥) => hl ?_
  have h2 : (F ℓ l).map (P₀).subtype = _ := map_pull (eig_phys ℓ l)
  rw [← h2, h, Submodule.map_bot]

#print axioms span_eq
#print axioms F_infinite

/-! ### The restricted operator. -/

instance physical_complete : CompleteSpace P₀ := FCP.FullRotations.physical_complete

theorem selfAdjoint : IsSelfAdjoint H₀ := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint _ _

/-- The orthogonal projection of the physical space onto `S ℓ`. -/
def proj : P₀ →L[ℂ] P₀ := pr (F ℓ)

theorem proj_iff (v : P₀) : proj ℓ v = v ↔ v ∈ S ℓ := by
  rw [← span_eq]; exact pr_iff v

theorem proj_symm (v w : P₀) : inner ℂ (proj ℓ v) w = inner ℂ v (proj ℓ w) :=
  pr_symm v w

/-- **`S ℓ` reduces the original Hamiltonian.** -/
theorem proj_commutes : Commutes H₀ (proj ℓ) :=
  commutes selfAdjoint (F_eigen ℓ)

/-- **The original Hamiltonian on `S ℓ`**, with domain `dom H₀ ∩ S ℓ`. -/
def Hodd := part H₀ (proj ℓ) (proj_commutes ℓ)

instance : CompleteSpace (fixed (proj ℓ)) := (fixed_closed _).isComplete.completeSpace_coe

theorem Hodd_selfAdjoint : IsSelfAdjoint (Hodd ℓ) := part_selfAdjoint selfAdjoint pr_idem pr_symm (proj_commutes ℓ)

/-- **Its spectrum is the set of its eigenvalues.** -/
theorem Hodd_spectrum : spectrumSet (Hodd ℓ) = {z : ℂ | ∃ l : ℝ, z = l ∧ F ℓ l ≠ ⊥} :=
  spectrum_eq selfAdjoint (F_eigen ℓ) (F_discrete ℓ)

#print axioms proj_commutes
#print axioms Hodd_selfAdjoint
#print axioms Hodd_spectrum

/-! ### `S ℓ` contains every state of the type. -/
section Weak
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Fin 9 → Fin 9 → Module.End ℂ V} {e : V →ₗ[ℂ] E}

/-- `u` satisfies the highest-weight equations of `(w,0,0,0)` weakly. -/
def WeakHW (J : Fin 9 → Fin 9 → Module.End ℂ V) (e : V →ₗ[ℂ] E) (w : ℂ) (u : E) : Prop := (∀ φ, inner ℂ (e (J 8 7 φ)) u = w * inner ℂ (e φ) u) ∧
  (∀ k, k ≠ 8 → k ≠ 7 → ∀ φ, inner ℂ (e (J 8 k φ)) u = (-Complex.I) * inner ℂ (e (J 7 k φ)) u) ∧ ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → ∀ φ, inner ℂ (e (J i j φ)) u = 0

/-- The projection to a stable space satisfies them strictly. -/
theorem hw_of_weak (he : Function.Injective e) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) {W : Submodule ℂ V} (hW : Stable J (fun _ => True) W) {w : ℂ} {u : E} (hu : WeakHW J e w u)
    {g : V} (hg : g ∈ W) (h : ∀ f ∈ W, inner ℂ (e f) (e g) = inner ℂ (e f) u) : HW J w g := by
  have st : ∀ a b, ∀ f ∈ W, J a b f ∈ W := fun a b f hf => hW a b trivial trivial f hf
  have eqz : ∀ d ∈ W, (∀ f ∈ W, inner ℂ (e f) (e d) = (0 : ℂ)) → d = 0 := fun d hd h0 => he (by rw [map_zero]; exact inner_self_eq_zero.mp (h0 d hd))
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨sub_eq_zero.mp (eqz _ (W.sub_mem (st 8 7 g hg) (W.smul_mem w hg)) fun f hf => ?_), fun k a b => sub_eq_zero.mp (eqz _ (W.sub_mem (st 8 k g hg) (W.smul_mem _ (st 7 k g hg))) fun f hf => ?_),
    fun i j a b c d => eqz _ (st i j g hg) fun f hf => ?_⟩
  · rw [map_sub, map_smul, inner_sub_right, inner_smul_right, ← hs, h _ (st 8 7 f hf), h f hf, h1, sub_self]
  · rw [map_sub, map_smul, inner_sub_right, inner_smul_right, ← hs, ← hs, h _ (st 8 k f hf), h _ (st 7 k f hf), h2 k a b, sub_self]
  · rw [← hs, h _ (st i j f hf), h3 i j a b c d]

theorem exists_best {W : Submodule ℂ V} [FiniteDimensional ℂ W] (u : E) : ∃ g ∈ W, (∀ f ∈ W, inner ℂ (e f) (e g) = inner ℂ (e f) u) ∧ ∀ f ∈ W, ‖u - e g‖ ≤ ‖u - e f‖ := by
  let P := W.map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  obtain ⟨g, hg, h1⟩ := P.starProjection_apply_mem u
  refine ⟨g, hg, fun f hf => ?_, fun f hf => ?_⟩
  · have h2 := (Submodule.mem_orthogonal _ _).mp (P.sub_starProjection_mem_orthogonal u) _ (Submodule.mem_map_of_mem hf)
    rw [← h1, inner_sub_right, sub_eq_zero] at h2
    exact h2.symm
  · rw [h1, P.starProjection_minimal u]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨e f, Submodule.mem_map_of_mem hf⟩ : P)
end Weak

theorem mem_S (u : P₀) : u ∈ S ℓ ↔ (u : FullL2 2) ∈ closure (((phys ℓ).map coreToL2 : Submodule ℂ (FullL2 2)) : Set (FullL2 2)) := by
  change u ∈ closure ((D ℓ : Submodule ℂ P₀) : Set P₀) ↔ _
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have e : (Subtype.val '' ((D ℓ : Submodule ℂ P₀) : Set P₀)) = (((phys ℓ).map coreToL2 : Submodule ℂ (FullL2 2)) : Set (FullL2 2)) := congrArg (fun Z : Submodule ℂ (FullL2 2) => (Z : Set (FullL2 2))) (map_pull (core_phys ℓ))
  exact Iff.of_eq (congrArg (fun Z : Set (FullL2 2) => (u : FullL2 2) ∈ closure Z) e)

/-- Finite-type gauge-invariant core functions are dense in the physical space. -/
theorem dense_fin (u : P₀) {ε : ℝ} (hε : 0 < ε) : ∃ φ ∈ fin, φ ∈ (G).invariantCore ∧ ‖(u : FullL2 2) - coreToL2 φ‖ < ε := by
  have h1 : (u : FullL2 2) ∈ (G).coreNormClosure := by
    rw [FCP.BFSSSU2PhysicalDomainD2B10C.sourceCoreNormClosure_eq_physical_unconditional]; exact u.2
  obtain ⟨_, ⟨f, rfl⟩, h2⟩ := Metric.mem_closure_iff.mp h1 (ε / 2) (by linarith)
  obtain ⟨ψ, h3, h4, h5, -⟩ := FCP.Approximation.exists_approximation (f : SmoothCore 2)
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp h5 (ε / 2) (by linarith))
  refine ⟨ψ n, h3 n, h4 f.2 n, ?_⟩
  have h6 := hn n le_rfl
  rw [dist_comm, dist_eq_norm] at h6
  rw [dist_eq_norm] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt ((add_lt_add h2 h6).trans_eq (add_halves ε))

/-- **Completeness.** Every gauge-invariant `L²` state that satisfies the highest-weight equations of `(ℓ,0,0,0)` weakly is in `S ℓ`. -/
theorem weak_mem (u : P₀) (hu : WeakHW (rot M) (coreToL2 (N := 2)) ((ℓ : ℤ) : ℂ) (u : FullL2 2)) : u ∈ S ℓ := by
  rw [mem_S, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ, ⟨W, h1, h2, h3⟩, h4, h5⟩ := dense_fin u hε
  have hf : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  have hs : Stable (rot M) (fun _ => True) (W ⊓ (G).invariantCore) := fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩
  obtain ⟨g, hg, h6, h7⟩ := exists_best (e := coreToL2 (N := 2)) (W := W ⊓ (G).invariantCore) (u : FullL2 2)
  refine ⟨coreToL2 g, Submodule.mem_map_of_mem ⟨level_of_hw (hw_of_weak coreToL2_injective rot_symmetric hs hu hg h6) hf hs hg, hg.2⟩, ?_⟩
  rw [dist_eq_norm]
  exact (h7 φ ⟨h3, h4⟩).trans_lt h5

/-! ### Rotations. -/

theorem phys_turn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) {f : SmoothCore 2} (hf : f ∈ phys ℓ) : FCP.BFSSP3AuxHardyG18HBD11.pairedPlaneCoreAction i t f ∈ phys ℓ := by
  obtain ⟨⟨W, h1, h2, h3, h4⟩, h5⟩ := hf
  have h6 : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  exact ⟨⟨W, h1, h2, h3, FCP.AllDirections.kept i hi t W h2 h4⟩,
    (FCP.AllDirections.kept i hi t (W ⊓ (G).invariantCore) (fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩) ⟨h4, h5⟩).2⟩

/-- The closure, in the whole space. -/
def A : Set (FullL2 2) := closure (((phys ℓ).map coreToL2 : Submodule ℂ (FullL2 2)) : Set (FullL2 2))

theorem A_turn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) {u : FullL2 2} (hu : u ∈ A ℓ) : FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action i t u ∈ A ℓ := by
  refine map_mem_closure (FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action i t).continuous hu ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action_core]
  exact ⟨_, phys_turn ℓ i hi t hf, rfl⟩

theorem core_back (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) : (FCP.BFSSP3AuxHardyG18HBD11.pairedPlaneCoreAction i t).symm f = FCP.BFSSP3AuxHardyG18HBD11.pairedPlaneCoreAction i (-t) f := by
  rw [LinearEquiv.symm_apply_eq]
  refine DFunLike.ext _ _ fun x => ?_
  rw [← FCP.ZeroModeInvariance.action_add, add_neg_cancel, FCP.ZeroModeInvariance.action_zero]

theorem A_back (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) {u : FullL2 2} (hu : u ∈ A ℓ) : (FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action i t).symm u ∈ A ℓ := by
  refine map_mem_closure (FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action i t).symm.continuous hu ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [FCP.BFSSP3AuxHardyG18HBD20.pairedPlaneL2Action_symm_core, core_back]
  exact ⟨_, phys_turn ℓ i hi (-t) hf, rfl⟩

theorem A_word (w : List FCP.BFSSP3AuxHardyG18HBD30.PairedPlaneStep) {u : FullL2 2} (hu : u ∈ A ℓ) : FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneWordAction w u ∈ A ℓ := by
  induction w with
  | nil => exact hu
  | cons s w ih =>
    change FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneStepAction s (FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneWordAction w u) ∈ A ℓ
    unfold FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneStepAction
    split_ifs
    · exact A_back ℓ s.1.val s.1.property s.2.1 ih
    · exact A_turn ℓ s.1.val s.1.property s.2.1 ih

/-- **`S ℓ` is stable under all rotations.** -/
theorem S_rotation (g : FCP.BFSSP3AuxHardyG18HBD33.PairedRotationGroup) {u : P₀} (hu : u ∈ S ℓ) : FCP.PartialWaves.actP g u ∈ S ℓ := by
  rw [mem_S] at hu ⊢
  have h1 := FCP.BFSSP3AuxHardyG18HBD32.pairedRotationL2_orbit_mem_wordClosure g (u : FullL2 2) (u : FullL2 2)
  have h2 : closure (Set.range fun w : List FCP.BFSSP3AuxHardyG18HBD30.PairedPlaneStep => (FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneWordAction w (u : FullL2 2), FCP.BFSSP3AuxHardyG18HBD30.pairedPlaneWordAction w (u : FullL2 2))) ⊆ Prod.fst ⁻¹' A ℓ :=
    closure_minimal (by rintro _ ⟨w, rfl⟩; exact A_word ℓ w hu) (isClosed_closure.preimage continuous_fst)
  exact h2 h1

#print axioms weak_mem
#print axioms S_rotation

/-- The eigenvectors in `F` are those of `H₀` that lie in `S ℓ`. -/
theorem mem_F (l : ℝ) (u : P₀) : u ∈ F ℓ l ↔ IsEigen l (u : FullL2 2) ∧ u ∈ S ℓ := by
  rw [mem_S, ← FCP.Partners.mem_eigenvectors]
  have h := eig_eq (compact ℓ) (level_eig_le ℓ) l
  change (u : FullL2 2) ∈ eig (coreToL2 (N := 2)) charges (phys ℓ) l ↔ _
  rw [h]; exact Iff.rfl

/-- **Target O1.** Let `ℓ > 0` be odd. There is a closed subspace `K` of the physical space such that
1. `K` is stable under rotations, and contains every gauge-invariant `L²` state that satisfies the highest-weight equations of `(ℓ,0,0,0)` weakly;
2. `K` is the closure of the gauge-invariant core functions of type `(ℓ,0,0,0)`, and these exist;
3. `K` is the range of an orthogonal projection `p` that commutes with the original Hamiltonian `H₀`; the part of `H₀` in `K` is self-adjoint;
4. its spectrum is the set of its eigenvalues. There are infinitely many, finitely many below any bound, all at least some `ε > 0`, each of finite multiplicity. -/
theorem target (hp : 0 < (ℓ : ℤ)) : ∃ (p : P₀ →L[ℂ] P₀) (hc : Commutes H₀ p) (E : ℝ → Submodule ℂ P₀),
    (∀ g, ∀ u, p u = u → p (FCP.PartialWaves.actP g u) = FCP.PartialWaves.actP g u) ∧
    (∀ u : P₀, WeakHW (rot M) (coreToL2 (N := 2)) ((ℓ : ℤ) : ℂ) (u : FullL2 2) → p u = u) ∧
    (∀ u : P₀, p u = u ↔ u ∈ (D ℓ).topologicalClosure) ∧ phys ℓ ≠ ⊥ ∧
    (∀ u, p (p u) = p u) ∧ (∀ u w, inner ℂ (p u) w = inner ℂ u (p w)) ∧
    (haveI : CompleteSpace (fixed p) := (fixed_closed p).isComplete.completeSpace_coe; IsSelfAdjoint (part H₀ p hc)) ∧
    spectrumSet (part H₀ p hc) = {z : ℂ | ∃ l : ℝ, z = l ∧ E l ≠ ⊥} ∧
    (∀ l u, u ∈ E l ↔ IsEigen l (u : FullL2 2) ∧ p u = u) ∧
    (∀ l, FiniteDimensional ℂ (E l)) ∧ {l | E l ≠ ⊥}.Infinite ∧ (∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) ∧ ∃ ε > 0, ∀ l, E l ≠ ⊥ → ε ≤ l := by
  refine ⟨proj ℓ, proj_commutes ℓ, F ℓ, fun g u hu => (proj_iff ℓ _).mpr (S_rotation ℓ g ((proj_iff ℓ u).mp hu)), fun u hu => (proj_iff ℓ u).mpr (weak_mem ℓ u hu), proj_iff ℓ, phys_ne_bot ℓ hp, pr_idem, proj_symm ℓ,
    Hodd_selfAdjoint ℓ, Hodd_spectrum ℓ, fun l u => ?_, F_finite ℓ, F_infinite ℓ hp, F_discrete ℓ, F_positive ℓ⟩
  rw [proj_iff]; exact mem_F ℓ l u

#print axioms target
end
end FCP.OddTarget
