import WeightSlice

/-! LOCAL CANDIDATE, not qualified.

`V m`: the gauge-invariant states that satisfy every linear relation between rotations that holds for `h_m` and for all rotated copies of `h_m`, `h_m = (Σ_A (x_{0A} + i x_{1A})²)^m`. In contrast to `W h_m` this space is mapped into itself by all rotations, for every `m`. It contains `W h_m`, it reduces the original Hamiltonian, and **the spectrum of the restriction is `[0, ∞)`.** -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.RotationSector
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.Rotated FCP.Reducing FCP.ReducedSpectrum FCP.PartialWaves FCP.EvenWaves
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- A linear relation between rotations that holds for `h` and for all rotated copies of `h`. -/
structure FullRelation (h : Boson 2 → ℂ) where
  n : ℕ
  g : Fin n → PairedRotationGroup
  c : Fin n → ℂ
  zero : ∀ (k : PairedRotationGroup) (x : Boson 2), ∑ j, c j * h (turn (space (g j * k)) x) = 0

/-- The same combination of rotations, on states. -/
def T (h : Boson 2 → ℂ) (r : FullRelation h) : P₀ →L[ℂ] P₀ := ∑ j, r.c j • actP (r.g j)

/-- The gauge-invariant states that satisfy all of them. -/
def V (h : Boson 2 → ℂ) : Submodule ℂ P₀ := joint (T h)

theorem T_coe (h : Boson 2 → ℂ) (r : FullRelation h) (v : P₀) : ((T h r v : P₀) : FullL2 2) = ∑ j, r.c j • act (r.g j) (v : FullL2 2) := by
  unfold T
  rw [_root_.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

theorem mem_V (h : Boson 2 → ℂ) (v : P₀) : v ∈ V h ↔ ∀ r : FullRelation h, ∑ j, r.c j • act (r.g j) (v : FullL2 2) = 0 :=
  forall_congr' fun r => by
    rw [← T_coe]; exact ⟨fun h1 => by rw [h1]; rfl, fun h1 => Subtype.ext h1⟩

theorem T_commutes (h : Boson 2 → ℂ) (r : FullRelation h) : Commutes H₀ (T h r) := commutes_sum r.c fun j => actP_commutes (r.g j)

/-- `W h ⊆ V h`. -/
theorem W_le (h : Boson 2 → ℂ) {v : P₀} (hv : v ∈ W h) : v ∈ V h := by
  rw [mem_V]
  intro r
  refine (mem_W h v).mp hv ⟨r.n, r.g, r.c, fun x => ?_⟩
  have h1 := r.zero 1 x
  simp only [mul_one] at h1
  exact h1

/-- **`V h` is mapped into itself by every rotation.** -/
theorem stable (h : Boson 2 → ℂ) (a : PairedRotationGroup) {v : P₀} (hv : v ∈ V h) : actP a v ∈ V h := by
  rw [mem_V]
  intro r
  have hz : ∀ (k : PairedRotationGroup) (x : Boson 2), ∑ j, r.c j * h (turn (space (r.g j * a * k)) x) = 0 := fun k x =>
    (Finset.sum_congr rfl fun j _ => congrArg (fun b : PairedRotationGroup => r.c j * h (turn (space b) x)) (mul_assoc (r.g j) a k)).trans (r.zero (a * k) x)
  have h1 : ∑ j, r.c j • act (r.g j * a) (v : FullL2 2) = 0 := (mem_V h v).mp hv ⟨r.n, fun j => r.g j * a, r.c, hz⟩
  exact (Finset.sum_congr rfl fun j _ => congrArg (fun y : FullL2 2 => r.c j • y) (WeightSlice.act_comp (r.g j) a (v : FullL2 2)).symm).trans h1

/-! ### The Hamiltonian on `V h_m`. -/

/-- The orthogonal projection onto `V h_m`. -/
def proj (m : ℕ) : P₀ →L[ℂ] P₀ :=
  haveI := FCP.FullRotations.physical_complete
  jointProj (T (wave m))

theorem proj_iff (m : ℕ) (v : P₀) : proj m v = v ↔ v ∈ V (wave m) :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_eq_self _ v

theorem proj_idem (m : ℕ) (v : P₀) : proj m (proj m v) = proj m v :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_idem _ v

theorem proj_symm (m : ℕ) (v w : P₀) : inner ℂ (proj m v) w = inner ℂ v (proj m w) :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_symm _ v w

/-- **`V h_m` reduces the original Hamiltonian.** -/
theorem proj_commutes (m : ℕ) : Commutes H₀ (proj m) := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact commutes_joint h1 (T_commutes (wave m))

/-- **The original Hamiltonian on `V h_m`:** domain `dom H₀ ∩ V h_m`. -/
def Hsector (m : ℕ) := part H₀ (proj m) (proj_commutes m)

theorem Hsector_selfAdjoint (m : ℕ) :
    have := FCP.FullRotations.physical_complete
    have : CompleteSpace (fixed (proj m)) := (fixed_closed _).isComplete.completeSpace_coe
    IsSelfAdjoint (Hsector m) := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact part_selfAdjoint h1 (proj_idem m) (proj_symm m) (proj_commutes m)

theorem regular_sector (m : ℕ) (E : ℝ) : RegularOn H₀ (fun v => proj m v = v) E ↔ E < 0 := by
  constructor
  · intro h
    by_contra hE
    exact not_regular_wave m (not_lt.mp hE) (fun v hv => (proj_iff m v).mpr (W_le _ hv)) h
  · intro hE
    have h1 := (FCP.SpectrumIff.main_theorem E).mpr hE
    exact regular_part (proj_idem m) (proj_commutes m) h1

/-- **The spectrum of the original Hamiltonian on `V h_m` is `[0, ∞)`, for every `m`.** -/
theorem spectrum_eq (m : ℕ) : spectrumSet (Hsector m) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact spectrum_part h1 (proj_idem m) (proj_symm m) (proj_commutes m) (regular_sector m)

/-- For `m ≥ 1`, `V h_m` is strictly larger than `W h_m`. -/
theorem strictly_larger {m : ℕ} (hm : m ≠ 0) : ∃ v ∈ V (wave m), v ∉ W (wave m) := by
  by_contra hc
  push Not at hc
  exact hm ((WeightSlice.stable_iff m).mp fun g v hv => hc _ (stable _ g (W_le _ hv)))

#print axioms mem_V
#print axioms W_le
#print axioms stable
#print axioms proj_commutes
#print axioms Hsector_selfAdjoint
#print axioms spectrum_eq
#print axioms strictly_larger
end
end FCP.RotationSector
