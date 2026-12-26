import WeightSlice

/-! DRAFT for the proposed contract, not approved, not qualified. The statements S1 to S7 with the project's own definitions written out. No new mathematics: every proof is a theorem of the candidate or of `WeightSlice`. If a definition there meant something else, this file would not compile. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.WaveStatements
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.ReducedSpectrum FCP.PartialWaves FCP.EvenWaves
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

/-- Gauge-invariant states. -/
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
/-- The original Hamiltonian on them. -/
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
/-- The space `W_m`. `mem_space` says what it is. -/
local notation "𝓦" m => W (wave m)

/-- The complement of a spectrum, written out, for any operator. -/
theorem outside {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A : K →ₗ.[ℂ] K} (h : spectrumSet A = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}) (z : ℂ) :
    (∃ B : K →L[ℂ] K, (∀ y, ∃ u : A.domain, (u : K) = B y ∧ A u - z • (u : K) = y) ∧ ∀ u : A.domain, B (A u - z • (u : K)) = u) ↔ ¬ (z.im = 0 ∧ 0 ≤ z.re) := by
  have h1 : (z ∈ spectrumSet A) ↔ (z.im = 0 ∧ 0 ≤ z.re) := by rw [h]; exact Iff.rfl
  rw [← h1]
  exact not_not.symm

/-- Entry `(k, C)` of the coordinates `x` turned by the spatial part of `g`. -/
def turned (g : PairedRotationGroup) (x : Boson 2) (k : SpaceIndex) (C : Fin 3) : ℝ := ∑ l : SpaceIndex, ((g : RotationAmbient).1 : Matrix SpaceIndex SpaceIndex ℝ) l k * x (l, C)

/-- The function `h_m` at the turned coordinates. -/
def value (m : ℕ) (g : PairedRotationGroup) (x : Boson 2) : ℂ := (∑ C : Fin 3, ((turned g x (0 : Fin 9) C : ℂ) + Complex.I * (turned g x (1 : Fin 9) C : ℂ)) ^ 2) ^ m

/-- **The definition of `W_m`, written out.** `v` satisfies every linear relation between rotations that `h_m` satisfies. -/
theorem mem_space (m : ℕ) (v : P₀) : v ∈ (𝓦 m) ↔ ∀ (n : ℕ) (g : Fin n → PairedRotationGroup) (c : Fin n → ℂ), (∀ x, ∑ j, c j * value m (g j) x = 0) → ∑ j, c j • pairedRotationAction (g j) (v : FullL2 2) = 0 := by
  rw [mem_W]
  exact ⟨fun h n g c hz => h ⟨n, g, c, hz⟩, fun h r => h r.n r.g r.c r.zero⟩

/-- `W_m` is the space on which `Hwave m` acts. -/
theorem mem_fixed (m : ℕ) (v : P₀) : v ∈ fixed (proj m) ↔ v ∈ (𝓦 m) := proj_iff m v

/-- **S1.** `W_m` reduces `H₀`: the orthogonal projection `proj m` onto it maps the domain into the domain and commutes with `H₀`. -/
theorem S1 (m : ℕ) : (∀ v, proj m v ∈ (𝓦 m)) ∧ (∀ v ∈ (𝓦 m), proj m v = v) ∧ (∀ v w : P₀, inner ℂ (proj m v) w = inner ℂ v (proj m w)) ∧
    ∀ u : (H₀).domain, ∃ v : (H₀).domain, (v : P₀) = proj m u ∧ H₀ v = proj m (H₀ u) :=
  ⟨fun v => (proj_iff m _).mp (proj_idem m v), fun v => (proj_iff m v).mpr, proj_symm m, proj_commutes m⟩

/-- The operator of S2 and S3 has the whole part of the domain of `H₀` in `W_m` … -/
theorem mem_domain (m : ℕ) (v : fixed (proj m)) : v ∈ (Hwave m).domain ↔ (v : P₀) ∈ (H₀).domain := Iff.rfl

/-- … and acts there as `H₀`. -/
theorem apply (m : ℕ) (u : (Hwave m).domain) : ((Hwave m u : fixed (proj m)) : P₀) = H₀ ⟨((u : fixed (proj m)) : P₀), u.2⟩ := rfl

/-- **S2.** The restriction is self-adjoint. -/
theorem S2 (m : ℕ) :
    have := FCP.FullRotations.physical_complete
    have : CompleteSpace (fixed (proj m)) := (fixed_closed _).isComplete.completeSpace_coe
    IsSelfAdjoint (Hwave m) := Hwave_selfAdjoint m

/-- **S3.** On `W_m`, `H₀ - z` has an everywhere defined bounded two-sided inverse exactly for `z` outside `[0, ∞)`. -/
theorem S3 (m : ℕ) (z : ℂ) :
    (∃ B : fixed (proj m) →L[ℂ] fixed (proj m), (∀ y, ∃ u : (Hwave m).domain, (u : fixed (proj m)) = B y ∧ Hwave m u - z • (u : fixed (proj m)) = y) ∧ ∀ u : (Hwave m).domain, B (Hwave m u - z • (u : fixed (proj m))) = u) ↔ ¬ (z.im = 0 ∧ 0 ≤ z.re) :=
  outside (spectrum_eq m) z

/-- **S4.** Approximate eigenvectors in `W_m` for every `E ≥ 0`. -/
theorem S4 (m : ℕ) (E : ℝ) (hE : 0 ≤ E) (ε : ℝ) (hε : 0 < ε) : ∃ u : (H₀).domain, ‖(u : P₀)‖ = 1 ∧ (u : P₀) ∈ (𝓦 m) ∧ ‖H₀ u - (E : ℂ) • (u : P₀)‖ < ε := near m hE hε

/-- **S5.** Different `m` give orthogonal spaces. -/
theorem S5 (m n : ℕ) (hmn : m ≠ n) (v w : P₀) (hv : v ∈ (𝓦 m)) (hw : w ∈ (𝓦 n)) : inner ℂ v w = 0 := orthogonal hmn hv hw

/-- **S6.** `W_0` is the space of rotation-invariant states of RIS1. -/
theorem S6 (v : P₀) : v ∈ (𝓦 0) ↔ pairedRotationHaarProjection (v : FullL2 2) = (v : FullL2 2) := zero_wave v

/-- **S7.** `W_m` is mapped into itself by all rotations if and only if `m = 0`. For `m ≥ 1` it is not an isotypic sector. -/
theorem S7 (m : ℕ) : (∀ g : PairedRotationGroup, ∀ v w : P₀, v ∈ (𝓦 m) → (w : FullL2 2) = pairedRotationAction g (v : FullL2 2) → w ∈ (𝓦 m)) ↔ m = 0 := by
  rw [← WeightSlice.stable_iff m]
  exact ⟨fun h g v hv => h g v _ hv rfl, fun h g v w hv hw => by
    have : w = actP g v := Subtype.ext hw
    rw [this]; exact h g v hv⟩

#print axioms mem_space
#print axioms mem_fixed
#print axioms S1
#print axioms mem_domain
#print axioms apply
#print axioms S2
#print axioms S3
#print axioms S4
#print axioms S5
#print axioms S6
#print axioms S7
end
end FCP.WaveStatements
