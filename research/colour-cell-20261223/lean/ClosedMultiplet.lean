import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF2OriginalCommonSquare
import MixedAnticommutators
import CliffordDimension

/-! LOCAL CANDIDATE, not qualified. The sixteen closed physical supercharges on eigenvectors of the Hamiltonian.

`mixed_anticommutator` (RWEX1, run 51435670941) gives `Q_a Q_b + Q_b Q_a = 0`, `a ≠ b`, on the physical smooth core.
Here this passes to the closed operators `A_a`, reusing the joint closed graph (CSQ-F0), the common domain (NAG1),
self-adjointness (NAG2) and `A_a² = H` with exact domains (CSQ-F2):

* `closed_mixed_pairing`: `⟪A_a u, A_b v⟫ + ⟪A_b u, A_a v⟫ = 0` on the common closed domain;
* `closed_anticommute`: for `u ∈ Dom H`, `A_a u` and `A_b u` lie in the common domain and `A_a A_b u = -A_b A_a u`;
* `eigenspace_dvd`: a finite-dimensional eigenspace of `H` with nonzero eigenvalue has dimension divisible by `256`.

No existence of an eigenvector is asserted. No Spin(9) content, no bounded unitaries on a spectral subspace,
no statement about continuous spectrum. -/
set_option autoImplicit false

namespace FCP.ClosedMultiplet
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSNAG1 FCP.BFSSNAG2 FCP.BFSSCSQF0 FCP.BFSSCSQF1 FCP.BFSSCSQF2 FCP.BFSSICDA0
open FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE

/-! ### Abstract part: one Hilbert space, operators with a common dense domain and a common square. -/
section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Symmetry, a common dense domain and the polarised pairing give `A B u = -B A u` wherever both sides make sense. -/
theorem anticommute_of_pairing (A B : E →ₗ.[ℂ] E) (hd : Dense (A.domain : Set E)) (hAB : A.domain = B.domain)
    (hA : ∀ x y : A.domain, inner ℂ (A x) (y : E) = inner ℂ (x : E) (A y))
    (hB : ∀ x y : B.domain, inner ℂ (B x) (y : E) = inner ℂ (x : E) (B y))
    (hp : ∀ (x y : A.domain) (x' y' : B.domain), (x : E) = x' → (y : E) = y' →
      inner ℂ (A x) (B y') + inner ℂ (B x') (A y) = 0)
    (u : A.domain) (u' : B.domain) (hu : (u : E) = u') (hBu : B u' ∈ A.domain) (hAu : A u ∈ B.domain) :
    A ⟨B u', hBu⟩ = -B ⟨A u, hAu⟩ := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine hd.eq_zero_of_inner_right ℂ fun v hv => ?_
  have hv' : v ∈ B.domain := hAB ▸ hv
  rw [inner_add_right]
  have h1 := hA ⟨v, hv⟩ ⟨B u', hBu⟩
  have h2 := hB ⟨v, hv'⟩ ⟨A u, hAu⟩
  have h3 := hp ⟨v, hv⟩ u ⟨v, hv'⟩ u' rfl hu
  exact (congrArg₂ (· + ·) h1.symm h2.symm).trans h3

/-- The eigenspace `{u ∈ Dom H | H u = c u}` as a subspace of the Hilbert space. -/
def eigenspace (H : E →ₗ.[ℂ] E) (c : ℂ) : Submodule ℂ E :=
  H.graph.comap (LinearMap.id.prod (c • LinearMap.id))

theorem mem_eigenspace {H : E →ₗ.[ℂ] E} {c : ℂ} {u : E} :
    u ∈ eigenspace H c ↔ ∃ h : u ∈ H.domain, H ⟨u, h⟩ = c • u := by
  change (u, c • u) ∈ H.graph ↔ _
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, h2⟩
    exact ⟨y.property, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨⟨u, h⟩, rfl, h2⟩

/-- An eigenvector of `A²` is in the domain of `A`, and `A A u = c u`. -/
theorem square_data {A H : E →ₗ.[ℂ] E} (hH : naturalComp A A = H) {c : ℂ} {u : E} (hu : u ∈ eigenspace H c) :
    ∃ (h : u ∈ A.domain) (h' : A ⟨u, h⟩ ∈ A.domain), A ⟨A ⟨u, h⟩, h'⟩ = c • u := by
  subst hH
  obtain ⟨h, h2⟩ := mem_eigenspace.mp hu
  exact ⟨naturalComp_domain_le h, naturalComp_apply_mem ⟨u, h⟩, (naturalComp_apply ⟨u, h⟩).symm.trans h2⟩

theorem output_mem_of_square {A B H : E →ₗ.[ℂ] E} (hH : naturalComp A A = H) (hAB : A.domain = B.domain) {u : E}
    (hu : u ∈ H.domain) : ∃ h : u ∈ A.domain, A ⟨u, h⟩ ∈ B.domain := by
  subst hH
  obtain ⟨h, h'⟩ := naturalComp_mem_domain.mp hu
  exact ⟨h, hAB ▸ h'⟩

/-- `A` preserves the eigenspaces of `A²`. -/
theorem eigenvector_step {A H : E →ₗ.[ℂ] E} (hH : naturalComp A A = H) {c : ℂ} {u : E} (hu : u ∈ eigenspace H c)
    (h : u ∈ A.domain) : A ⟨u, h⟩ ∈ eigenspace H c := by
  obtain ⟨_, h', h2⟩ := square_data hH hu
  subst hH
  have hcu : A ⟨A ⟨u, h⟩, h'⟩ ∈ A.domain := by rw [h2]; exact A.domain.smul_mem c h
  have hdom : A ⟨u, h⟩ ∈ (naturalComp A A).domain := naturalComp_mem_domain.mpr ⟨h', hcu⟩
  refine mem_eigenspace.mpr ⟨hdom, ?_⟩
  have e : (⟨A ⟨A ⟨u, h⟩, h'⟩, hcu⟩ : A.domain) = c • ⟨u, h⟩ := Subtype.ext h2
  calc naturalComp A A ⟨A ⟨u, h⟩, hdom⟩ = A ⟨A ⟨A ⟨u, h⟩, h'⟩, hcu⟩ := naturalComp_apply ⟨A ⟨u, h⟩, hdom⟩
    _ = c • A ⟨u, h⟩ := by rw [e, A.map_smul]

/-- The operator induced by `A` on an eigenspace of `A²`. -/
def eigenMap {A H : E →ₗ.[ℂ] E} (hH : naturalComp A A = H) (c : ℂ) : eigenspace H c →ₗ[ℂ] eigenspace H c where
  toFun u := ⟨A ⟨u, (square_data hH u.property).1⟩, eigenvector_step hH u.property _⟩
  map_add' u v := Subtype.ext (A.map_add ⟨u, _⟩ ⟨v, _⟩)
  map_smul' r u := Subtype.ext (A.map_smul r ⟨u, _⟩)

theorem eigenspace_dvd_abstract (k : ℕ) (A : Fin (2 * k) → E →ₗ.[ℂ] E) (H : E →ₗ.[ℂ] E)
    (hH : ∀ a, naturalComp (A a) (A a) = H)
    (hanti : ∀ a b, a ≠ b → ∀ (u : (A a).domain) (u' : (A b).domain), (u : E) = u' →
      ∀ (hBu : A b u' ∈ (A a).domain) (hAu : A a u ∈ (A b).domain), A a ⟨A b u', hBu⟩ = -A b ⟨A a u, hAu⟩)
    (c : ℂ) (hc : c ≠ 0) [FiniteDimensional ℂ (eigenspace H c)] :
    2 ^ k ∣ Module.finrank ℂ (eigenspace H c) := by
  refine FCP.CliffordDimension.clifford_dvd k (eigenspace H c)
    (fun i => if h : i < 2 * k then eigenMap (hH ⟨i, h⟩) c else 0) c hc (fun i hi v => ?_) (fun i hi j hj hij v => ?_)
  · simp only [dite_eq_left hi]
    exact Subtype.ext (square_data (hH ⟨i, hi⟩) v.property).2.2
  · simp only [dite_eq_left hi, dite_eq_left hj]
    exact Subtype.ext (hanti ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h)) ⟨v, _⟩ ⟨v, _⟩ rfl _ _)

end Abstract

/-! ### The physical charges. -/

/-- Transport at an abstract output type, as in CSQ-F0: no reduction of the concrete smooth core is needed. -/
theorem mixed_pairing_of_symmetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {x af bf ag bg abg bag : F} (ha : inner ℂ af bg = inner ℂ x abg) (hb : inner ℂ bf ag = inner ℂ x bag)
    (h : abg + bag = 0) : inner ℂ af bg + inner ℂ bf ag = 0 := by
  rw [ha, hb, ← inner_add_right, h, inner_zero_right]

/-- The core relation, embedded in `L²`, for an arbitrary linear embedding. -/
theorem embed_zero {D F : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup F] [Module ℂ F] (J : D →ₗ[ℂ] F)
    {p q : D} (h : p + q = 0) : J p + J q = 0 := by
  rw [← map_add, h, map_zero]

theorem core_mixed_pairing {a b : SpinIndex} (hab : a ≠ b) (f g : pairedGaugeData.invariantCore) :
    inner ℂ (coreToL2 (pairedAlgebraData.charge a f.val)) (coreToL2 (pairedAlgebraData.charge b g.val)) +
      inner ℂ (coreToL2 (pairedAlgebraData.charge b f.val)) (coreToL2 (pairedAlgebraData.charge a g.val)) = 0 := by
  have ha := pairedAlgebraData.charge_symmetric a f.val (pairedAlgebraData.charge b g.val)
  have hb := pairedAlgebraData.charge_symmetric b f.val (pairedAlgebraData.charge a g.val)
  have h := embed_zero (coreToL2 (N := 2)) (FCP.MixedAnticommutators.mixed_anticommutator hab g)
  exact mixed_pairing_of_symmetric ha hb h

/-- A vanishing sesquilinear expression passes to the closure in both arguments. -/
theorem zero_on_closure {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Set X) (U V : X → F) (hU : Continuous U) (hV : Continuous V)
    (h : ∀ x ∈ S, ∀ y ∈ S, inner ℂ (U x) (V y) + inner ℂ (V x) (U y) = 0)
    {x y : X} (hx : x ∈ closure S) (hy : y ∈ closure S) : inner ℂ (U x) (V y) + inner ℂ (V x) (U y) = 0 := by
  have h1 : ∀ p ∈ S, inner ℂ (U p) (V y) + inner ℂ (V p) (U y) = 0 := fun p hp =>
    closure_minimal (t := {q | inner ℂ (U p) (V q) + inner ℂ (V p) (U q) = 0}) (fun q hq => h p hp q hq)
      (isClosed_eq ((continuous_const.inner hV).add (continuous_const.inner hU)) continuous_const) hy
  exact closure_minimal (t := {p | inner ℂ (U p) (V y) + inner ℂ (V p) (U y) = 0}) h1
    (isClosed_eq ((hU.inner continuous_const).add (hV.inner continuous_const)) continuous_const) hx

theorem joint_mixed_pairing {D E F ι : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : D → E) (A : ι → D → F) (a b : ι)
    (h : ∀ f g : D, inner ℂ (A a f) (A b g) + inner ℂ (A b f) (A a g) = 0) {p q : E × (ι → F)}
    (hp : p ∈ closure (Set.range (fun f : D => (J f, fun i => A i f))))
    (hq : q ∈ closure (Set.range (fun f : D => (J f, fun i => A i f)))) :
    inner ℂ (p.2 a) (q.2 b) + inner ℂ (p.2 b) (q.2 a) = 0 :=
  zero_on_closure _ (fun v : E × (ι → F) => v.2 a) (fun v => v.2 b) ((continuous_apply a).comp continuous_snd)
    ((continuous_apply b).comp continuous_snd) (by rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩; exact h f g) hp hq

theorem graph_mixed_pairing {a b : SpinIndex} (hab : a ≠ b) (p q : FullL2 2 × (SpinIndex → FullL2 2))
    (hp : p ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (hq : q ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    inner ℂ (p.2 a) (q.2 b) + inner ℂ (p.2 b) (q.2 a) = 0 := by
  have he := source_joint_closed_graph_eq pairedAlgebraData pairedGaugeData
  change p ∈ (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :
    Set (FullL2 2 × (SpinIndex → FullL2 2))) at hp
  change q ∈ (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :
    Set (FullL2 2 × (SpinIndex → FullL2 2))) at hq
  rw [he] at hp hq
  exact joint_mixed_pairing (fun f : pairedGaugeData.invariantCore => coreToL2 f.val)
    (fun i (f : pairedGaugeData.invariantCore) => coreToL2 (pairedAlgebraData.charge i f.val))
    a b (core_mixed_pairing hab) hp hq

/-- Coordinates of the closed charge column are the individual closed charges; kept dimension-parametric. -/
theorem source_mixed_pairing {N : ℕ} (M : AlgebraData N) (G : M.GaugeData) (a b : SpinIndex)
    (hn : ∀ (c : SpinIndex) (f : G.invariantCore) (d : SpinIndex),
      ‖coreToL2 (M.charge d f.val)‖ = ‖coreToL2 (M.charge c f.val)‖)
    (hp : ∀ p q : FullL2 N × (SpinIndex → FullL2 N), p ∈ originalMinimalClosedGraph M G →
      q ∈ originalMinimalClosedGraph M G → inner ℂ (p.2 a) (q.2 b) + inner ℂ (p.2 b) (q.2 a) = 0)
    (u v : (originalMinimalPhysicalHilbertChargeColumn M G).domain)
    (x y : (individualPhysicalOperator M G a).domain) (x' y' : (individualPhysicalOperator M G b).domain)
    (hx : (x : G.physicalSpace) = u) (hy : (y : G.physicalSpace) = v)
    (hx' : (x' : G.physicalSpace) = u) (hy' : (y' : G.physicalSpace) = v) :
    inner ℂ (individualPhysicalOperator M G a x) (individualPhysicalOperator M G b y') +
      inner ℂ (individualPhysicalOperator M G b x') (individualPhysicalOperator M G a y) = 0 := by
  have h := hp _ _ (source_column_point M G u) (source_column_point M G v)
  have h1 := source_output_of_common_input M G a (hn a) u x hx
  have h2 := source_output_of_common_input M G b (hn b) v y' hy'
  have h3 := source_output_of_common_input M G b (hn b) u x' hx'
  have h4 := source_output_of_common_input M G a (hn a) v y hy
  change inner ℂ (individualPhysicalOperator M G a x : FullL2 N) (individualPhysicalOperator M G b y' : FullL2 N) +
    inner ℂ (individualPhysicalOperator M G b x' : FullL2 N) (individualPhysicalOperator M G a y : FullL2 N) = 0
  rw [← h1, ← h2, ← h3, ← h4]
  exact h

local notation "A₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- The polarised relation on the common closed domain. -/
theorem closed_mixed_pairing {a b : SpinIndex} (hab : a ≠ b) (x y : (A₀ a).domain) (x' y' : (A₀ b).domain)
    (hx : (x : pairedGaugeData.physicalSpace) = x') (hy : (y : pairedGaugeData.physicalSpace) = y') :
    inner ℂ (A₀ a x) (A₀ b y') + inner ℂ (A₀ b x') (A₀ a y) = 0 :=
  source_mixed_pairing pairedAlgebraData pairedGaugeData a b (fun c f d => paired_core_charge_norm c d f)
    (graph_mixed_pairing hab) ⟨x, by rw [← paired_native_domain_eq a]; exact x.property⟩
    ⟨y, by rw [← paired_native_domain_eq a]; exact y.property⟩ x y x' y' rfl rfl hx.symm hy.symm

theorem closed_symmetric (a : SpinIndex) (x y : (A₀ a).domain) :
    inner ℂ (A₀ a x) (y : pairedGaugeData.physicalSpace) = inner ℂ (x : pairedGaugeData.physicalSpace) (A₀ a y) := by
  let : CompleteSpace pairedGaugeData.physicalSpace :=
    pairedGaugeData.physicalSpace_closed.isComplete.completeSpace_coe
  have h := LinearPMap.adjoint_isFormalAdjoint (paired_native_domain_dense a)
  rw [show (A₀ a).adjoint = A₀ a from paired_native_selfAdjoint a] at h
  exact h x y

/-- **Closed anticommutation.** -/
theorem closed_anticommute {a b : SpinIndex} (hab : a ≠ b) (u : (A₀ a).domain) (u' : (A₀ b).domain)
    (hu : (u : pairedGaugeData.physicalSpace) = u') (hBu : A₀ b u' ∈ (A₀ a).domain) (hAu : A₀ a u ∈ (A₀ b).domain) :
    A₀ a ⟨A₀ b u', hBu⟩ = -A₀ b ⟨A₀ a u, hAu⟩ :=
  anticommute_of_pairing (A₀ a) (A₀ b) (paired_native_domain_dense a)
    ((paired_native_domain_eq a).trans (paired_native_domain_eq b).symm) (closed_symmetric a) (closed_symmetric b)
    (fun x y x' y' hx hy => closed_mixed_pairing hab x y x' y' hx hy) u u' hu hBu hAu

/-- For `u ∈ Dom H` the two compositions are defined, so the previous statement is not vacuous. -/
theorem output_mem_domain (a b : SpinIndex) (u : pairedGaugeData.physicalSpace) (hu : u ∈ (H₀).domain) :
    ∃ h : u ∈ (A₀ a).domain, A₀ a ⟨u, h⟩ ∈ (A₀ b).domain :=
  output_mem_of_square (paired_native_common_square a)
    ((paired_native_domain_eq a).trans (paired_native_domain_eq b).symm) hu

/-- **Multiplet divisibility.** -/
theorem eigenspace_dvd (c : ℂ) (hc : c ≠ 0) [FiniteDimensional ℂ (eigenspace H₀ c)] :
    256 ∣ Module.finrank ℂ (eigenspace H₀ c) :=
  eigenspace_dvd_abstract 8 (fun a : Fin (2 * 8) => A₀ a) H₀ paired_native_common_square
    (fun _ _ hab u u' hu hBu hAu => closed_anticommute hab u u' hu hBu hAu) c hc

#print axioms closed_mixed_pairing
#print axioms closed_anticommute
#print axioms output_mem_domain
#print axioms eigenspace_dvd

end
end FCP.ClosedMultiplet
