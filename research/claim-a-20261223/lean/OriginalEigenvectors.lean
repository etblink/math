import HeavySplit

/-! LOCAL CANDIDATE, not qualified. From eigenvectors of a restricted form to eigenvectors of the original closed Hamiltonian.

`eig_le`: if every `φ ∈ D'` is a graph limit of functions `f + g` with `f ∈ D` and `g` orthogonal to `D` for the inner product and the form, then eigenvectors of the
form closed from `D` are eigenvectors of the form closed from `D'`. `eig_iff_hamiltonian`: for `D'` the gauge-invariant core, these are exactly the eigenvectors of the
upstream self-adjoint operator `originalMinimalPhysicalNormalizedHamiltonian`. -/
set_option autoImplicit false

namespace FCP.OriginalEigenvectors
noncomputable section
open Filter Topology FCP.FormSpectrum

section Abstract
variable {V E κ : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : V →ₗ[ℂ] E} {Q : κ → Module.End ℂ V} {D D' : Submodule ℂ V}

theorem eig_le (hD : D ≤ D') (h : ∀ φ ∈ D', ∃ ψ : ℕ → V, (∀ n, ∃ f ∈ D, ∃ g, ψ n = f + g ∧ ∀ k ∈ D, inner ℂ (e k) (e g) = (0 : ℂ) ∧
      ∑ α, inner ℂ (e (Q α k)) (e (Q α g)) = (0 : ℂ)) ∧ Tendsto (fun n => e (ψ n)) atTop (𝓝 (e φ)) ∧
      ∀ α, Tendsto (fun n => e (Q α (ψ n))) atTop (𝓝 (e (Q α φ)))) (l : ℝ) : eig e Q D l ≤ eig e Q D' l := by
  rintro _ ⟨k, hk, rfl, hw⟩
  refine ⟨k, Submodule.topologicalClosure_mono (Submodule.map_mono hD) hk, rfl, fun φ hφ => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h φ hφ
  have h4 : ∀ n, ∑ α, inner ℂ (k (some α)) (e (Q α (ψ n))) = ((16 * l : ℝ) : ℂ) * inner ℂ (k none) (e (ψ n)) := fun n => by
    obtain ⟨f, hf, g, h5, h6⟩ := h1 n
    have h7 : inner ℂ (k none) (e g) = (0 : ℂ) := dom_induction (e := e) (Q := Q) (D := D) (p := fun k => inner ℂ (k none) (e g) = (0 : ℂ))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => (h6 f hf).1) ⟨k, hk⟩
    have h8 : ∑ α, inner ℂ (k (some α)) (e (Q α g)) = (0 : ℂ) := dom_induction (e := e) (Q := Q) (D := D)
      (p := fun k => ∑ α, inner ℂ (k (some α)) (e (Q α g)) = (0 : ℂ)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => (h6 f hf).2) ⟨k, hk⟩
    rw [h5]
    simp only [map_add, inner_add_right, Finset.sum_add_distrib, h7, h8, hw f hf, add_zero]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun α _ => Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (h3 α)) ?_
  exact ((Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds h2).const_mul _).congr fun n => (h4 n).symm

/-- The closed graph in `E × (κ → E)`. -/
def pairGraph (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V) : Submodule ℂ (E × (κ → E)) :=
  (D.map (e.prod (LinearMap.pi fun α => e.comp (Q α)))).topologicalClosure

omit [Fintype κ] in
theorem pair_mem {f : V} (hf : f ∈ D) : (e f, fun α => e (Q α f)) ∈ pairGraph e Q D :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)

omit [Fintype κ] in
/-- Closed conditions pass from `D` to the closed graph. -/
theorem pair_induction {p : E × (κ → E) → Prop} (hp : IsClosed {q | p q}) (h : ∀ f ∈ D, p (e f, fun α => e (Q α f))) {q : E × (κ → E)}
    (hq : q ∈ pairGraph e Q D) : p q := by
  have h1 : (D.map (e.prod (LinearMap.pi fun α => e.comp (Q α))) : Set (E × (κ → E))) ⊆ {q | p q} := by rintro _ ⟨f, hf, rfl⟩; exact h f hf
  exact closure_minimal h1 hp hq

theorem dom_pair {k : FormSpectrum.Graph E κ} (hk : k ∈ dom e Q D) : (k none, fun α => k (some α)) ∈ pairGraph e Q D :=
  dom_induction (e := e) (Q := Q) (D := D) (p := fun k => (k none, fun α => k (some α)) ∈ pairGraph e Q D)
    ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun f hf => pair_mem hf) ⟨k, hk⟩

/-- A point of the closed graph, as a point of the form domain. -/
def point (q : E × (κ → E)) : FormSpectrum.Graph E κ := WithLp.toLp 2 fun j => j.elim q.1 q.2

theorem pair_dom {q : E × (κ → E)} (hq : q ∈ pairGraph e Q D) : point q ∈ dom e Q D := by
  refine pair_induction (e := e) (Q := Q) (D := D) (p := fun q => point q ∈ dom e Q D) ?_ (fun f hf => lift_mem hf) hq
  refine (Submodule.isClosed_topologicalClosure _).preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
  cases j with
  | none => exact continuous_fst
  | some α => exact (continuous_apply α).comp continuous_snd

/-- The eigenvector equation, tested on the closed graph. -/
theorem eig_pair (l : ℝ) (u : E) : u ∈ eig e Q D l ↔ ∃ y : κ → E, (u, y) ∈ pairGraph e Q D ∧
    ∀ q ∈ pairGraph e Q D, inner ℂ ((l : ℂ) • u) q.1 = (1 / 16 : ℂ) * ∑ α, inner ℂ (y α) (q.2 α) := by
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    refine ⟨_, dom_pair hk, fun q hq => ?_⟩
    refine pair_induction (e := e) (Q := Q) (D := D) (p := fun q => inner ℂ ((l : ℂ) • k none) q.1 = (1 / 16 : ℂ) * ∑ α, inner ℂ (k (some α)) (q.2 α))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) hq
    rw [h f hf, inner_smul_left, Complex.conj_ofReal]; push_cast; ring
  · rintro ⟨y, hy, h⟩
    refine ⟨_, pair_dom hy, rfl, fun f hf => ?_⟩
    have h3 := h _ (pair_mem hf)
    rw [inner_smul_left, Complex.conj_ofReal] at h3
    change ∑ α, inner ℂ (y α) (e (Q α f)) = _ * inner ℂ u (e f)
    push_cast; linear_combination (-16 : ℂ) * h3

/-- Eigenvectors of an operator given by a weak form, on the graph of the column. -/
theorem operator_iff (K : Submodule ℂ E) (T : K →ₗ.[ℂ] PiLp 2 (fun _ : κ => E)) (H : K →ₗ.[ℂ] K) (S : Submodule ℂ (E × (κ → E)))
    (c1 : ∀ v : T.domain, (((v : K) : E), WithLp.ofLp (T v)) ∈ S) (c2 : ∀ q ∈ S, ∃ v : T.domain, ((v : K) : E) = q.1 ∧ T v = WithLp.toLp 2 q.2)
    (hd : H.domain ≤ T.domain) (hw : ∀ (u : T.domain) (w : K), (∀ v : T.domain, inner ℂ w (v : K) = (1 / 16 : ℂ) * inner ℂ (T u) (T v)) ↔
      ∃ h : (u : K) ∈ H.domain, w = H ⟨u, h⟩) (l : ℝ) (u : E) :
    (∃ y : κ → E, (u, y) ∈ S ∧ ∀ q ∈ S, inner ℂ ((l : ℂ) • u) q.1 = (1 / 16 : ℂ) * ∑ α, inner ℂ (y α) (q.2 α)) ↔
      ∃ x : H.domain, ((x : K) : E) = u ∧ H x = (l : ℂ) • (x : K) := by
  constructor
  · rintro ⟨y, h1, h⟩
    obtain ⟨x, hx, hy⟩ := c2 (u, y) h1
    replace hx : ((x : K) : E) = u := hx
    subst hx
    obtain ⟨h4, h5⟩ := (hw x ((l : ℂ) • (x : K))).mp fun v => by
      rw [hy, PiLp.inner_apply]; exact h _ (c1 v)
    exact ⟨⟨(x : K), h4⟩, rfl, h5.symm⟩
  · rintro ⟨x, rfl, h⟩
    have h1 := (hw ⟨x, hd x.2⟩ ((l : ℂ) • (x : K))).mpr ⟨x.2, h.symm⟩
    refine ⟨_, c1 ⟨x, hd x.2⟩, fun q hq => ?_⟩
    obtain ⟨g, hg, hy⟩ := c2 q hq
    have h3 := h1 g
    rw [hy, PiLp.inner_apply] at h3
    rw [← hg]
    exact h3
end Abstract

section Hamiltonian
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE

variable (A : AlgebraData 2) (B : A.GaugeData)

/-- The charges on the core. -/
def chargeEnd (α : SpinIndex) : Module.End ℂ (SmoothCore 2) := A.charge α

/-- The original closed graph. -/
theorem graph_eq : originalMinimalClosedGraph A B = pairGraph (coreToL2 (N := 2)) (chargeEnd A) B.invariantCore := by
  unfold originalMinimalClosedGraph pairGraph
  congr 1
  unfold originalMinimalCoreGraph
  rw [← LinearMap.prod_comp, LinearMap.range_comp, Submodule.range_subtype]
  rfl

/-- The graph of the closed charge column lies in the original closed graph. -/
theorem column_graph (v : (originalMinimalPhysicalHilbertChargeColumn A B).domain) : (((v : B.physicalSpace) : FullL2 2),
    originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn A B v)) ∈ originalMinimalClosedGraph A B := by
  have h : ((v : B.physicalSpace), originalMinimalPhysicalHilbertChargeColumn A B v) ∈ originalMinimalPhysicalHilbertChargeGraph A B := by
    rw [← originalMinimalPhysicalHilbertChargeColumn_graph_eq]; exact (originalMinimalPhysicalHilbertChargeColumn A B).mem_graph v
  exact (originalMinimalPhysicalHilbertChargeGraph_mem_iff A B _).mp h

/-- Points of the original closed graph come from the closed charge column. -/
theorem exists_column (q : FullL2 2 × (SpinIndex → FullL2 2)) (hq : q ∈ originalMinimalClosedGraph A B) :
    ∃ v : (originalMinimalPhysicalHilbertChargeColumn A B).domain, ((v : B.physicalSpace) : FullL2 2) = q.1 ∧
      originalMinimalPhysicalHilbertChargeColumn A B v = WithLp.toLp 2 q.2 := by
  have h2 : ((⟨q.1, originalMinimalClosedGraph_input_physical A B hq⟩ : B.physicalSpace), (WithLp.toLp 2 q.2 : PiLp 2 (fun _ : SpinIndex => FullL2 2))) ∈
      (originalMinimalPhysicalHilbertChargeColumn A B).graph := by
    rw [originalMinimalPhysicalHilbertChargeColumn_graph_eq]
    exact (originalMinimalPhysicalHilbertChargeGraph_mem_iff A B _).mpr hq
  obtain ⟨g, hg, hy⟩ := (LinearPMap.mem_graph_iff _).mp h2
  exact ⟨g, congrArg Subtype.val hg, hy⟩

/-- The upstream weak-form characterization, on the original closed graph. -/
theorem graph_iff_hamiltonian (l : ℝ) (u : FullL2 2) : (∃ y : SpinIndex → FullL2 2, (u, y) ∈ originalMinimalClosedGraph A B ∧
      ∀ q ∈ originalMinimalClosedGraph A B, inner ℂ ((l : ℂ) • u) q.1 = (1 / 16 : ℂ) * ∑ α, inner ℂ (y α) (q.2 α)) ↔
    ∃ x : (originalMinimalPhysicalNormalizedHamiltonian A B).domain, ((x : B.physicalSpace) : FullL2 2) = u ∧
      originalMinimalPhysicalNormalizedHamiltonian A B x = (l : ℂ) • (x : B.physicalSpace) :=
  operator_iff B.physicalSpace (originalMinimalPhysicalHilbertChargeColumn A B) (originalMinimalPhysicalNormalizedHamiltonian A B) (originalMinimalClosedGraph A B)
    (column_graph A B) (exists_column A B) (FCP.BFSSCSQF2.source_hamiltonian_domain_le A B) (originalMinimalPhysicalNormalizedHamiltonian_weakForm_iff A B) l u

/-- **Eigenvectors of the form closed from the gauge-invariant core are the eigenvectors of the original Hamiltonian**, and conversely. -/
theorem eig_iff_hamiltonian (l : ℝ) (u : FullL2 2) : u ∈ eig (coreToL2 (N := 2)) (chargeEnd A) B.invariantCore l ↔
    ∃ x : (originalMinimalPhysicalNormalizedHamiltonian A B).domain, ((x : B.physicalSpace) : FullL2 2) = u ∧
      originalMinimalPhysicalNormalizedHamiltonian A B x = (l : ℂ) • (x : B.physicalSpace) := by
  have key := eig_pair (e := coreToL2 (N := 2)) (Q := chargeEnd A) (D := B.invariantCore) l u
  rw [← graph_eq A B] at key
  exact key.trans (graph_iff_hamiltonian A B l u)
end Hamiltonian

#print axioms eig_le
#print axioms eig_iff_hamiltonian
end
end FCP.OriginalEigenvectors
