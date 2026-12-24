import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! LOCAL CANDIDATE, not qualified. Spectrum of a closed form with compact embedding, abstractly.

`e : V → E` is an injective linear map with dense range into a Hilbert space, `Q_α` finitely many operators on `V`, symmetric for the inner product of `E`,
and `D ⊆ V` a subspace. `K` is the closure of `{(f, Q_α f) : f ∈ D}` in `E^{1+κ}`: the domain of the closed form `(1/16) Σ ‖Q_α f‖²` restricted to `D`,
with its graph norm. The first component `K → E` is injective. If it is compact, the form has discrete spectrum on the closure of `e D`: eigenspaces are
finite dimensional, finitely many eigenvalues lie below any bound, and the eigenvectors span a dense subspace of the closure of `e D`. -/
set_option autoImplicit false

namespace FCP.FormSpectrum
noncomputable section
open Filter Topology

variable {V E κ : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `E^{1+κ}` with the Hilbert norm. -/
abbrev Graph (E κ : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := PiLp 2 (fun _ : Option κ => E)

/-- `f ↦ (f, Q_α f)`. -/
def lift (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) : V →ₗ[ℂ] Graph E κ where
  toFun f := WithLp.toLp 2 fun i => i.elim (e f) fun α => e (Q α f)
  map_add' f g := by ext i; cases i <;> simp
  map_smul' r f := by ext i; cases i <;> simp

/-- Domain of the closed form, inside the graph space. -/
def dom (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V) : Submodule ℂ (Graph E κ) := (D.map (lift e Q)).topologicalClosure

/-- The embedding of the form domain. -/
def emb (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V) : dom e Q D →L[ℂ] E :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option κ => E) none).comp (dom e Q D).subtypeL

variable {e : V →ₗ[ℂ] E} {Q : κ → Module.End ℂ V} {D : Submodule ℂ V}

theorem emb_apply (k : dom e Q D) : emb e Q D k = (k : Graph E κ) none := rfl

theorem lift_mem {f : V} (hf : f ∈ D) : lift e Q f ∈ dom e Q D := Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)

/-- Closed conditions pass from `D` to the form domain. -/
theorem dom_induction {p : Graph E κ → Prop} (hp : IsClosed {k | p k}) (h : ∀ f ∈ D, p (lift e Q f)) (k : dom e Q D) : p k := by
  have h1 : (D.map (lift e Q) : Set (Graph E κ)) ⊆ {k | p k} := by rintro _ ⟨f, hf, rfl⟩; exact h f hf
  exact closure_minimal h1 hp k.2

theorem inner_graph (k h : Graph E κ) : inner ℂ k h = inner ℂ (k none) (h none) + ∑ α, inner ℂ (k (some α)) (h (some α)) := by
  rw [PiLp.inner_apply, Fintype.sum_option]

/-- **The form is closable:** the embedding is injective. -/
theorem emb_injective (hd : DenseRange e) (hQ : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g))) : Function.Injective (emb e Q D) := by
  refine (injective_iff_map_eq_zero _).mpr fun k hk => ?_
  have h1 : ∀ α g, inner ℂ ((k : Graph E κ) (some α)) (e g) = inner ℂ ((k : Graph E κ) none) (e (Q α g)) := fun α g =>
    dom_induction (p := fun k => inner ℂ (k (some α)) (e g) = inner ℂ (k none) (e (Q α g)))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun f _ => hQ α f g) k
  rw [emb_apply] at hk
  refine Subtype.ext (PiLp.ext fun i => ?_)
  cases i with
  | none => exact hk
  | some α => exact hd.eq_zero_of_inner_left (𝕜 := ℂ) fun g => by rw [h1, hk, inner_zero_left]

/-- **Eigenvectors of the closed form on `D`:** `u` is the first component of some `k` in the form domain, and `(1/16) Σ ⟨k_α, Q_α f⟩ = l ⟨u, f⟩` for `f ∈ D`. -/
def eig (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V) (l : ℝ) : Submodule ℂ E where
  carrier := {u | ∃ k ∈ dom e Q D, k none = u ∧ ∀ f ∈ D, ∑ α, inner ℂ (k (some α)) (e (Q α f)) = ((16 * l : ℝ) : ℂ) * inner ℂ u (e f)}
  zero_mem' := ⟨0, Submodule.zero_mem _, rfl, fun f _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, hk, rfl, h⟩ ⟨k', hk', rfl, h'⟩
    refine ⟨k + k', Submodule.add_mem _ hk hk', rfl, fun f hf => ?_⟩
    simp only [PiLp.add_apply, inner_add_left, Finset.sum_add_distrib, h f hf, h' f hf, mul_add]
  smul_mem' := by
    rintro r _ ⟨k, hk, rfl, h⟩
    refine ⟨r • k, Submodule.smul_mem _ r hk, rfl, fun f hf => ?_⟩
    simp only [PiLp.smul_apply, inner_smul_left, ← Finset.mul_sum, h f hf]; ring

/-- The equation against the whole form domain, as an equation for the graph inner product. -/
theorem eig_iff (l : ℝ) (u : E) : u ∈ eig e Q D l ↔ ∃ k : dom e Q D, emb e Q D k = u ∧ ∀ h : dom e Q D, inner ℂ k h = ((1 + 16 * l : ℝ) : ℂ) * inner ℂ u (emb e Q D h) := by
  have key : ∀ x y z : ℂ, x + y = ((1 + 16 * l : ℝ) : ℂ) * x ↔ y = ((16 * l : ℝ) : ℂ) * x := fun x y z => by
    push_cast; constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    refine ⟨⟨k, hk⟩, rfl, fun g => ?_⟩
    refine dom_induction (p := fun g => inner ℂ k g = ((1 + 16 * l : ℝ) : ℂ) * inner ℂ (k none) (g none)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) g
    rw [inner_graph]
    exact (key _ _ 0).mpr (h f hf)
  · rintro ⟨k, rfl, h⟩
    refine ⟨k, k.2, rfl, fun f hf => ?_⟩
    have h1 := h ⟨lift e Q f, lift_mem hf⟩
    rw [Submodule.coe_inner, inner_graph] at h1
    exact (key _ _ 0).mp h1

theorem dom_smul_left (r : ℂ) (x y : dom e Q D) : inner ℂ (r • x) y = (starRingEnd ℂ) r * inner ℂ x y := inner_smul_left (x : Graph E κ) (y : Graph E κ) r

/-- Eigenvectors through sequences in `D`. -/
theorem eig_iff_seq (l : ℝ) (u : E) : u ∈ eig e Q D l ↔ ∃ (k : κ → E) (f : ℕ → V), (∀ n, f n ∈ D) ∧ Tendsto (fun n => e (f n)) atTop (𝓝 u) ∧
    (∀ α, Tendsto (fun n => e (Q α (f n))) atTop (𝓝 (k α))) ∧ ∀ g ∈ D, (1 / 16 : ℂ) * ∑ α, inner ℂ (k α) (e (Q α g)) = (l : ℂ) * inner ℂ u (e g) := by
  have key : ∀ x y : ℂ, x = ((16 * l : ℝ) : ℂ) * y ↔ (1 / 16 : ℂ) * x = (l : ℂ) * y := fun x y => by
    push_cast; constructor <;> intro h
    · linear_combination (1 / 16 : ℂ) * h
    · linear_combination (16 : ℂ) * h
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hk
    choose f hf hfg using hg
    have hc : ∀ j, Tendsto (fun n => g n j) atTop (𝓝 (k j)) := fun j =>
      ((PiLp.continuous_apply 2 (fun _ : Option κ => E) j).tendsto k).comp hlim
    refine ⟨fun α => k (some α), f, hf, ?_, fun α => ?_, fun g hg => (key _ _).mp (h g hg)⟩
    · exact (hc none).congr fun n => by rw [← hfg]; rfl
    · exact (hc (some α)).congr fun n => by rw [← hfg]; rfl
  · rintro ⟨k, f, hf, h0, h1, h⟩
    let q : Graph E κ := WithLp.toLp 2 fun j => j.elim u k
    refine ⟨q, ?_, rfl, fun g hg => (key _ _).mpr (h g hg)⟩
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => lift e Q (f n), fun n => ⟨f n, hf n, rfl⟩, ?_⟩
    refine ((PiLp.continuous_toLp 2 (fun _ : Option κ => E)).tendsto _).comp (tendsto_pi_nhds.mpr fun j => ?_)
    cases j with
    | none => exact h0
    | some α => exact h1 α

/-- A lower bound on `D` bounds the eigenvalues. -/
theorem eig_ge {ε : ℝ} (hε : ∀ f ∈ D, ε * ‖e f‖ ^ 2 ≤ 1 / 16 * ∑ α, ‖e (Q α f)‖ ^ 2) {l : ℝ} (h : eig e Q D l ≠ ⊥) : ε ≤ l := by
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, rfl, hk⟩ := (eig_iff l u).mp hu
  have nsq : ∀ x : E, inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have h1 := hk k
  rw [Submodule.coe_inner, inner_graph, nsq, Finset.sum_congr rfl fun α _ => nsq _, ← Complex.ofReal_sum, ← Complex.ofReal_add, nsq, ← Complex.ofReal_mul] at h1
  have h2 := Complex.ofReal_injective h1
  have h3 : ε * ‖(k : Graph E κ) none‖ ^ 2 ≤ 1 / 16 * ∑ α, ‖(k : Graph E κ) (some α)‖ ^ 2 :=
    dom_induction (p := fun k => ε * ‖k none‖ ^ 2 ≤ 1 / 16 * ∑ α, ‖k (some α)‖ ^ 2) (isClosed_le (by fun_prop) (by fun_prop)) hε k
  rw [emb_apply] at h0 h2
  have h4 : 0 < ‖(k : Graph E κ) none‖ ^ 2 := pow_pos (norm_pos_iff.mpr h0) 2
  refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) h4
  linarith

section Compact
variable [CompleteSpace E]

instance : CompleteSpace (dom e Q D) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- `ι ι*`, the inverse of `1 + 16 H` on the closure of `e D`, zero on its complement. -/
def res (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V) : E →L[ℂ] E := (emb e Q D).comp (ContinuousLinearMap.adjoint (emb e Q D))

theorem res_symmetric : (res e Q D : E →L[ℂ] E).toLinearMap.IsSymmetric := fun x y => by
  change inner ℂ (emb e Q D (ContinuousLinearMap.adjoint (emb e Q D) x)) y = inner ℂ x (emb e Q D (ContinuousLinearMap.adjoint (emb e Q D) y))
  rw [← ContinuousLinearMap.adjoint_inner_right (emb e Q D), ContinuousLinearMap.adjoint_inner_left (emb e Q D)]

/-- Eigenvectors of the form are the eigenvectors of `ι ι*`. -/
theorem eig_res {l : ℝ} {u : E} (hu : u ∈ eig e Q D l) : ((1 + 16 * l : ℝ) : ℂ) • res e Q D u = u := by
  obtain ⟨k, rfl, h⟩ := (eig_iff l u).mp hu
  have h1 : k = ((1 + 16 * l : ℝ) : ℂ) • ContinuousLinearMap.adjoint (emb e Q D) (emb e Q D k) := ext_inner_right ℂ fun g => by
    rw [h g, dom_smul_left, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [h1, map_smul]
  rfl

theorem res_eig {μ : ℂ} (hμ : μ ≠ 0) {u : E} (hu : res e Q D u = μ • u) : ∃ l : ℝ, u ∈ eig e Q D l := by
  by_cases h0 : u = 0
  · exact ⟨0, by rw [h0]; exact Submodule.zero_mem _⟩
  -- the eigenvalue is real
  have hr : ((μ.re : ℝ) : ℂ) = μ := by
    have h1 := res_symmetric (e := e) (Q := Q) (D := D) u u
    change inner ℂ (res e Q D u) u = inner ℂ u (res e Q D u) at h1
    rw [hu, inner_smul_left, inner_smul_right] at h1
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (fun h => h0 (inner_self_eq_zero.mp h)) h1)
  have hr0 : μ.re ≠ 0 := fun h => hμ (by rw [← hr, h, Complex.ofReal_zero])
  refine ⟨(μ.re⁻¹ - 1) / 16, (eig_iff _ u).mpr ⟨μ⁻¹ • ContinuousLinearMap.adjoint (emb e Q D) u, ?_, fun g => ?_⟩⟩
  · rw [map_smul]
    change μ⁻¹ • res e Q D u = u
    rw [hu, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · rw [dom_smul_left, ContinuousLinearMap.adjoint_inner_left, show (1 + 16 * ((μ.re⁻¹ - 1) / 16) : ℝ) = μ.re⁻¹ by ring, ← hr, ← Complex.ofReal_inv,
      Complex.conj_ofReal, Complex.ofReal_re]

omit [CompleteSpace E] in
theorem eig_nonneg {l : ℝ} (h : eig e Q D l ≠ ⊥) : 0 ≤ l := by
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, rfl, hk⟩ := (eig_iff l u).mp hu
  have h1 := hk k
  have h2 : inner ℂ k k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have h3 : inner ℂ (emb e Q D k) (emb e Q D k) = ((‖emb e Q D k‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [h2, h3, ← Complex.ofReal_mul] at h1
  have h4 : ‖k‖ ^ 2 = (1 + 16 * l) * ‖emb e Q D k‖ ^ 2 := Complex.ofReal_injective h1
  have h5 : ‖emb e Q D k‖ ^ 2 ≤ ‖k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (k : Graph E κ) none) 2
  have h6 : 0 < ‖emb e Q D k‖ ^ 2 := pow_pos (norm_pos_iff.mpr h0) 2
  nlinarith

omit [CompleteSpace E] in
theorem eig_le_closure (l : ℝ) : eig e Q D l ≤ (D.map e).topologicalClosure := by
  rintro _ ⟨k, hk, rfl, -⟩
  exact dom_induction (e := e) (Q := Q) (D := D) (p := fun k => k none ∈ (D.map e).topologicalClosure)
    ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun f hf => Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)) ⟨k, hk⟩

omit [CompleteSpace E] in
theorem eig_orthogonal {l l' : ℝ} (h : l ≠ l') {u v : E} (hu : u ∈ eig e Q D l) (hv : v ∈ eig e Q D l') : inner ℂ u v = 0 := by
  obtain ⟨k, rfl, hk⟩ := (eig_iff l u).mp hu
  obtain ⟨k', rfl, hk'⟩ := (eig_iff l' v).mp hv
  have h1 := hk k'
  have h2 := congrArg (starRingEnd ℂ) (hk' k)
  rw [inner_conj_symm, map_mul, Complex.conj_ofReal, inner_conj_symm, h1] at h2
  have h3 : (((1 + 16 * l : ℝ) : ℂ) - ((1 + 16 * l' : ℝ) : ℂ)) * inner ℂ (emb e Q D k) (emb e Q D k') = 0 := by rw [sub_mul, h2, sub_self]
  refine (mul_eq_zero.mp h3).resolve_left fun h4 => h ?_
  have h5 : (1 + 16 * l : ℝ) = 1 + 16 * l' := Complex.ofReal_injective (sub_eq_zero.mp h4)
  linarith

variable (hc : IsCompactOperator (emb e Q D))
include hc

theorem res_compact : IsCompactOperator (res e Q D) := hc.comp_clm _

theorem eig_finite (l : ℝ) : FiniteDimensional ℂ (eig e Q D l) := by
  by_cases h0 : eig e Q D l = ⊥
  · rw [h0]; infer_instance
  have hl := eig_nonneg h0
  have hp : ((1 + 16 * l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have := ContinuousLinearMap.finite_dimensional_eigenspace (res_compact hc) (((1 + 16 * l : ℝ) : ℂ)⁻¹) (inv_ne_zero hp)
  refine Submodule.finiteDimensional_of_le (S₂ := Module.End.eigenspace (res e Q D).toLinearMap (((1 + 16 * l : ℝ) : ℂ)⁻¹)) fun u hu => ?_
  refine Module.End.mem_eigenspace_iff.mpr ?_
  change res e Q D u = _
  conv_rhs => rw [← eig_res hu, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- **Completeness.** -/
theorem eig_complete : (⨆ l : ℝ, eig e Q D l).topologicalClosure = (D.map e).topologicalClosure := by
  set S := (D.map e).topologicalClosure with hS
  have hle : (⨆ l : ℝ, eig e Q D l) ≤ S := iSup_le eig_le_closure
  have hSc : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hSc.completeSpace_coe
  -- `ι ι*` vanishes on the complement of `S`
  have hker : ∀ t ∈ Sᗮ, res e Q D t = 0 := fun t ht => by
    have h1 : ContinuousLinearMap.adjoint (emb e Q D) t = 0 := ext_inner_right ℂ fun g => by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      refine (Submodule.mem_orthogonal' S t).mp ht _ ?_
      exact dom_induction (e := e) (Q := Q) (D := D) (p := fun k => k none ∈ S) (hSc.preimage (by fun_prop))
        (fun f hf => Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)) g
    change emb e Q D (ContinuousLinearMap.adjoint (emb e Q D) t) = 0
    rw [h1, map_zero]
  -- and only there
  have hker' : ∀ s, res e Q D s = 0 → s ∈ Sᗮ := fun s hs => by
    have h1 : inner ℂ (ContinuousLinearMap.adjoint (emb e Q D) s) (ContinuousLinearMap.adjoint (emb e Q D) s) = (0 : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change inner ℂ s (res e Q D s) = 0
      rw [hs, inner_zero_right]
    have h2 := inner_self_eq_zero.mp h1
    rw [hS, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal' _ s).mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have h3 := ContinuousLinearMap.adjoint_inner_left (emb e Q D) ⟨lift e Q f, lift_mem hf⟩ s
    rw [h2, inner_zero_left] at h3
    exact h3.symm
  refine le_antisymm (Submodule.topologicalClosure_minimal _ hle hSc) ?_
  have hO : (⨆ l : ℝ, eig e Q D l)ᗮ ≤ Sᗮ := fun u hu => by
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) u
    have h1 : s ∈ (⨆ μ, Module.End.eigenspace (res e Q D).toLinearMap μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      refine (Submodule.mem_orthogonal _ s).mpr fun w hw => ?_
      have hw1 : res e Q D w = μ • w := Module.End.mem_eigenspace_iff.mp hw
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at hw1
        exact (Submodule.mem_orthogonal' S w).mp (hker' w hw1) s hs
      · obtain ⟨l, hl⟩ := res_eig hμ hw1
        have h2 := (Submodule.mem_orthogonal _ (s + t)).mp hu w (Submodule.mem_iSup_of_mem l hl)
        rw [inner_add_right, (Submodule.mem_orthogonal S t).mp ht w (eig_le_closure l hl), add_zero] at h2
        exact h2
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (res_compact hc) res_symmetric, Submodule.mem_bot] at h1
    rw [h1, zero_add]; exact ht
  have h3 := Submodule.orthogonal_le hO
  rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal_eq_closure] at h3
  exact h3

omit [CompleteSpace E] in
/-- **Finitely many eigenvalues below any bound.** -/
theorem eig_discrete (L : ℝ) : {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥}.Finite := by
  by_contra hinf
  let x : ℕ ↪ {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥} := Set.Infinite.natEmbedding _ hinf
  -- normalised eigenvectors
  have hex : ∀ n, ∃ k : dom e Q D, ‖emb e Q D k‖ = 1 ∧ emb e Q D k ∈ eig e Q D (x n) ∧ ‖k‖ ^ 2 ≤ 1 + 16 * L := fun n => by
    obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (x n).2.2
    have hn : ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hm := Submodule.smul_mem _ ((‖u‖⁻¹ : ℝ) : ℂ) hu
    obtain ⟨k, hk, h⟩ := (eig_iff _ _).mp hm
    refine ⟨k, by rw [hk]; exact hn, by rw [hk]; exact hm, ?_⟩
    have h1 := h k
    rw [hk, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn] at h1
    have h2 : ((‖k‖ ^ 2 : ℝ) : ℂ) = ((1 + 16 * (x n : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; refine h1.trans ?_; simp
    have h3 : ‖k‖ ^ 2 = 1 + 16 * (x n : ℝ) := Complex.ofReal_injective h2
    rw [h3]; linarith [(x n).2.1]
  choose k hk1 hk2 hk3 using hex
  have ho : ∀ n m, n ≠ m → inner ℂ (emb e Q D (k n)) (emb e Q D (k m)) = (0 : ℂ) := fun n m h =>
    eig_orthogonal (fun h1 => h (x.injective (Subtype.ext h1))) (hk2 n) (hk2 m)
  have hcomp := (isCompactOperator_iff_isCompact_closure_image_closedBall (emb e Q D).toLinearMap (r := √(1 + 16 * L)) (Real.sqrt_pos.mpr (by
    have := hk3 0
    have h1 : 1 ≤ ‖k 0‖ := by rw [← hk1 0]; exact PiLp.norm_apply_le (k 0 : Graph E κ) none
    nlinarith))).mp hc
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp (hcomp.totallyBounded.subset subset_closure) (1 / 2) (by norm_num)
  have hm : ∀ n, ∃ y ∈ t, dist (emb e Q D (k n)) y < 1 / 2 := fun n => by
    have h1 : emb e Q D (k n) ∈ ⋃ y ∈ t, Metric.ball y (1 / 2) := hcov ⟨k n, mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (hk3 n)), rfl⟩
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h1
    exact ⟨y, hy, h⟩
  choose y hy hd using hm
  have := ht.to_subtype
  obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨y n, hy n⟩ : t))
  have h1 : dist (emb e Q D (k n)) (emb e Q D (k m)) < 1 := by
    have h2 := hd m
    have e1 : y n = y m := congrArg Subtype.val he
    rw [← e1] at h2
    linarith [dist_triangle_right (emb e Q D (k n)) (emb e Q D (k m)) (y n), hd n]
  have h2 : ‖emb e Q D (k n) - emb e Q D (k m)‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, ho n m hnm, hk1, hk1, map_zero]; norm_num
  rw [dist_eq_norm] at h1
  nlinarith [norm_nonneg (emb e Q D (k n) - emb e Q D (k m))]
end Compact

#print axioms emb_injective
#print axioms eig_iff_seq
#print axioms eig_ge
#print axioms eig_finite
#print axioms eig_complete
#print axioms eig_discrete
end
end FCP.FormSpectrum
