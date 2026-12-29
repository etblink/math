import MixedWeights
import WeightRestriction

/-! LOCAL CANDIDATE, not qualified. The mixed-type multiplier as operators on an abstract complex vector space, with all hypotheses and conclusions stated
for vectors. The original smooth core enters only by instantiation: multiplying operators of the concrete core directly exhausts the kernel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FCP.MixedAlgebra
noncomputable section
open Matrix Complex FCP.WeightRestriction

section Vectors
variable {ι κ n V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

/-- `r N_b` as an operator. -/
def slashV (g : ι → Matrix n n ℂ) (X : ι → κ → Module.End ℂ V) (θ : n → κ → Module.End ℂ V) (b : n) : Module.End ℂ V := slash g X θ b
/-- `r² A_{N+1}` as an operator. -/
def mixedV (g : ι → Matrix n n ℂ) (X : ι → κ → Module.End ℂ V) (θ : n → κ → Module.End ℂ V) (N : ℕ) (z w : ι → ℂ) : Module.End ℂ V := mixed g X (slash g X θ) N z w

theorem slashV_apply (g : ι → Matrix n n ℂ) (X : ι → κ → Module.End ℂ V) (θ : n → κ → Module.End ℂ V) (b : n) (v : V) : slashV g X θ b v = ∑ i, ∑ A, ∑ s, g i b s • X i A (θ s A v) := by
  simp only [slashV, slash, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]

variable {g : ι → Matrix n n ℂ} {X : ι → κ → Module.End ℂ V} {θ : n → κ → Module.End ℂ V}

theorem lift {α : Type*} [Fintype α] {T y : Module.End ℂ V} {Y : α → Module.End ℂ V} {c : α → ℂ} (h : ∀ v, T (y v) = ∑ a, c a • Y a (T v)) : T * y = ∑ a, c a • (Y a * T) := by
  ext v; simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] using h v

/-- **The finite law for vectors.** -/
theorem finite_law {T : Module.End ℂ V} {S : Matrix ι ι ℂ} {s : Matrix n n ℂ} (hX : ∀ k A v, T (X k A v) = ∑ l, S l k • X l A (T v)) (hθ : ∀ b A v, T (θ b A v) = ∑ a, s a b • θ a A (T v))
    (h1 : S * Sᵀ = 1) (h2 : Sᵀ * S = 1) (h3 : sᵀ * s = 1) (h4 : ∀ l, sᵀ * g l = ∑ i, S l i • (g i * sᵀ)) (N : ℕ) (z w : ι → ℂ) (v : V) :
    T (mixedV g X θ N z w v) = mixedV g X θ N (S *ᵥ z) (S *ᵥ w) (T v) :=
  congrArg (fun A : Module.End ℂ V => A v) (Turns.mixed_law ⟨fun k A => lift (hX k A), fun b A => lift (hθ b A), h1, h2, h3, h4⟩ N z w)
end Vectors

section Weights
variable {κ n V : Type*} [Fintype κ] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
variable {g : Fin 9 → Matrix n n ℂ} {X : Fin 9 → κ → Module.End ℂ V} {θ : n → κ → Module.End ℂ V} {J : Fin 9 → Fin 9 → Module.End ℂ V} {σ : Fin 9 → Fin 9 → Matrix n n ℂ}

/-- The infinitesimal hypotheses for vectors, in the form of the donors `HeavyNonzero.rot_coord` and `RotationAlgebra.spin_t`. -/
structure Acts (g : Fin 9 → Matrix n n ℂ) (X : Fin 9 → κ → Module.End ℂ V) (θ : n → κ → Module.End ℂ V) (J : Fin 9 → Fin 9 → Module.End ℂ V) (σ : Fin 9 → Fin 9 → Matrix n n ℂ) : Prop where
  space : ∀ i j k A v, J i j (X k A v) = X k A (J i j v) + ((if k = i then I • X j A v else 0) - (if k = j then I • X i A v else 0))
  spin : ∀ i j, i ≠ j → ∀ b A v, J i j (θ b A v) = θ b A (J i j v) + ∑ a, σ i j a b • θ a A v
  sskew : ∀ i j, i ≠ j → (σ i j)ᵀ = -σ i j
  gamma : ∀ i j, i ≠ j → ∀ k, σ i j * g k - g k * σ i j = (if k = i then I • g j else 0) - (if k = j then I • g i else 0)
  diag : ∀ i, J i i = 0

theorem dm_sum {W : Type*} [AddCommGroup W] [Module ℂ W] (i j k : Fin 9) (Y : Fin 9 → W) : ∑ l, dm i j l k • Y l = (if k = i then I • Y j else 0) - (if k = j then I • Y i else 0) := by
  simp only [dm, sub_smul, Finset.sum_sub_distrib, ite_and, ite_smul, zero_smul]
  split_ifs <;> simp

theorem Acts.der (h : Acts g X θ J σ) (i j : Fin 9) (hij : i ≠ j) : Der g X θ (J i j) (dm i j) (σ i j) where
  space k A := by
    ext v
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [h.space, dm_sum]
  spin b A := by
    ext v
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    exact h.spin i j hij b A v
  skew := dm_skew i j
  sskew := h.sskew i j hij
  gamma k := by rw [h.gamma i j hij, dm_sum]

/-- **The highest-weight equations of `(2m,1,0,0)` for vectors**, `N = m − 1`. -/
theorem Acts.highest_weight (h : Acts g X θ J σ) {f : V} (hf : ∀ i j, J i j f = 0) (N : ℕ) : HW2 J (2 * (N + 1 : ℕ)) 1 (mixedV g X θ N zv wv f) := mixed_hw2 h.der h.diag hf N
end Weights

/-! ### The finite generator orbit. -/
section Orbit
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Fin 9 → Fin 9 → Module.End ℂ V}

/-- A finite family of operators whose commutators with the generators stay in its span enlarges a finite-dimensional stable space to one of the same kind. -/
theorem enlarge_family {α : Type*} [Fintype α] {Y : α → Module.End ℂ V} (hY : ∀ i j a, ∃ c : α → ℂ, ∀ v, J i j (Y a v) = Y a (J i j v) + ∑ b, c b • Y b v) {F : Submodule ℂ V} (hf : FiniteDimensional ℂ F) (hs : Stable J (fun _ => True) F) :
    ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ ∀ a, ∀ v ∈ F, Y a v ∈ F' := by
  let F' : Submodule ℂ V := ⨆ a, F.map (Y a)
  have hin : ∀ a, ∀ v ∈ F, Y a v ∈ F' := fun a v hv => Submodule.mem_iSup_of_mem a (Submodule.mem_map_of_mem hv)
  have hfm : ∀ a, FiniteDimensional ℂ (F.map (Y a)) := fun a => Module.Finite.map _ _
  refine ⟨F', inferInstance, fun i j _ _ w hw => ?_, hin⟩
  refine Submodule.iSup_induction _ (motive := fun w => J i j w ∈ F') hw ?_ (by rw [map_zero]; exact F'.zero_mem) fun x y hx hy => by rw [map_add]; exact F'.add_mem hx hy
  rintro a _ ⟨v, hv, rfl⟩
  obtain ⟨c, hc⟩ := hY i j a
  rw [hc]
  exact F'.add_mem (hin _ _ (hs i j trivial trivial v hv)) (F'.sum_mem fun b _ => F'.smul_mem _ (hin _ _ hv))

variable {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n] {gm : Fin 9 → Matrix n n ℂ} {Y : Fin 9 → κ → Module.End ℂ V} {t : n → κ → Module.End ℂ V} {σ : Fin 9 → Fin 9 → Matrix n n ℂ}

theorem mixed_orbit (hJ : ∀ i j, i ≠ j → Der gm Y t (J i j) (dm i j) (σ i j)) (hd : ∀ i, J i i = 0) {f : V} (hf : ∀ i j, J i j f = 0) (z w : Fin 9 → ℂ) (N : ℕ) :
    ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ Stable J (fun _ => True) F ∧ mixed gm Y (slash gm Y t) N z w f ∈ F := by
  have hX : ∀ i j (a : Fin 9 × κ), ∃ c : Fin 9 × κ → ℂ, ∀ v, J i j (Y a.1 a.2 v) = Y a.1 a.2 (J i j v) + ∑ b, c b • Y b.1 b.2 v := fun i j a => by
    classical
    by_cases hij : i = j
    · exact ⟨0, fun v => by simp [hij, hd]⟩
    · refine ⟨fun b => if b.2 = a.2 then dm i j b.1 a.1 else 0, fun v => ?_⟩
      have h := congrArg (fun A : Module.End ℂ V => A v) ((hJ i j hij).space a.1 a.2)
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h
      rw [h, Fintype.sum_prod_type]; simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hK : ∀ i j (a : n), ∃ c : n → ℂ, ∀ v, J i j (slash gm Y t a v) = slash gm Y t a (J i j v) + ∑ b, c b • slash gm Y t b v := fun i j a => by
    by_cases hij : i = j
    · exact ⟨0, fun v => by simp [hij, hd]⟩
    · refine ⟨fun b => σ i j b a, fun v => ?_⟩
      have h := congrArg (fun A : Module.End ℂ V => A v) ((hJ i j hij).slash_law a)
      simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply] using h
  have two : ∀ {F : Submodule ℂ V}, FiniteDimensional ℂ F → Stable J (fun _ => True) F → ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ ∀ p q : Fin 9 × κ, ∀ v ∈ F, Y p.1 p.2 (Y q.1 q.2 v) ∈ F' := fun h1 h2 => by
    obtain ⟨F₁, a1, a2, a3⟩ := enlarge_family hX h1 h2
    obtain ⟨F₂, b1, b2, b3⟩ := enlarge_family hX a1 a2
    exact ⟨F₂, b1, b2, fun p q v hv => b3 p _ (a3 q v hv)⟩
  have hv : ∀ {F : Submodule ℂ V} (u : Fin 9 → ℂ) (A : κ) (v : V), (∀ k, Y k A v ∈ F) → xv Y u A v ∈ F := fun u A v h => by
    simp only [xv, LinearMap.sum_apply, LinearMap.smul_apply]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k)
  have h0 : Stable J (fun _ => True) (Submodule.span ℂ {f}) := fun i j _ _ v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hf, smul_zero]; exact Submodule.zero_mem _
  obtain ⟨F₁, a1, a2, a3⟩ := enlarge_family hK (inferInstance : FiniteDimensional ℂ (Submodule.span ℂ {f})) h0
  obtain ⟨F₂, b1, b2, b3⟩ := enlarge_family hK a1 a2
  obtain ⟨F₃, c1, c2, c3⟩ := two b1 b2
  have hT : tri gm Y (slash gm Y t) z z w f ∈ F₃ := by
    simp only [tri, LinearMap.sum_apply, Module.End.mul_apply]
    refine Submodule.sum_mem _ fun A _ => Submodule.sum_mem _ fun j _ => hv z A _ fun k => c3 (k, A) (j, A) _ ?_
    simp only [quad, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (b3 a _ (a3 b f (Submodule.mem_span_singleton_self f)))
  suffices h : ∀ m, ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ Stable J (fun _ => True) F ∧ (scal Y z ^ m) (tri gm Y (slash gm Y t) z z w f) ∈ F from h N
  intro m
  induction m with
  | zero => exact ⟨F₃, c1, c2, hT⟩
  | succ m ih =>
    obtain ⟨F, d1, d2, d3⟩ := ih
    obtain ⟨F', e1, e2, e3⟩ := two d1 d2
    refine ⟨F', e1, e2, ?_⟩
    rw [pow_succ', Module.End.mul_apply]
    generalize (scal Y z ^ m) (tri gm Y (slash gm Y t) z z w f) = v at d3 ⊢
    simp only [scal, LinearMap.sum_apply, Module.End.mul_apply]
    refine Submodule.sum_mem _ fun A _ => hv z A _ fun k => ?_
    simp only [xv, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (e3 (k, A) (l, A) v d3)

theorem Acts.orbit (h : Acts gm Y t J σ) {f : V} (hf : ∀ i j, J i j f = 0) (z w : Fin 9 → ℂ) (N : ℕ) : ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ Stable J (fun _ => True) F ∧ mixedV gm Y t N z w f ∈ F :=
  mixed_orbit h.der h.diag hf z w N
end Orbit

/-! ### Multipliers at one point. -/
section Fibre
variable {V ι κ n : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ] [Fintype n]

/-- The multiplier when the space components are numbers `c_kA`: only the products of rows enter. -/
theorem mixed_scalar (gm : ι → Matrix n n ℂ) (c : ι → κ → ℂ) (Kx : n → Module.End ℂ V) (N : ℕ) (z w : ι → ℂ) :
    mixed gm (fun k A => c k A • (1 : Module.End ℂ V)) Kx N z w = (∑ k, ∑ l, z k * z l * ∑ A, c k A * c l A) ^ N • ∑ j, (∑ k, z k * ∑ A, c k A * c j A) • quad Kx (alt3 (gm j) (gv gm z) (gv gm w)) := by
  have hx : ∀ A, xv (fun k A => c k A • (1 : Module.End ℂ V)) z A = (∑ k, z k * c k A) • 1 := fun A => by simp only [xv, smul_smul, ← Finset.sum_smul]
  have h1 : scal (fun k A => c k A • (1 : Module.End ℂ V)) z = (∑ k, ∑ l, z k * z l * ∑ A, c k A * c l A) • 1 := by
    simp only [scal, hx, smul_mul_smul_comm, mul_one, ← Finset.sum_smul]
    congr 1
    have e : ∀ k, ∑ l, z k * z l * ∑ A, c k A * c l A = ∑ A, z k * c k A * ∑ l, z l * c l A := fun k => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => by rw [← Finset.sum_mul]
  have h2 : tri gm (fun k A => c k A • (1 : Module.End ℂ V)) Kx z z w = ∑ j, (∑ k, z k * ∑ A, c k A * c j A) • quad Kx (alt3 (gm j) (gv gm z) (gv gm w)) := by
    simp only [tri, hx, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A _ => by ring
  unfold mixed
  rw [h1, h2, smul_pow, one_pow, smul_mul_assoc, one_mul]

/-- A linear map that intertwines `K` and `K'` intertwines the quadratic expressions. -/
theorem quad_intertwine {Kx Ky : n → Module.End ℂ V} (U : V →ₗ[ℂ] V) (h : ∀ a v, U (Kx a v) = Ky a (U v)) (B : Matrix n n ℂ) (v : V) : U (quad Kx B v) = quad Ky B (U v) := by
  simp only [quad, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul, h]
end Fibre

/-- The multiplier at a point `c` of configuration space: `X_kA` are numbers, `R b` is `r N_b` there. -/
def mixedP {ι κ n V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ] [Fintype n] (g : ι → Matrix n n ℂ) (c : ι → κ → ℂ) (R : n → Module.End ℂ V) (N : ℕ) (z w : ι → ℂ) : Module.End ℂ V :=
  mixed g (fun k A => c k A • (1 : Module.End ℂ V)) R N z w

/-- **The law under maps that preserve the products of the rows** (gauge transformations). -/
theorem rows_law {ι κ n V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ] [Fintype n] {g : ι → Matrix n n ℂ} {c c' : ι → κ → ℂ} {R R' : n → Module.End ℂ V} (U : V →ₗ[ℂ] V)
    (hc : ∀ i j, ∑ A, c' i A * c' j A = ∑ A, c i A * c j A) (hR : ∀ b v, U (R b v) = R' b (U v)) (N : ℕ) (z w : ι → ℂ) (v : V) : mixedP g c' R' N z w (U v) = U (mixedP g c R N z w v) := by
  unfold mixedP
  rw [mixed_scalar, mixed_scalar]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, quad_intertwine U hR, hc]

/-- **Evaluation.** Let `e` read off the value at a point. If `X_kA` and `r N_b` act there by `c_kA` and `R_b`, so does the multiplier. -/
theorem value_law {ι κ n V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype ι] [Fintype κ] [Fintype n] {g : ι → Matrix n n ℂ} {X : ι → κ → Module.End ℂ V} {θ : n → κ → Module.End ℂ V}
    {c : ι → κ → ℂ} {R : n → Module.End ℂ W} (e : V →ₗ[ℂ] W) (hX : ∀ k A v, e (X k A v) = c k A • e v) (hK : ∀ b v, e (slashV g X θ b v) = R b (e v)) (N : ℕ) (z w : ι → ℂ) (v : V) :
    e (mixedV g X θ N z w v) = mixedP g c R N z w (e v) := by
  have hx : ∀ u A v, e (xv X u A v) = xv (fun k A => c k A • (1 : Module.End ℂ W)) u A (e v) := fun u A v => by
    simp only [xv, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hX, Module.End.one_apply]
  have hs : ∀ v, e (scal X z v) = scal (fun k A => c k A • (1 : Module.End ℂ W)) z (e v) := fun v => by
    simp only [scal, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hx]
  have hp : ∀ (m : ℕ) v, e ((scal X z ^ m) v) = (scal (fun k A => c k A • (1 : Module.End ℂ W)) z ^ m) (e v) := fun m => by
    induction m with
    | zero => intro v; simp
    | succ m ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hs]
  have hq : ∀ B v, e (quad (slash g X θ) B v) = quad R B (e v) := fun B v => by
    simp only [quad, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact (hK a _).trans (congrArg (R a) (hK b v))
  unfold mixedV mixedP mixed
  rw [Module.End.mul_apply, Module.End.mul_apply, hp]
  congr 1
  simp only [tri, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hx, hq, hX, LinearMap.smul_apply, Module.End.one_apply, map_smul]

#print axioms finite_law
#print axioms Acts.highest_weight
#print axioms Acts.orbit
#print axioms rows_law
#print axioms value_law
end
end FCP.MixedAlgebra
