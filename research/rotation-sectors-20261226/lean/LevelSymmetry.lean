import HeavyModes

/-! LOCAL CANDIDATE, not qualified. Obligation D1c of `PROOF_OBLIGATION_ODD`.

`X = Σ g_α a_α b_α` is the coupling of the heavy fermions, `g_α = (γ_8)_{αα}`. The rotation generators of the axes 0..7 and the combined half-turn commute with `X`. So the invariance conditions pass from a vector to its component in the lowest level, and for odd type that component vanishes. -/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace FCP.LevelSymmetry
noncomputable section
open FCP.CliffordWords FCP.LightInvariants FCP.LowestLevel FCP.BFSSGamma9
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c : Fin 16 → Module.End ℂ V}

/-- `Σ g_α a_α b_α`. -/
def X (a b : Fin 16 → Module.End ℂ V) : Module.End ℂ V := ∑ α, ((g8 α : ℤ) : ℂ) • (a α * b α)

/-! ### Generators. -/

/-- The commutator with a generator turns the index. -/
theorem biv_comm (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) {i j : Fin 9} (hij : i ≠ j) (α : Fin 16) :
    biv a i j * a α - a α * biv a i j = (4 : ℂ) • ∑ β, (((gamma i * gamma j) β α : ℝ) : ℂ) • a β := by
  have car : ∀ β, a β * a α = (if β = α then (2 : ℂ) else 0) • (1 : Module.End ℂ V) - a α * a β := fun β => by
    split_ifs with h
    · subst h; rw [sa]; module
    · rw [ca β α h, zero_smul, zero_sub]
  have term : ∀ β δ, a β * a δ * a α - a α * (a β * a δ) = (if δ = α then (2 : ℂ) else 0) • a β - (if β = α then (2 : ℂ) else 0) • a δ := fun β δ => by
    rw [mul_assoc, car δ, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, car β, sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
  unfold biv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ β, (∑ δ, (((gamma i * gamma j) β δ : ℝ) : ℂ) • (a β * a δ)) * a α - a α * ∑ δ, (((gamma i * gamma j) β δ : ℝ) : ℂ) • (a β * a δ) =
      (2 * (((gamma i * gamma j) β α : ℝ) : ℂ)) • a β - (if β = α then (2 : ℂ) else 0) • ∑ δ, (((gamma i * gamma j) β δ : ℝ) : ℂ) • a δ := fun β => by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    have h2 : ∀ δ, (((gamma i * gamma j) β δ : ℝ) : ℂ) • (a β * a δ) * a α - a α * (((gamma i * gamma j) β δ : ℝ) : ℂ) • (a β * a δ) =
        (if δ = α then (2 * (((gamma i * gamma j) β δ : ℝ) : ℂ)) • a β else 0) - (if β = α then (2 : ℂ) else 0) • (((gamma i * gamma j) β δ : ℝ) : ℂ) • a δ := fun δ => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, term, smul_sub]
      split_ifs <;> module
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h1, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : ∑ δ, (((gamma i * gamma j) α δ : ℝ) : ℂ) • a δ = -∑ δ, (((gamma i * gamma j) δ α : ℝ) : ℂ) • a δ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun δ _ => by rw [antisymmetric hij α δ, Complex.ofReal_neg, neg_smul, neg_neg]
  rw [h3, smul_neg, sub_neg_eq_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => by module

section Generators
variable (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α))
  (cab : ∀ α β, a α * b β = -(b β * a α)) (cac : ∀ α β, a α * c β = -(c β * a α)) (cbc : ∀ α β, b α * c β = -(c β * b α))

/-- An even element of one family commutes with the other families. -/
theorem biv_other (h : ∀ α β, a α * b β = -(b β * a α)) (i j : Fin 9) (β : Fin 16) : biv a i j * b β = b β * biv a i j := by
  unfold biv
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]

include sa ca sb cb cab cac cbc in
/-- **The rotation generators that fix the frozen axis commute with the coupling.** -/
theorem generator_commutes {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) : (biv a i j + biv b i j + biv c i j) * X a b = X a b * (biv a i j + biv b i j + biv c i j) := by
  have hba : ∀ α β, b α * a β = -(a β * b α) := fun α β => by rw [cab, neg_neg]
  have hca : ∀ α β, c α * a β = -(a β * c α) := fun α β => by rw [cac, neg_neg]
  have hcb : ∀ α β, c α * b β = -(b β * c α) := fun α β => by rw [cbc, neg_neg]
  have hc : biv c i j * X a b = X a b * biv c i j := by
    unfold X; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, biv_other hca, mul_assoc, biv_other hcb, mul_assoc]
  have hab : (biv a i j + biv b i j) * X a b - X a b * (biv a i j + biv b i j) = 0 := by
    have h1 : ∀ α, (biv a i j + biv b i j) * (a α * b α) - a α * b α * (biv a i j + biv b i j) = (biv a i j * a α - a α * biv a i j) * b α + a α * (biv b i j * b α - b α * biv b i j) := fun α => by
      rw [add_mul, mul_add, sub_mul, mul_sub, ← mul_assoc (biv b i j), biv_other hba, mul_assoc (a α) (b α) (biv a i j), ← biv_other cab, mul_assoc (biv a i j), mul_assoc (a α) (biv b i j), mul_assoc (a α) (biv a i j), mul_assoc (a α) (b α)]
      abel
    have h2 : ∀ α, ((g8 α : ℤ) : ℂ) • ((biv a i j * a α - a α * biv a i j) * b α + a α * (biv b i j * b α - b α * biv b i j)) =
        (4 : ℂ) • ((∑ β, (((g8 α : ℤ) : ℂ) * (((gamma i * gamma j) β α : ℝ) : ℂ)) • (a β * b α)) + ∑ β, (((g8 α : ℤ) : ℂ) * (((gamma i * gamma j) β α : ℝ) : ℂ)) • (a α * b β)) := fun α => by
      rw [biv_comm sa ca hij, biv_comm sb cb hij, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, ← smul_add, smul_comm, smul_add, Finset.smul_sum, Finset.smul_sum]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    unfold X
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have h3 : ∀ α, (biv a i j + biv b i j) * ((g8 α : ℤ) : ℂ) • (a α * b α) - ((g8 α : ℤ) : ℂ) • (a α * b α) * (biv a i j + biv b i j) = _ := fun α => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1, h2]
    simp only [h3]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, smul_zero]
    intro β _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← add_smul]
    by_cases h0 : (gamma i * gamma j) β α = 0
    · have h0' : (gamma i * gamma j) α β = 0 := by rw [antisymmetric hij β α, h0, neg_zero]
      rw [h0, h0']; simp
    · have h4 := even_entries hi hj β α h0
      have h5 : g8 α = g8 β := by revert h4; clear * -; revert α β; decide
      rw [antisymmetric hij β α, h5]; push_cast; rw [mul_neg, add_neg_cancel, zero_smul]
  rw [add_mul, mul_add, hc, sub_eq_zero.mp hab]
end Generators

/-! ### The combined half-turn. -/

/-- In a product of factors indexed without repetition, one factor changes `x` to `x'` and the others commute with both. -/
theorem intertwine {ι A : Type*} [DecidableEq ι] [Ring A] (φ : ι → A) {x x' : A} {u : ι} (hu : φ u * x = x' * φ u) (hx : ∀ v ≠ u, φ v * x = x * φ v) (hx' : ∀ v ≠ u, φ v * x' = x' * φ v) (l : List ι) (hl : l.Nodup) :
    (l.map φ).prod * x = (if u ∈ l then x' else x) * (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_assoc, ih h2]
    by_cases hv : v = u
    · subst hv
      rw [ite_eq_right h1, ite_eq_left List.mem_cons_self, ← mul_assoc, hu, mul_assoc]
    · by_cases h3 : u ∈ l
      · rw [ite_eq_left h3, ite_eq_left (List.mem_cons_of_mem _ h3), ← mul_assoc, hx' v hv, mul_assoc]
      · rw [ite_eq_right h3, ite_eq_right (by rw [List.mem_cons, not_or]; exact ⟨fun h => hv h.symm, h3⟩), ← mul_assoc, hx v hv, mul_assoc]

/-- First and second index of the pair `u`. -/
def lo (u : Fin 8) : Fin 16 := Fin.castLE (by norm_num) u
def hi (u : Fin 8) : Fin 16 := Fin.natAdd 8 u

theorem K_eq (m : Fin 16 → Module.End ℂ V) (u : Fin 8) : K m u = m (lo u) * m (hi u) := by simp [K, word, lo, hi]
theorem lo_ne_hi (u v : Fin 8) : lo u ≠ hi v := by revert u v; decide
theorem lo_ne {u v : Fin 8} (h : u ≠ v) : lo u ≠ lo v := by revert u v; decide
theorem hi_ne {u v : Fin 8} (h : u ≠ v) : hi u ≠ hi v := by revert u v; decide

section One
variable (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α))
include sa ca

omit sa in
theorem K_other {v : Fin 8} {α : Fin 16} (h1 : lo v ≠ α) (h2 : hi v ≠ α) : K a v * a α = a α * K a v := by
  rw [K_eq, mul_assoc, ca _ _ h2, mul_neg, ← mul_assoc, ca _ _ h1, neg_mul, neg_neg, mul_assoc]

theorem K_lo (u : Fin 8) : K a u * a (lo u) = -a (hi u) ∧ a (lo u) * K a u = a (hi u) := by
  constructor
  · rw [K_eq, mul_assoc, ca _ _ (lo_ne_hi u u).symm, mul_neg, ← mul_assoc, sa, one_mul]
  · rw [K_eq, ← mul_assoc, sa, one_mul]

theorem K_hi (u : Fin 8) : K a u * a (hi u) = a (lo u) ∧ a (hi u) * K a u = -a (lo u) := by
  constructor
  · rw [K_eq, mul_assoc, sa, mul_one]
  · rw [K_eq, ← mul_assoc, ca _ _ (lo_ne_hi u u).symm, neg_mul, mul_assoc, sa, mul_one]

/-- The rotation by `π` in the plane (8,7) exchanges the two indices of a pair, with a sign. -/
theorem rot_lo (u : Fin 8) : rot a * a (lo u) = -a (hi u) * rot a := by
  have h := intertwine (fun v => 1 + K a v) (x := a (lo u)) (x' := -a (hi u)) (u := u)
    (by rw [add_mul, one_mul, (K_lo sa ca u).1, mul_add, mul_one, neg_mul, (K_hi sa ca u).2, neg_neg, add_comm])
    (fun v hv => by rw [add_mul, mul_add, one_mul, mul_one, K_other ca (lo_ne hv) (lo_ne_hi u v).symm])
    (fun v hv => by rw [add_mul, mul_add, one_mul, mul_one, mul_neg, K_other ca (lo_ne_hi v u) (hi_ne hv), neg_mul]) (List.finRange 8) (List.nodup_finRange 8)
  rw [ite_eq_left (List.mem_finRange u)] at h; exact h

theorem rot_hi (u : Fin 8) : rot a * a (hi u) = a (lo u) * rot a := by
  have h := intertwine (fun v => 1 + K a v) (x := a (hi u)) (x' := a (lo u)) (u := u)
    (by rw [add_mul, one_mul, (K_hi sa ca u).1, mul_add, mul_one, (K_lo sa ca u).2, add_comm])
    (fun v hv => by rw [add_mul, mul_add, one_mul, mul_one, K_other ca (lo_ne_hi v u) (hi_ne hv)])
    (fun v hv => by rw [add_mul, mul_add, one_mul, mul_one, K_other ca (lo_ne hv) (lo_ne_hi u v).symm]) (List.finRange 8) (List.nodup_finRange 8)
  rw [ite_eq_left (List.mem_finRange u)] at h; exact h

omit sa ca in
theorem index (α : Fin 16) : ∃ u, α = lo u ∨ α = hi u := by revert α; decide

/-- `∏ K u` anticommutes with every generator of its family. -/
theorem full_anti (α : Fin 16) : full a * a α = -a α * full a := by
  obtain ⟨u, h | h⟩ := index α <;> subst h
  · have h := intertwine (fun v => K a v) (x := a (lo u)) (x' := -a (lo u)) (u := u) (by rw [(K_lo sa ca u).1, neg_mul, (K_lo sa ca u).2])
      (fun v hv => K_other ca (lo_ne hv) (lo_ne_hi u v).symm) (fun v hv => by rw [mul_neg, K_other ca (lo_ne hv) (lo_ne_hi u v).symm, neg_mul]) (List.finRange 8) (List.nodup_finRange 8)
    rw [ite_eq_left (List.mem_finRange u)] at h; exact h
  · have h := intertwine (fun v => K a v) (x := a (hi u)) (x' := -a (hi u)) (u := u) (by rw [(K_hi sa ca u).1, neg_mul, (K_hi sa ca u).2, neg_neg])
      (fun v hv => K_other ca (lo_ne_hi v u) (hi_ne hv)) (fun v hv => by rw [mul_neg, K_other ca (lo_ne_hi v u) (hi_ne hv), neg_mul]) (List.finRange 8) (List.nodup_finRange 8)
    rw [ite_eq_left (List.mem_finRange u)] at h; exact h
end One

/-- `rot` and `∏ K u` of one family commute with the other families. -/
theorem even_other (h : ∀ α β, a α * b β = -(b β * a α)) (β : Fin 16) : Commute (rot a) (b β) ∧ Commute (full a) (b β) := by
  have h1 : ∀ v, Commute (K a v) (b β) := fun v => by
    change K a v * b β = b β * K a v
    rw [K_eq, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
  refine ⟨Commute.list_prod_left _ _ fun x hx => ?_, Commute.list_prod_left _ _ fun x hx => ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact (Commute.one_left _).add_left (h1 v)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact h1 v

/-- **The combined half-turn commutes with the coupling.** -/
theorem half_turn_commutes (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sc : ∀ α, c α * c α = 1) (cc : ∀ α β, α ≠ β → c α * c β = -(c β * c α))
    (cab : ∀ α β, a α * b β = -(b β * a α)) (cac : ∀ α β, a α * c β = -(c β * a α)) (cbc : ∀ α β, b α * c β = -(c β * b α)) :
    (rot a * rot b * rot c * half b c) * X a b = X a b * (rot a * rot b * rot c * half b c) := by
  have hba : ∀ α β, b α * a β = -(a β * b α) := fun α β => by rw [cab, neg_neg]
  have hca : ∀ α β, c α * a β = -(a β * c α) := fun α β => by rw [cac, neg_neg]
  have hcb : ∀ α β, c α * b β = -(b β * c α) := fun α β => by rw [cbc, neg_neg]
  -- step 1: the half-turn reverses `b`
  have h1 : ∀ α, half b c * (a α * b α) = -(a α * b α) * half b c := fun α => by
    rw [half_eq sb cb sc cc cbc]
    calc full b * full c * (a α * b α) = full b * (full c * a α) * b α := by noncomm_ring
      _ = full b * a α * (full c * b α) := by rw [(even_other hca α).2.eq]; noncomm_ring
      _ = a α * (full b * b α) * full c := by rw [(even_other hba α).2.eq, (even_other hcb α).2.eq]; noncomm_ring
      _ = _ := by rw [full_anti sb cb]; noncomm_ring
  -- step 2: the rotation exchanges the indices of a pair
  have h2 : ∀ α, rot a * rot b * rot c * (a α * b α) = rot a * a α * (rot b * b α) * rot c := fun α => by
    calc rot a * rot b * rot c * (a α * b α) = rot a * rot b * (rot c * a α) * b α := by noncomm_ring
      _ = rot a * (rot b * a α) * (rot c * b α) := by rw [(even_other hca α).1.eq]; noncomm_ring
      _ = _ := by rw [(even_other hba α).1.eq, (even_other hcb α).1.eq]; noncomm_ring
  have back : ∀ α, a α * rot a * (b α * rot b) * rot c = a α * b α * (rot a * rot b * rot c) := fun α => by
    calc a α * rot a * (b α * rot b) * rot c = a α * (rot a * b α) * rot b * rot c := by noncomm_ring
      _ = _ := by rw [(even_other cab α).1.eq]; noncomm_ring
  have h3 : ∀ u, rot a * rot b * rot c * (a (lo u) * b (lo u)) = a (hi u) * b (hi u) * (rot a * rot b * rot c) := fun u => by
    rw [h2, rot_lo sa ca, rot_lo sb cb, ← back]; noncomm_ring
  have h4 : ∀ u, rot a * rot b * rot c * (a (hi u) * b (hi u)) = a (lo u) * b (lo u) * (rot a * rot b * rot c) := fun u => by
    rw [h2, rot_hi sa ca, rot_hi sb cb, ← back]
  have hX : X a b = ∑ u, (a (lo u) * b (lo u) - a (hi u) * b (hi u)) := by
    have e : ∀ f : Fin 16 → Module.End ℂ V, ∑ α, ((g8 α : ℤ) : ℂ) • f α = ∑ u, (f (lo u) - f (hi u)) := fun f => by
      have h5 : ∑ α : Fin 16, ((g8 α : ℤ) : ℂ) • f α = ∑ u : Fin 8, ((g8 (lo u) : ℤ) : ℂ) • f (lo u) + ∑ u : Fin 8, ((g8 (hi u) : ℤ) : ℂ) • f (hi u) := Fin.sum_univ_add (a := 8) (b := 8) fun α : Fin (8 + 8) => ((g8 α : ℤ) : ℂ) • f α
      rw [h5, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have g1 : g8 (lo u) = 1 := by revert u; decide
      have g2 : g8 (hi u) = -1 := by revert u; decide
      rw [g1, g2]; push_cast; module
    exact e fun α => a α * b α
  rw [hX, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc (rot a * rot b * rot c), mul_sub, h1, h1, mul_sub, ← mul_assoc, ← mul_assoc, mul_neg, mul_neg, h3, h4]
  noncomm_ring

/-! ### On a Hilbert space. -/
section Hilbert
open FCP.HeavyModes FCP.FrozenGap
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
attribute [local instance] InnerProductSpace.complexToReal

/-- The operators as linear maps. -/
def lin (a : Fin 16 → F →L[ℂ] F) (α : Fin 16) : Module.End ℂ F := (a α : F →ₗ[ℂ] F)

omit [FiniteDimensional ℂ F] in
/-- The number of occupied modes. -/
theorem number (κ : ℤ) (a b : Fin 16 → F →L[ℂ] F) (y : F) : ((List.finRange 16).map fun α => n κ a b α y).sum = (8 : ℂ) • y - ((κ : ℂ) * Complex.I / 2) • X (lin a) (lin b) y := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have h1 : ∀ α, n κ a b α y = (1 / 2 : ℂ) • y - ((κ : ℂ) * Complex.I / 2) • (((g8 α : ℤ) : ℂ) • (lin a α * lin b α)) y := fun α => by
    rw [n_apply]
    change _ = (1 / 2 : ℂ) • y - ((κ : ℂ) * Complex.I / 2) • ((g8 α : ℤ) : ℂ) • a α (b α y)
    unfold s; module
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
  unfold X
  rw [LinearMap.sum_apply]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num

section Level
variable {κ : ℤ} (hκ : κ * κ = 1) {a b c : Fin 16 → F →L[ℂ] F} (sa : ∀ α y, a α (a α y) = y) (sb : ∀ α y, b α (b α y) = y) (ca : ∀ α β, α ≠ β → ∀ y, a α (a β y) = -a β (a α y)) (cb : ∀ α β, α ≠ β → ∀ y, b α (b β y) = -b β (b α y))
  (cab : ∀ α β y, a α (b β y) = -b β (a α y)) (ha : ∀ α x y, inner ℂ (a α x) y = inner ℂ x (a α y)) (hb : ∀ α x y, inner ℂ (b α x) y = inner ℂ x (b α y))
include hκ sa sb ca cb cab ha hb

/-- What commutes with the coupling commutes with the projection on the lowest level. -/
theorem level_comm {B : Module.End ℂ F} (hB : B * X (lin a) (lin b) = X (lin a) (lin b) * B) (y : F) : B (empty (n κ a b) (List.finRange 16) y) = empty (n κ a b) (List.finRange 16) (B y) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let B₁ : F →L[ℂ] F := LinearMap.toContinuousLinearMap B
  let B₂ : F →L[ℂ] F := ContinuousLinearMap.adjoint B₁
  have h : ∀ y, B₁ ((List.finRange 16).map fun α => n κ a b α y).sum = ((List.finRange 16).map fun α => n κ a b α (B₁ y)).sum := fun y => by
    change B _ = _
    rw [number, number, map_sub, map_smul, map_smul, ← Module.End.mul_apply, hB]; rfl
  have adj : ∀ x y : F, inner ℝ (B₁ x) y = inner ℝ x (B₂ y) := fun x y => by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ContinuousLinearMap.adjoint_inner_right]
  have hs : ∀ l : List (Fin 16), ∀ x y : F, inner ℝ (l.map fun α => n κ a b α x).sum y = inner ℝ x (l.map fun α => n κ a b α y).sum := fun l x y => by
    induction l with
    | nil => simp
    | cons j l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, inner_add_left, inner_add_right, ih, symm cab ha hb]
  have h' : ∀ y, B₂ ((List.finRange 16).map fun α => n κ a b α y).sum = ((List.finRange 16).map fun α => n κ a b α (B₂ y)).sum := fun y => by
    refine ext_inner_left ℝ fun x => ?_
    rw [← adj, ← hs, ← h, adj, hs]
  exact empty_comm (idem hκ sa sb cab) (symm cab ha hb) (comm ca cb cab) (List.finRange 16) (B := B₁.restrictScalars ℝ) (B' := B₂.restrictScalars ℝ) adj h h' y

/-- **The component of odd type in the lowest level vanishes.** `y` is killed by the generators of five planes in the axes 0..6, and the combined half-turn is `-1` on `y`. Nothing is assumed about the level of `y`. -/
theorem odd_component (sc : ∀ α y, c α (c α y) = y) (cc : ∀ α β, α ≠ β → ∀ y, c α (c β y) = -c β (c α y)) (cac : ∀ α β y, a α (c β y) = -c β (a α y)) (cbc : ∀ α β y, b α (c β y) = -c β (b α y)) {y : F}
    (h : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → (biv (lin a) i j + biv (lin b) i j + biv (lin c) i j) y = 0)
    (hodd : (rot (lin a) * rot (lin b) * rot (lin c) * half (lin b) (lin c)) y = -((4096 : ℂ) • y)) : empty (n κ a b) (List.finRange 16) y = 0 := by
  have sq : ∀ {m : Fin 16 → F →L[ℂ] F}, (∀ α y, m α (m α y) = y) → ∀ α, lin m α * lin m α = 1 := fun h α => LinearMap.ext fun y => h α y
  have an : ∀ {m : Fin 16 → F →L[ℂ] F}, (∀ α β, α ≠ β → ∀ y, m α (m β y) = -m β (m α y)) → ∀ α β, α ≠ β → lin m α * lin m β = -(lin m β * lin m α) := fun h α β hαβ => LinearMap.ext fun y => h α β hαβ y
  have cr : ∀ {m m' : Fin 16 → F →L[ℂ] F}, (∀ α β y, m α (m' β y) = -m' β (m α y)) → ∀ α β, lin m α * lin m' β = -(lin m' β * lin m α) := fun h α β => LinearMap.ext fun y => h α β y
  have hz : (-(κ : ℂ) * Complex.I) * (-(κ : ℂ) * Complex.I) = -1 := by
    have h1 : (κ : ℂ) * κ = 1 := by exact_mod_cast hκ
    linear_combination (Complex.I * Complex.I) * h1 + Complex.I_mul_I
  refine odd_vanishes (sq sa) (an ca) (sq sb) (an cb) (sq sc) (an cc) (cr cab) (cr cbc) hz (fun α => lowest hκ sa sb ca cb cab y α) (fun i j hij => ?_) ?_
  · have h2 : i ≠ 8 ∧ j ≠ 8 ∧ i ≠ j := by clear * - hij; revert i j; decide
    rw [level_comm hκ sa sb ca cb cab ha hb (generator_commutes (sq sa) (an ca) (sq sb) (an cb) (cr cab) (cr cac) (cr cbc) h2.1 h2.2.1 h2.2.2), h i j hij, map_zero]
  · rw [level_comm hκ sa sb ca cb cab ha hb (half_turn_commutes (sq sa) (an ca) (sq sb) (an cb) (sq sc) (an cc) (cr cab) (cr cac) (cr cbc)), hodd, map_neg]
    congr 1
    have h3 : ∀ y : F, (4096 : ℂ) • y = (4096 : ℝ) • y := fun y => by rw [← Complex.coe_smul]; norm_num
    rw [h3, h3, map_smul]
end Level
end Hilbert

#print axioms biv_comm
#print axioms generator_commutes
#print axioms half_turn_commutes
#print axioms level_comm
#print axioms odd_component
end
end FCP.LevelSymmetry
