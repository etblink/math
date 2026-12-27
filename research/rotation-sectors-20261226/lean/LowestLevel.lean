import LightInvariants

/-! LOCAL CANDIDATE, not qualified. Obligations D2 and D4 of `PROOF_OBLIGATION_ODD`, on the fermions.

Three families of sixteen anticommuting operators with square one: `a`, `b` (heavy) and `c` (light, the frozen colour). The frozen axis is 8, and `y` is in the lowest level of the heavy fermions: `b_α y = z g_α a_α y` with `g_α = (γ_8)_{αα}` and `z² = -1`; both signs of `z` are covered.

If `y` is killed by the full rotation generators of five planes in the axes 0..6, then **the rotation by `π` in the plane (8,7) followed by the colour half-turn `b ↦ -b`, `c ↦ -c` leaves `y` unchanged.** -/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace FCP.LowestLevel
noncomputable section
open FCP.CliffordWords FCP.LightInvariants FCP.BFSSGamma9
open private gammaInt from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c : Fin 16 → Module.End ℂ V}

/-- `(γ_8)_{αα}`. -/
def g8 (α : Fin 16) : ℤ := if α < 8 then 1 else -1

theorem gamma8_entries : ∀ α β : Fin 16, ((gammaInt 8 : Matrix (Fin 16) (Fin 16) ℤ) α β : ℤ) = (if α = β then g8 α else 0 : ℤ) := by
  intro α β
  have h : ∀ α β : Fin 16, decide (((gammaInt 8 : Matrix (Fin 16) (Fin 16) ℤ) α β : ℤ) = (if α = β then g8 α else 0 : ℤ)) = true := by decide +kernel
  exact of_decide_eq_true (h α β)

theorem gamma8 : gamma 8 = Matrix.diagonal fun α => ((g8 α : ℤ) : ℝ) := by
  ext α β
  change ((gammaInt 8 α β : ℤ) : ℝ) = _
  rw [gamma8_entries, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- `γ_i γ_j` is antisymmetric, `i ≠ j`. -/
theorem antisymmetric {i j : Fin 9} (hij : i ≠ j) (α β : Fin 16) : (gamma i * gamma j) β α = -(gamma i * gamma j) α β := by
  have h1 : (gamma i * gamma j).transpose = gamma j * gamma i := by rw [Matrix.transpose_mul, (gamma_symmetric i).eq, (gamma_symmetric j).eq]
  have h2 := gamma_clifford i j
  rw [ite_eq_right hij, zero_smul] at h2
  calc _ = (gamma i * gamma j).transpose α β := rfl
    _ = _ := by rw [h1, eq_neg_of_add_eq_zero_right h2, Matrix.neg_apply]

/-- `γ_i γ_j` does not connect the two halves, for `i, j ≠ 8`. -/
theorem even_entries {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (α β : Fin 16) (h : (gamma i * gamma j) α β ≠ 0) : g8 α * g8 β = 1 := by
  have h1 := gamma_clifford i 8
  have h2 := gamma_clifford j 8
  rw [ite_eq_right hi, zero_smul] at h1
  rw [ite_eq_right hj, zero_smul] at h2
  have h3 : gamma 8 * (gamma i * gamma j) = gamma i * gamma j * gamma 8 := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right h1, neg_mul, mul_assoc, eq_neg_of_add_eq_zero_right h2, mul_neg, neg_neg, mul_assoc]
  have h4 := congrFun (congrFun h3 α) β
  rw [gamma8, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h4
  have h5 : ((g8 α : ℤ) : ℝ) = (g8 β : ℤ) := mul_left_cancel₀ h h4
  have h6 : g8 α = g8 β := by exact_mod_cast h5
  rw [h6]; revert β; intro β _ _ _ _; unfold g8; split_ifs <;> norm_num

/-- Heavy fermions in their lowest level are invariant under rotations that fix the axis 8. -/
theorem heavy_generator (ha : ∀ α β, a α * b β = -(b β * a α)) {y : V} {z : ℂ} (hz : z * z = -1) (hy : ∀ α, b α y = (z * g8 α) • a α y) {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) :
    (biv a i j + biv b i j) y = 0 := by
  have h1 : ∀ α β : Fin 16, (((gamma i * gamma j) α β : ℝ) : ℂ) • (b α * b β) y = (((gamma i * gamma j) α β : ℝ) : ℂ) • (a β * a α) y := fun α β => by
    by_cases h0 : (gamma i * gamma j) α β = 0
    · rw [h0]; simp
    have h2 := even_entries hi hj α β h0
    have h3 : ((g8 α : ℤ) : ℂ) * (g8 β : ℤ) = 1 := by exact_mod_cast h2
    have h4 : b α (a β y) = -(a β (b α y)) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ha β α, LinearMap.neg_apply, neg_neg]
    congr 1
    rw [Module.End.mul_apply, hy β, map_smul, h4, hy α, map_smul, smul_neg, smul_smul, ← neg_smul, Module.End.mul_apply]
    have h5 : -(z * (g8 β : ℤ) * (z * (g8 α : ℤ))) = (1 : ℂ) := by linear_combination (-(((g8 α : ℤ) : ℂ) * (g8 β : ℤ))) * hz + h3
    rw [h5, one_smul]
  have h2 : biv b i j y = -(biv a i j y) := by
    unfold biv
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => h1 α β, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [antisymmetric hij α β, Complex.ofReal_neg, neg_smul]
  rw [LinearMap.add_apply, h2, add_neg_cancel]

section Turn
variable (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (cab : ∀ α β, a α * b β = -(b β * a α))
include ca cab

/-- On the lowest level the pairs of the two heavy families agree. -/
theorem heavy_modes {y : V} {z : ℂ} (hz : z * z = -1) (hy : ∀ α, b α y = (z * g8 α) • a α y) (u : Fin 8) : K b u y = K a u y := by
  have g1 : g8 (Fin.castLE (by norm_num) u) = 1 := by revert u; decide
  have g2 : g8 (Fin.natAdd 8 u) = -1 := by revert u; decide
  have h1 := hy (Fin.castLE (by norm_num) u)
  have h2 := hy (Fin.natAdd 8 u)
  rw [g1] at h1; rw [g2] at h2
  simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply]
  have h4 : b (Fin.castLE (by norm_num) u) (a (Fin.natAdd 8 u) y) = -(a (Fin.natAdd 8 u) (b (Fin.castLE (by norm_num) u) y)) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, cab, LinearMap.neg_apply, neg_neg]
  have h5 : a (Fin.natAdd 8 u) (a (Fin.castLE (by norm_num) u) y) = -(a (Fin.castLE (by norm_num) u) (a (Fin.natAdd 8 u) y)) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ca _ _ (by clear * -; revert u; decide), LinearMap.neg_apply]
  rw [h2, map_smul, h4, h1, map_smul, h5, smul_neg, smul_neg, smul_neg, neg_neg, smul_smul]
  have : z * ((-1 : ℤ) : ℂ) * (z * ((1 : ℤ) : ℂ)) = 1 := by push_cast; linear_combination -hz
  rw [this, one_smul]
end Turn

/-! ### The combined half-turn on the lowest level. -/

/-- The rotation by `π` in the plane (8,7) on one family: `∏ (1 + K u) / √2`, without the factor. -/
def rot (m : Fin 16 → Module.End ℂ V) : Module.End ℂ V := ((List.finRange 8).map fun u => 1 + K m u).prod

/-- The colour half-turn on fermions: `∏_α b_α c_α`. It anticommutes with every `b_α` and `c_α`. -/
def half (b c : Fin 16 → Module.End ℂ V) : Module.End ℂ V := ((List.finRange 16).map fun α => b α * c α).prod

/-- `∏_u K u`. -/
def full (m : Fin 16 → Module.End ℂ V) : Module.End ℂ V := ((List.finRange 8).map (K m)).prod

section Half
variable (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sc : ∀ α, c α * c α = 1) (cc : ∀ α β, α ≠ β → c α * c β = -(c β * c α)) (cbc : ∀ α β, b α * c β = -(c β * b α))
include sb cb sc cc cbc

/-- The two families as one family of 32. -/
theorem half_eq : half b c = full b * full c := by
  let m : Fin 32 → Module.End ℂ V := fun k => if h : k.val < 16 then b ⟨k.val, h⟩ else c ⟨k.val - 16, by omega⟩
  have sm : ∀ k, m k * m k = 1 := fun k => by
    simp only [m]; split_ifs
    · exact sb _
    · exact sc _
  have cm : ∀ k l, k ≠ l → m k * m l = -(m l * m k) := fun k l hkl => by
    simp only [m]; split_ifs with h1 h2 h2
    · exact cb _ _ fun h => hkl (Fin.ext (by simpa using congrArg Fin.val h))
    · exact cbc _ _
    · rw [cbc, neg_neg]
    · exact cc _ _ fun h => hkl (Fin.ext (by have := congrArg Fin.val h; simp only at this; omega))
  have e1 : half b c = word m [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31] := by
    simp only [half, word, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl
  have e2 : full b * full c = word m [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15, 16, 24, 17, 25, 18, 26, 19, 27, 20, 28, 21, 29, 22, 30, 23, 31] := by
    simp only [full, K, word, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl
  rw [e1, e2]
  exact word_eq sm cm (by decide +kernel)
end Half

section Main
variable (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sc : ∀ α, c α * c α = 1) (cc : ∀ α β, α ≠ β → c α * c β = -(c β * c α))
  (cab : ∀ α β, a α * b β = -(b β * a α)) (cbc : ∀ α β, b α * c β = -(c β * b α))
include sa ca sb cb sc cc cab cbc

/-- **The combined half-turn is one on the invariant vectors of the lowest level.** `4096 = √2 ^ 24` is the factor left out in `rot`. -/
theorem half_turn {y : V} {z : ℂ} (hz : z * z = -1) (hy : ∀ α, b α y = (z * g8 α) • a α y)
    (h : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → (biv a i j + biv b i j + biv c i j) y = 0) :
    (rot a * rot b * rot c * half b c) y = (4096 : ℂ) • y := by
  have hc : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → biv c i j y = 0 := fun i j hij => by
    have h1 := h i j hij
    have h2 : i ≠ 8 ∧ j ≠ 8 ∧ i ≠ j := by clear * - hij; revert i j; decide
    rwa [LinearMap.add_apply, heavy_generator cab hz hy h2.1 h2.2.1 h2.2.2, zero_add] at h1
  have p01 := hc 0 1 (by decide)
  have p56 := hc 5 6 (by decide)
  have p24 := hc 2 4 (by decide)
  have p13 := hc 1 3 (by decide)
  have p46 := hc 4 6 (by decide)
  have l1 : rot c y = (16 : ℂ) • y := (light sc cc p01 p56 p24 p13 p46).2
  obtain ⟨w1, w2, -, -⟩ := products sc cc p01 p56 p24 p13 p46
  have l2 : full c y = y := by
    have e : full c = word c ([0, 8, 2, 10, 4, 12, 6, 14] ++ [1, 9, 3, 11, 5, 13, 7, 15]) := by
      have : full c = word c [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15] := by
        simp only [full, K, word, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        rfl
      rw [this]; exact word_eq sc cc (by decide +kernel)
    rw [e, word_append, Module.End.mul_apply, w2, w1]
  -- the light and the heavy operators commute
  have even_b : ∀ u α, K b u * c α = c α * K b u := fun u α => by
    simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, cbc, mul_neg, ← mul_assoc, cbc, neg_mul, neg_neg, mul_assoc]
  have comm_bc : ∀ u v, K b u * K c v = K c v * K b u := fun u v => by
    conv_lhs => rw [K]
    conv_rhs => rw [K]
    simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have := even_b u
    simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    rw [← mul_assoc, this, mul_assoc, this, ← mul_assoc]
  have comm_ab : ∀ u v, K a u * K b v = K b v * K a u := fun u v => by
    simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have : ∀ β, a (Fin.castLE (by norm_num) u) * a (Fin.natAdd 8 u) * b β = b β * (a (Fin.castLE (by norm_num) u) * a (Fin.natAdd 8 u)) := fun β => by
      rw [mul_assoc, cab, mul_neg, ← mul_assoc, cab, neg_mul, neg_neg, mul_assoc]
    rw [← mul_assoc, this, mul_assoc, this, ← mul_assoc]
  have c1 : Commute (rot c) (full b) := by
    unfold rot full
    refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun w hw => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
    exact (Commute.one_left _).add_left (comm_bc v u).symm
  -- the heavy factors: on the lowest level `K b u` and `K a u` agree
  let H : Submodule ℂ V := ⨅ u, LinearMap.eqLocus (K b u) (K a u)
  let C : Submodule ℂ V := LinearMap.eqLocus (rot a * (rot b * full b)) ((256 : ℂ) • (1 : Module.End ℂ V))
  have hHC : H ≤ C := by
    refine joint (K a) (K_sq sa ca) (K_comm sa ca) H C (fun u x hx => ?_) fun ε x hx hε => ?_
    · rw [Submodule.mem_iInf] at hx ⊢
      intro v
      have h1 : K b v x = K a v x := hx v
      change K b v (K a u x) = K a v (K a u x)
      rw [← Module.End.mul_apply, ← comm_ab, Module.End.mul_apply, h1, ← Module.End.mul_apply, ← Module.End.mul_apply, K_comm sa ca]
    · rw [Submodule.mem_iInf] at hx
      have hb : ∀ u, K b u x = ev (ε u) • x := fun u => (hx u : K b u x = K a u x).trans (hε u)
      have l1 : ∀ (m : Fin 16 → Module.End ℂ V), (∀ u, K m u x = ev (ε u) • x) → ∀ l : List (Fin 8), (l.map fun u => 1 + K m u).prod x = (l.map fun u => 1 + ev (ε u)).prod • x := fun m hm l => by
        induction l with
        | nil => simp
        | cons u l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, LinearMap.add_apply, hm, Module.End.one_apply, List.map_cons, List.prod_cons]; module
      have l2 : ∀ l : List (Fin 8), (l.map (K b)).prod x = (l.map fun u => ev (ε u)).prod • x := fun l => by
        induction l with
        | nil => simp
        | cons u l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, hb, List.map_cons, List.prod_cons]; module
      change rot a (rot b (full b x)) = (256 : ℂ) • x
      unfold rot full
      rw [l2, map_smul, l1 b hb, map_smul, map_smul, l1 a hε, smul_smul, smul_smul]
      congr 1
      have sc : ∀ β : Bool, (1 + ev β) * (1 + ev β) * ev β = -2 := fun β => by
        have h1 : ev β * ev β = -1 := by cases β <;> simp [ev]
        linear_combination (ev β + 2) * h1
      have l3 : ∀ l : List (Fin 8), (l.map fun u => ev (ε u)).prod * (l.map fun u => 1 + ev (ε u)).prod * (l.map fun u => 1 + ev (ε u)).prod = (-2) ^ l.length := fun l => by
        induction l with
        | nil => simp
        | cons u l ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ, ← ih]
          linear_combination ((l.map fun u => ev (ε u)).prod * (l.map fun u => 1 + ev (ε u)).prod * (l.map fun u => 1 + ev (ε u)).prod) * sc (ε u)
      rw [l3, List.length_finRange]; norm_num
  have hyH : y ∈ H := by
    rw [Submodule.mem_iInf]
    exact fun u => heavy_modes ca cab hz hy u
  have h2 : rot a (rot b (full b y)) = (256 : ℂ) • y := hHC hyH
  rw [half_eq sb cb sc cc cbc]
  change rot a (rot b (rot c (full b (full c y)))) = (4096 : ℂ) • y
  rw [l2, ← Module.End.mul_apply (rot c), c1.eq, Module.End.mul_apply, l1, map_smul, map_smul, map_smul, h2, smul_smul]
  norm_num

/-- **Consequence.** A vector of the lowest level that is invariant under the rotations and on which the combined half-turn is `-1` vanishes. -/
theorem odd_vanishes {y : V} {z : ℂ} (hz : z * z = -1) (hy : ∀ α, b α y = (z * g8 α) • a α y)
    (h : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → (biv a i j + biv b i j + biv c i j) y = 0)
    (hodd : (rot a * rot b * rot c * half b c) y = -((4096 : ℂ) • y)) : y = 0 := by
  rw [half_turn sa ca sb cb sc cc cab cbc hz hy h, eq_neg_iff_add_eq_zero, ← add_smul] at hodd
  exact (smul_eq_zero_iff_right (by norm_num)).mp hodd
end Main

#print axioms heavy_generator
#print axioms heavy_modes
#print axioms half_eq
#print axioms half_turn
#print axioms odd_vanishes
end
end FCP.LowestLevel
