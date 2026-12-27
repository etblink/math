import CliffordWords
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe

/-! LOCAL CANDIDATE, not qualified. Obligation D2 and the light part of D4 of `PROOF_OBLIGATION_ODD`.

`m α`, `α = 0..15`: anticommuting operators with square one on any complex vector space. `biv i j = Σ (γ_i γ_j)_{αβ} m_α m_β` with the original gamma matrices; up to a factor it is the rotation generator of the plane `(i,j)` on 16 fermions.

If `y` is killed by the generators of the five planes (0,1), (5,6), (2,4), (1,3), (4,6), which lie in the seven axes 0..6, then the generator of the plane (8,7) has only the weights `-2, 0, 2` on `y`, and a rotation by `π` in that plane leaves `y` unchanged.

Method: with `K u = m_u m_{u+8}` the hypotheses say that certain products of four `K u` are one on `y`. So the occupied modes form a word of the extended Hamming code of length 8, whose weights are 0, 4, 8. No matrices on 256 components. -/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace FCP.LightInvariants
noncomputable section
open FCP.CliffordWords FCP.BFSSGamma9
open private gammaInt from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : Fin 16 → Module.End ℂ V}

/-- `Σ (γ_i γ_j)_{αβ} m_α m_β`. -/
def biv (m : Fin 16 → Module.End ℂ V) (i j : Fin 9) : Module.End ℂ V := ∑ α : Fin 16, ∑ β : Fin 16, (((gamma i * gamma j) α β : ℝ) : ℂ) • (m α * m β)

theorem gamma_entry (i j : Fin 9) (α β : Fin 16) : (gamma i * gamma j) α β = (((gammaInt i * gammaInt j) α β : ℤ) : ℝ) := by
  have h : gamma i * gamma j = (gammaInt i * gammaInt j).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul]; rfl
  rw [h]; rfl

theorem biv_eval (i j : Fin 9) (t : Fin 16 → Fin 16) (s : Fin 16 → ℤ) (h : ∀ α β, (gammaInt i * gammaInt j) α β = if β = t α then s α else 0) :
    biv m i j = ∑ α, ((s α : ℤ) : ℂ) • (m α * m (t α)) := by
  unfold biv
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single (t α)]
  · rw [gamma_entry, h, ite_eq_left rfl]; push_cast; rfl
  · intro β _ hβ; rw [gamma_entry, h, ite_eq_right hβ]; simp
  · intro h1; exact absurd (Finset.mem_univ _) h1

section Pairs
variable (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a))
include hs hc

/-- Four disjoint pairs. -/
theorem pairs {a a' b b' c c' d d' : Fin 16} (h : nf [a, a', a, a'] = (-1, []) ∧ nf [b, b', b, b'] = (-1, []) ∧ nf [c, c', c, c'] = (-1, []) ∧ nf [d, d', d, d'] = (-1, []) ∧
      nf [a, a', b, b'] = nf [b, b', a, a'] ∧ nf [a, a', c, c'] = nf [c, c', a, a'] ∧ nf [a, a', d, d'] = nf [d, d', a, a'] ∧ nf [b, b', c, c'] = nf [c, c', b, b'] ∧
      nf [b, b', d, d'] = nf [d, d', b, b'] ∧ nf [c, c', d, d'] = nf [d, d', c, c']) {y : V}
    (hy : (m a * m a' + m b * m b' + m c * m c' + m d * m d') y = 0) {l : List (Fin 16)} (hl : nf [a, a', b, b', c, c', d, d'] = nf l) : word m l y = y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have w : ∀ p q r s : Fin 16, word m [p, q, r, s] = m p * m q * (m r * m s) := fun p q r s => by simp [word, mul_assoc]
  have e := four (by rw [← w, ← w]; exact word_eq hs hc h5) (by rw [← w, ← w]; exact word_eq hs hc h6) (by rw [← w, ← w]; exact word_eq hs hc h7) (by rw [← w, ← w]; exact word_eq hs hc h8)
    (by rw [← w, ← w]; exact word_eq hs hc h9) (by rw [← w, ← w]; exact word_eq hs hc h10) (by rw [← w]; exact word_neg_one hs hc h1) (by rw [← w]; exact word_neg_one hs hc h2)
    (by rw [← w]; exact word_neg_one hs hc h3) (by rw [← w]; exact word_neg_one hs hc h4) hy
  rw [← word_eq hs hc hl]
  have : word m [a, a', b, b', c, c', d, d'] = m a * m a' * (m b * m b') * (m c * m c' * (m d * m d')) := by simp [word, mul_assoc]
  rw [this]; exact e
end Pairs

/-! ### The five planes. -/
section Planes
variable (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a))
include hc

theorem biv01 : biv m 0 1 = (2 : ℂ) • ((m 2 * m 0 + m 6 * m 4 + m 10 * m 8 + m 14 * m 12) + (m 1 * m 3 + m 5 * m 7 + m 9 * m 11 + m 13 * m 15)) := by
  rw [biv_eval 0 1 ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13] ![-1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1] (by decide +kernel)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 0 2 (by decide), hc 3 1 (by decide), hc 4 6 (by decide), hc 7 5 (by decide), hc 8 10 (by decide), hc 11 9 (by decide), hc 12 14 (by decide), hc 15 13 (by decide)]
  module

theorem biv56 : biv m 5 6 = (2 : ℂ) • ((m 2 * m 0 + m 6 * m 4 + m 10 * m 8 + m 14 * m 12) - (m 1 * m 3 + m 5 * m 7 + m 9 * m 11 + m 13 * m 15)) := by
  rw [biv_eval 5 6 ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13] ![-1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1] (by decide +kernel)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 0 2 (by decide), hc 3 1 (by decide), hc 4 6 (by decide), hc 7 5 (by decide), hc 8 10 (by decide), hc 11 9 (by decide), hc 12 14 (by decide), hc 15 13 (by decide)]
  module

theorem biv24 : biv m 2 4 = (2 : ℂ) • ((m 6 * m 4 + m 7 * m 5 + m 14 * m 12 + m 15 * m 13) - (m 2 * m 0 + m 3 * m 1 + m 10 * m 8 + m 11 * m 9)) := by
  rw [biv_eval 2 4 ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13] ![1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1] (by decide +kernel)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 0 2 (by decide), hc 1 3 (by decide), hc 4 6 (by decide), hc 5 7 (by decide), hc 8 10 (by decide), hc 9 11 (by decide), hc 12 14 (by decide), hc 13 15 (by decide)]
  module

theorem biv56' : biv m 5 6 = (2 : ℂ) • ((m 6 * m 4 + m 7 * m 5 + m 14 * m 12 + m 15 * m 13) + (m 2 * m 0 + m 3 * m 1 + m 10 * m 8 + m 11 * m 9)) := by
  rw [biv56 hc, hc 1 3 (by decide), hc 5 7 (by decide), hc 9 11 (by decide), hc 13 15 (by decide)]
  module

theorem biv13 : biv m 1 3 = (2 : ℂ) • ((m 3 * m 2 + m 4 * m 5 + m 11 * m 10 + m 12 * m 13) + (m 1 * m 0 + m 6 * m 7 + m 9 * m 8 + m 14 * m 15)) := by
  rw [biv_eval 1 3 ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14] ![-1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1] (by decide +kernel)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 0 1 (by decide), hc 2 3 (by decide), hc 5 4 (by decide), hc 7 6 (by decide), hc 8 9 (by decide), hc 10 11 (by decide), hc 13 12 (by decide), hc 15 14 (by decide)]
  module

theorem biv46 : biv m 4 6 = (2 : ℂ) • ((m 3 * m 2 + m 4 * m 5 + m 11 * m 10 + m 12 * m 13) - (m 1 * m 0 + m 6 * m 7 + m 9 * m 8 + m 14 * m 15)) := by
  rw [biv_eval 4 6 ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14] ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1] (by decide +kernel)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 0 1 (by decide), hc 2 3 (by decide), hc 5 4 (by decide), hc 7 6 (by decide), hc 8 9 (by decide), hc 10 11 (by decide), hc 13 12 (by decide), hc 15 14 (by decide)]
  module

/-- `K u = m_u m_{u+8}`; their sum is the generator of the plane (8,7). -/
def K (m : Fin 16 → Module.End ℂ V) (u : Fin 8) : Module.End ℂ V := word m [Fin.castLE (by norm_num) u, Fin.natAdd 8 u]

theorem biv87 : biv m 8 7 = (2 : ℂ) • ∑ u, K m u := by
  rw [biv_eval 8 7 ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7] ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1] (by decide +kernel)]
  have e : ∑ u, K m u = m 0 * m 8 + m 1 * m 9 + m 2 * m 10 + m 3 * m 11 + m 4 * m 12 + m 5 * m 13 + m 6 * m 14 + m 7 * m 15 := by
    rw [Fin.sum_univ_eight]; simp only [K, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl
  rw [e]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  rw [hc 8 0 (by decide), hc 9 1 (by decide), hc 10 2 (by decide), hc 11 3 (by decide), hc 12 4 (by decide), hc 13 5 (by decide), hc 14 6 (by decide), hc 15 7 (by decide)]
  module
end Planes

/-! ### Invariant vectors. -/

/-- `± i` as a Gaussian integer. -/
def gi (b : Bool) : GaussianInt := if b then ⟨0, 1⟩ else ⟨0, -1⟩

theorem ev_gi (b : Bool) : ev b = GaussianInt.toComplex (gi b) := by
  cases b <;> simp [ev, gi, GaussianInt.toComplex_def]

/-- The codewords: if four products of four signs are one, the weight is `-2, 0, 2` and the half-turn is one. -/
theorem code : ∀ ε : Fin 8 → Bool, gi (ε 0) * (gi (ε 2) * (gi (ε 4) * gi (ε 6))) = 1 → gi (ε 1) * (gi (ε 3) * (gi (ε 5) * gi (ε 7))) = 1 → gi (ε 4) * (gi (ε 5) * (gi (ε 6) * gi (ε 7))) = 1 →
    gi (ε 2) * (gi (ε 3) * (gi (ε 4) * gi (ε 5))) = 1 → (∑ u, gi (ε u)) ^ 3 = -64 * ∑ u, gi (ε u) ∧ ∏ u, (1 + gi (ε u)) = 16 := by decide +kernel

section Main
variable (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a))
include hs hc

/-- The four products that are one on `y`. -/
theorem products {y : V} (h01 : biv m 0 1 y = 0) (h56 : biv m 5 6 y = 0) (h24 : biv m 2 4 y = 0) (h13 : biv m 1 3 y = 0) (h46 : biv m 4 6 y = 0) :
    word m [0, 8, 2, 10, 4, 12, 6, 14] y = y ∧ word m [1, 9, 3, 11, 5, 13, 7, 15] y = y ∧ word m [4, 12, 5, 13, 6, 14, 7, 15] y = y ∧ word m [2, 10, 3, 11, 4, 12, 5, 13] y = y := by
  have split : ∀ {P Q S D : Module.End ℂ V}, P = (2 : ℂ) • (S + D) → Q = (2 : ℂ) • (S - D) → P y = 0 → Q y = 0 → S y = 0 ∧ D y = 0 := by
    intro P Q S D h1 h2 h3 h4
    rw [h1, LinearMap.smul_apply, smul_eq_zero_iff_right two_ne_zero, LinearMap.add_apply] at h3
    rw [h2, LinearMap.smul_apply, smul_eq_zero_iff_right two_ne_zero, LinearMap.sub_apply] at h4
    have h5 : (2 : ℂ) • S y = 0 := by
      rw [show (2 : ℂ) • S y = (S y + D y) + (S y - D y) by module, h3, h4, add_zero]
    have h6 : (2 : ℂ) • D y = 0 := by
      rw [show (2 : ℂ) • D y = (S y + D y) - (S y - D y) by module, h3, h4, sub_zero]
    exact ⟨(smul_eq_zero_iff_right two_ne_zero).mp h5, (smul_eq_zero_iff_right two_ne_zero).mp h6⟩
  obtain ⟨a1, a2⟩ := split (biv01 hc) (biv56 hc) h01 h56
  obtain ⟨b1, -⟩ := split (biv56' hc) (biv24 hc) h56 h24
  obtain ⟨c1, -⟩ := split (biv13 hc) (biv46 hc) h13 h46
  exact ⟨pairs hs hc (by decide +kernel) a1 (by decide +kernel), pairs hs hc (by decide +kernel) a2 (by decide +kernel), pairs hs hc (by decide +kernel) b1 (by decide +kernel), pairs hs hc (by decide +kernel) c1 (by decide +kernel)⟩

theorem K_sq (u : Fin 8) : K m u * K m u = -1 := by
  unfold K; rw [← word_append]; exact word_neg_one hs hc (by revert u; decide +kernel)

theorem K_comm (u v : Fin 8) : K m u * K m v = K m v * K m u := by
  unfold K; rw [← word_append, ← word_append]; exact word_eq hs hc (by revert u v; decide +kernel)

omit hs hc in
theorem word_K (a b c d : Fin 8) (y : V) : word m [Fin.castLE (by norm_num) a, Fin.natAdd 8 a, Fin.castLE (by norm_num) b, Fin.natAdd 8 b, Fin.castLE (by norm_num) c, Fin.natAdd 8 c, Fin.castLE (by norm_num) d, Fin.natAdd 8 d] y =
    K m a (K m b (K m c (K m d y))) := by simp [K, word]

/-- **Vectors invariant under the rotations of the axes 0..6.** Only five planes are used. The generator `X = Σ K u` of the plane (8,7), which is `biv m 8 7 / 2`, satisfies `X³ = -64 X`: its weights are `-2, 0, 2`. The rotation by `π` in that plane, `∏ (1 + K u) / √2`, is one. -/
theorem light {y : V} (h01 : biv m 0 1 y = 0) (h56 : biv m 5 6 y = 0) (h24 : biv m 2 4 y = 0) (h13 : biv m 1 3 y = 0) (h46 : biv m 4 6 y = 0) :
    ((∑ u, K m u) ^ 3) y = (-64 : ℂ) • (∑ u, K m u) y ∧ ((List.finRange 8).map fun u => 1 + K m u).prod y = (16 : ℂ) • y := by
  obtain ⟨w1, w2, w3, w4⟩ := products hs hc h01 h56 h24 h13 h46
  let E : List (Fin 16) → Submodule ℂ V := fun l => LinearMap.eqLocus (word m l) 1
  let H : Submodule ℂ V := E [0, 8, 2, 10, 4, 12, 6, 14] ⊓ (E [1, 9, 3, 11, 5, 13, 7, 15] ⊓ (E [4, 12, 5, 13, 6, 14, 7, 15] ⊓ E [2, 10, 3, 11, 4, 12, 5, 13]))
  let C : Submodule ℂ V := LinearMap.eqLocus ((∑ u, K m u) ^ 3) ((-64 : ℂ) • ∑ u, K m u) ⊓ LinearMap.eqLocus ((List.finRange 8).map fun u => 1 + K m u).prod ((16 : ℂ) • (1 : Module.End ℂ V))
  have hyH : y ∈ H := ⟨w1, w2, w3, w4⟩
  have stable : ∀ l : List (Fin 16), (∀ u : Fin 8, nf (l ++ [Fin.castLE (by norm_num) u, Fin.natAdd 8 u]) = nf ([Fin.castLE (by norm_num) u, Fin.natAdd 8 u] ++ l)) → ∀ u, ∀ z ∈ E l, K m u z ∈ E l := fun l hl u z hz => by
    have h1 : word m l z = z := hz
    change word m l (K m u z) = K m u z
    have h2 : word m l * K m u = K m u * word m l := by unfold K; rw [← word_append, ← word_append]; exact word_eq hs hc (hl u)
    rw [← Module.End.mul_apply, h2, Module.End.mul_apply, h1]
  have hHC : H ≤ C := by
    refine joint (K m) (K_sq hs hc) (K_comm hs hc) H C (fun u z hz => ⟨stable _ (by decide +kernel) u z hz.1, stable _ (by decide +kernel) u z hz.2.1, stable _ (by decide +kernel) u z hz.2.2.1, stable _ (by decide +kernel) u z hz.2.2.2⟩) fun ε z hz hε => ?_
    by_cases h0 : z = 0
    · rw [h0]; exact C.zero_mem
    have four' : ∀ a b c d : Fin 8, K m a (K m b (K m c (K m d z))) = z → gi (ε a) * (gi (ε b) * (gi (ε c) * gi (ε d))) = 1 := fun a b c d h1 => by
      have h5 : K m a (K m b (K m c (K m d z))) = (ev (ε d) * (ev (ε c) * (ev (ε b) * ev (ε a)))) • z := by
        simp only [hε, map_smul, smul_smul]
        congr 1; ring
      have h2 : (ev (ε d) * (ev (ε c) * (ev (ε b) * ev (ε a)))) • z = (1 : ℂ) • z := by rw [one_smul, ← h5, h1]
      have h3 := smul_left_injective ℂ h0 h2
      simp only [ev_gi, ← map_mul] at h3
      have h4 := GaussianInt.toComplex_injective (h3.trans (map_one _).symm)
      rw [← h4]; ring
    obtain ⟨c1, c2⟩ := code ε (four' 0 2 4 6 ((word_K 0 2 4 6 z).symm.trans hz.1)) (four' 1 3 5 7 ((word_K 1 3 5 7 z).symm.trans hz.2.1)) (four' 4 5 6 7 ((word_K 4 5 6 7 z).symm.trans hz.2.2.1)) (four' 2 3 4 5 ((word_K 2 3 4 5 z).symm.trans hz.2.2.2))
    have hsum : (∑ u, K m u) z = (∑ u, ev (ε u)) • z := by rw [LinearMap.sum_apply, Finset.sum_smul]; exact Finset.sum_congr rfl fun u _ => hε u
    have hS : GaussianInt.toComplex (∑ u, gi (ε u)) = ∑ u, ev (ε u) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun u _ => (ev_gi _).symm
    have c1' : (∑ u, ev (ε u)) ^ 3 = -64 * ∑ u, ev (ε u) := by
      have h1 : GaussianInt.toComplex ((∑ u, gi (ε u)) ^ 3) = GaussianInt.toComplex (-64 * ∑ u, gi (ε u)) := congrArg _ c1
      rw [map_pow, map_mul, map_neg, map_ofNat, hS] at h1; exact h1
    have c2' : ∏ u, (1 + ev (ε u)) = 16 := by
      have h1 : GaussianInt.toComplex (∏ u, (1 + gi (ε u))) = GaussianInt.toComplex 16 := congrArg _ c2
      rw [map_prod, map_ofNat] at h1
      rw [← h1]; exact Finset.prod_congr rfl fun u _ => by rw [map_add, map_one, ev_gi]
    refine ⟨?_, ?_⟩
    · change ((∑ u, K m u) ^ 3) z = (-64 : ℂ) • (∑ u, K m u) z
      rw [pow_succ, pow_two, Module.End.mul_apply, Module.End.mul_apply, hsum, map_smul, map_smul, hsum, map_smul, hsum, smul_smul, smul_smul, smul_smul, ← c1']
      congr 1; ring
    · change ((List.finRange 8).map fun u => 1 + K m u).prod z = (16 : ℂ) • z
      have hl : ∀ l : List (Fin 8), (l.map fun u => 1 + K m u).prod z = (l.map fun u => 1 + ev (ε u)).prod • z := fun l => by
        induction l with
        | nil => simp
        | cons u l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, LinearMap.add_apply, hε, Module.End.one_apply, List.map_cons, List.prod_cons]; module
      rw [hl, ← c2', ← List.ofFn_eq_map, List.prod_ofFn]
  exact hHC hyH
end Main

#print axioms code
#print axioms products
#print axioms light
end
end FCP.LightInvariants
