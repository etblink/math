import BlockArrays

/-! LOCAL CANDIDATE, not qualified. The nine literal contractions on stored arrays.

`cf k j`: configuration whose block `b` is in the state numbered by the digit `b` of `j`. **`K_array`**:
`K_{a, sp x} (Σ_j v j · bs k j) = 2 u Σ_j (sumV N (lvs N R) v) j · bs k j`, `u = 1` or `i`. `ex_inner`, `ex_apart`: inner products
of arrays are integer sums; different block occupations are orthogonal. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.PackedColumns FCP.BlockColumns FCP.DigitArrays
open FCP.TriangleGauge (sp om ew Cfg mk mk_bits) 
open FCP.TreeRecords (ew' vec vecG)
open Finset
open scoped InnerProductSpace

/-! ### Four digits -/
def sB (N : ℕ) (b : Fin 4) : ℕ := (![1 * N * N * N, 1 * N * N, 1 * N, 1] : Fin 4 → ℕ) b
def dgt (N : ℕ) (b : Fin 4) (j : ℕ) : ℕ := j / sB N b % N
def DD (N : ℕ) : ℕ := 1 * N * N * N * N
def enc (N : ℕ) (q : Fin 4 → ℕ) : ℕ := q 0 * (1 * N * N * N) + q 1 * (1 * N * N) + q 2 * (1 * N) + q 3 * 1

theorem sB_pos {N : ℕ} (h : 0 < N) (b : Fin 4) : 0 < sB N b := by
  unfold sB; fin_cases b
  · change 0 < 1 * N * N * N; positivity
  · change 0 < 1 * N * N; positivity
  · change 0 < 1 * N; positivity
  · exact one_pos
theorem enc_dig {N : ℕ} {q : Fin 4 → ℕ} (hq : ∀ b, q b < N) (b : Fin 4) : dgt N b (enc N q) = q b := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt (hq 0)
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
  have a3 : enc N q = N * (N * (N * q 0 + q 1) + q 2) + q 3 := by unfold enc; ring
  have a2 : enc N q / N = N * (N * q 0 + q 1) + q 2 := by rw [a3, Nat.mul_add_div hN, Nat.div_eq_of_lt h3, add_zero]
  have a1 : enc N q / N / N = N * q 0 + q 1 := by rw [a2, Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
  have a0 : enc N q / N / N / N = q 0 := by rw [a1, Nat.mul_add_div hN, Nat.div_eq_of_lt h1, add_zero]
  unfold dgt sB
  fin_cases b
  · change enc N q / (1 * N * N * N) % N = q 0
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.div_one, a0, Nat.mod_eq_of_lt h0]
  · change enc N q / (1 * N * N) % N = q 1
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.div_one, a1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  · change enc N q / (1 * N) % N = q 2
    rw [← Nat.div_div_eq_div_mul, Nat.div_one, a2, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · change enc N q / 1 % N = q 3
    rw [Nat.div_one, a3, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
theorem enc_all {N j : ℕ} (hN : 0 < N) (hj : j < DD N) : j = enc N fun b => dgt N b j := by
  unfold enc
  change j = j / (1 * N * N * N) % N * _ + j / (1 * N * N) % N * _ + j / (1 * N) % N * _ + j / 1 % N * _
  have e1 := Nat.div_add_mod j N
  have e2 := Nat.div_add_mod (j / N) N
  have e3 := Nat.div_add_mod (j / N / N) N
  have e4 : j / N / N / N % N = j / N / N / N := Nat.mod_eq_of_lt (by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; refine Nat.div_lt_of_lt_mul (hj.trans_eq ?_); unfold DD; ring)
  simp only [← Nat.div_div_eq_div_mul, Nat.div_one]
  rw [e4]
  generalize j / N / N / N = q0 at *
  generalize j / N / N % N = q1 at *
  generalize j / N / N = u at *
  generalize j / N % N = q2 at *
  generalize j / N = w at *
  generalize j % N = q3 at *
  rw [← e1, ← e2, ← e3]; ring
theorem enc_upd {N : ℕ} (q : Fin 4 → ℕ) (b : Fin 4) (r : ℕ) : enc N q - q b * sB N b + r * sB N b = enc N (Function.update q b r) := by
  unfold enc sB
  fin_cases b
  · change _ - q 0 * (1 * N * N * N) + r * (1 * N * N * N) = _
    simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide), Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]; omega
  · change _ - q 1 * (1 * N * N) + r * (1 * N * N) = _
    simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide), Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide)]; omega
  · change _ - q 2 * (1 * N) + r * (1 * N) = _
    change _ = Function.update q 2 r 0 * _ + Function.update q 2 r 1 * _ + Function.update q 2 r 2 * _ + Function.update q 2 r 3 * 1
    simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 2 by decide), Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]; omega
  · change _ - q 3 * 1 + r * 1 = _
    change _ = Function.update q 3 r 0 * _ + Function.update q 3 r 1 * _ + Function.update q 3 r 2 * _ + Function.update q 3 r 3 * 1
    simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]; omega
theorem dgt_lt {N : ℕ} (hN : 0 < N) (b : Fin 4) (j : ℕ) : dgt N b j < N := Nat.mod_lt _ hN
theorem dgt_set {N j r : ℕ} (hN : 0 < N) (hj : j < DD N) (hr : r < N) (b c : Fin 4) :
    dgt N c (j - dgt N b j * sB N b + r * sB N b) = if c = b then r else dgt N c j := by
  have e : j - dgt N b j * sB N b + r * sB N b = enc N (Function.update (fun b => dgt N b j) b r) := by
    rw [← enc_upd, ← enc_all hN hj]
  rw [e, enc_dig]
  · by_cases h : c = b
    · subst h; rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h, ite_eq_right h]
  · intro c'
    by_cases h : c' = b
    · subst h; rw [Function.update_self]; exact hr
    · rw [Function.update_of_ne h]; exact dgt_lt hN _ _

/-! ### Configurations -/
def pr (t : Fin 8 × Fin 8) (j : Fin 8) : Fin 8 := if j.val % 2 = 0 then t.1 else t.2
def cf (k j : ℕ) : Cfg := fun t => pr (stt k (dgt (nn k) (blk t) j)) t
theorem pr_bl : ∀ (b : Fin 4) (t : Fin 8 × Fin 8), pr t (bl b 0) = t.1 ∧ pr t (bl b 1) = t.2 := by
  intro b t
  have h : (bl b 0).val % 2 = 0 ∧ (bl b 1).val % 2 ≠ 0 := by revert b; decide
  unfold pr; exact ⟨ite_eq_left h.1, ite_eq_right h.2⟩
theorem cf_block (k j : ℕ) (b : Fin 4) : (cf k j (bl b 0), cf k j (bl b 1)) = stt k (dgt (nn k) b j) := by
  unfold cf; rw [bl_blk, bl_blk, (pr_bl b _).1, (pr_bl b _).2]
theorem cf_set {k j r : ℕ} (hk : k < 7) (hj : j < DD (nn k)) (hr : r < nn k) (b : Fin 4) :
    cf k (j - dgt (nn k) b j * sB (nn k) b + r * sB (nn k) b) = up b (stt k r).1 (stt k r).2 (cf k j) := by
  funext t
  by_cases h : blk t = b
  · have e : cf k (j - dgt (nn k) b j * sB (nn k) b + r * sB (nn k) b) t = pr (stt k r) t := by
      unfold cf; rw [dgt_set (nn_pos hk) hj hr, ite_eq_left h]
    rw [e]
    rcases bl_cases b t h with rfl | rfl
    · rw [up_zero, (pr_bl b _).1]
    · rw [up_one, (pr_bl b _).2]
  · rw [up_out _ _ _ _ h]; unfold cf; rw [dgt_set (nn_pos hk) hj hr, ite_eq_right h]

/-! ### Columns -/
def cz (z : ℤ × ℤ) : ℂ := z.1 + z.2 * Complex.I
theorem cz_add (z w : ℤ × ℤ) : cz (z + w) = cz z + cz w := by unfold cz; rw [Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem cz_zero : cz (0, 0) = 0 := by unfold cz; push_cast; ring
theorem cz_ip : ∀ z : ZMod 4, cz (ipZ z) = ip z := by
  intro z
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by revert z; decide
  rcases this with rfl | rfl | rfl | rfl
  · rw [ip_zero, show ipZ 0 = (1, 0) from rfl]; unfold cz; push_cast; ring
  · rw [ip_one, show ipZ 1 = (0, 1) from rfl]; unfold cz; push_cast; ring
  · rw [ip_two, show ipZ 2 = (-1, 0) from rfl]; unfold cz; push_cast; ring
  · rw [show (3 : ZMod 4) = 2 + 1 by decide, ip_add, ip_two, ip_one, show ipZ (2 + 1) = (0, -1) from rfl]; unfold cz; push_cast; ring
/-- The unit. -/
def uc (u : Bool) : ℂ := bif u then Complex.I else 1
theorem cz_uz (u : Bool) (z : ℤ) : cz (uz u z) = 2 * uc u * z := by
  cases u <;> unfold cz uz uc <;> dsimp only [cond] <;> push_cast <;> ring

section Gen
variable {A : Type*} [AddCommGroup A] [Module ℂ A]
/-- One flip of a column, as a sum over the states. -/
theorem flip_sum (e : ℕ → A) (g : A) {N i : ℕ} {c : ℤ × ℤ} (h : c = (0, 0) ∨ (i < N ∧ e i = g)) :
    ∑ r ∈ range N, cz (bif Nat.beq i r then c else (0, 0)) • e r = cz c • g := by
  rcases h with rfl | ⟨h, rfl⟩
  · rw [cz_zero, zero_smul]; exact sum_eq_zero fun r _ => by cases Nat.beq i r <;> exact (congrArg (· • e r) cz_zero).trans (zero_smul _ _)
  · rw [sum_eq_single i]
    · rw [show Nat.beq i i = true from Nat.beq_refl i]; rfl
    · intro r _ hr
      have : Nat.beq i r = false := by
        cases hb : Nat.beq i r
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb).symm hr
      rw [this]; exact (congrArg (· • e r) cz_zero).trans (zero_smul _ _)
    · exact fun hi => absurd (mem_range.mpr h) hi

theorem column (E : Cfg → A) (a x : Fin 3) {k j : ℕ} (hk : k < 7) (hj : j < DD (nn k)) :
    ∑ b, ∑ p, ip (loc a x b p (cf k j (bl b 0)) (cf k j (bl b 1))) • E (mv a x b p (cf k j)) =
      ∑ b, ∑ r ∈ range (nn k), (2 * uc (un a.val x.val k) * (ent (R a.val x.val k) r (dgt (nn k) b j) : ℂ)) • E (cf k (j - dgt (nn k) b j * sB (nn k) b + r * sB (nn k) b)) := by
  refine sum_congr rfl fun b _ => ?_
  have hd := dgt_lt (nn_pos hk) b j
  have ht := cf_block k j b
  have cs := fun r (hr : r < nn k) => cf_set hk hj hr b
  generalize dgt (nn k) b j = d at *
  have t0 : cf k j (bl b 0) = (stt k d).1 := congrArg Prod.fst ht
  have t1 : cf k j (bl b 1) = (stt k d).2 := congrArg Prod.snd ht
  let G (h : ℕ) : A := E (up b (mt a.val x.val h (stt k d)).1 (mt a.val x.val h (stt k d)).2 (cf k j))
  have m (h r : Fin 2) : mv a x b (pp h r) (cf k j) = up b (mt a.val x.val h.val (stt k d)).1 (mt a.val x.val h.val (stt k d)).2 (cf k j) := by
    unfold mv; rw [t0, t1, ← pair_flips a x b h r]
  have s (h : Fin 2) : ip (loc a x b (pp h 0) (stt k d).1 (stt k d).2) • E (mv a x b (pp h 0) (cf k j)) + ip (loc a x b (pp h 1) (stt k d).1 (stt k d).2) • E (mv a x b (pp h 1) (cf k j)) =
      cz (ct a.val x.val h.val (stt k d)) • G h.val := by
    rw [m, m, ← add_smul, ← cz_ip, ← cz_ip, ← cz_add, pair_terms]
  rw [t0, t1, Fin.sum_univ_four]
  have s0 := s 0
  have s1 := s 1
  rw [show ∀ p q r s : A, p + q + r + s = (p + q) + (r + s) from fun _ _ _ _ => by abel]
  refine (congrArg₂ (· + ·) s0 s1).trans ?_
  let e (r : ℕ) : A := E (up b (stt k r).1 (stt k r).2 (cf k j))
  have q (h : Fin 2) := flip_sum e (G h.val) (N := nn k) (i := ix k (mt a.val x.val h.val (stt k d))) (c := ct a.val x.val h.val (stt k d)) (by
    rcases closed a x h k hk d hd with c | ⟨c, c'⟩
    · exact Or.inl c
    · exact Or.inr ⟨c, by dsimp only [e, G]; rw [c']⟩)
  rw [← q 0, ← q 1, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [cs r (mem_range.mp hr), ← add_smul, ← cz_add, ← cz_uz, ← cols a x k hk d hd r (mem_range.mp hr)]
  rfl
end Gen

/-! ### The literal operators -/
def bs (k j : ℕ) : Fermion 2 := ew' (cf k j)
/-- The four levels with one matrix. -/
def lvs (N : ℕ) (M : Mat) : List (ℕ × Mat) := [(sB N 0, M), (sB N 1, M), (sB N 2, M), (sB N 3, M)]
theorem lvs_ok {N : ℕ} (hN : 0 < N) {M : Mat} (hl : M.length = N) (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) : okL (DD N) N (lvs N M) := by
  have h (b : Fin 4) : ∃ g, DD N = sB N b * N * g := by
    fin_cases b
    · exact ⟨1, by change 1 * N * N * N * N = 1 * N * N * N * N * 1; ring⟩
    · exact ⟨N, by change 1 * N * N * N * N = 1 * N * N * N * N; ring⟩
    · exact ⟨N * N, by change 1 * N * N * N * N = 1 * N * N * (N * N); ring⟩
    · exact ⟨N * N * N, by change 1 * N * N * N * N = 1 * N * (N * N * N); ring⟩
  intro e he
  unfold lvs at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨sB_pos hN 0, h 0, hl, hM⟩
  · exact ⟨sB_pos hN 1, h 1, hl, hM⟩
  · exact ⟨sB_pos hN 2, h 2, hl, hM⟩
  · exact ⟨sB_pos hN 3, h 3, hl, hM⟩

/-- `K_{a, sp x}`. -/
def KK (a x : Fin 3) : Fermion 2 →L[ℂ] Fermion 2 := originalTrialK pairedAlgebraData a (sp x)

theorem KK_ew (a x : Fin 3) (z : Cfg) : KK a x (ew' z) = ∑ b, ∑ p, ip (loc a x b p (z (bl b 0)) (z (bl b 1))) • ew' (mv a x b p z) := by
  change originalTrialK pairedAlgebraData a (sp x) (packedCarrier (ew z)) = _
  rw [packK_literal, block_column, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum]; exact sum_congr rfl fun p _ => map_smul _ _ _

theorem lvs_sum {A : Type*} [AddCommGroup A] [Module ℂ A] (e : ℕ → A) (N j : ℕ) (M : Mat) (c : ℂ) :
    ∑ b, ∑ r ∈ range N, (c * (ent M r (dgt N b j) : ℂ)) • e (j - dgt N b j * sB N b + r * sB N b) =
      c • ((lvs N M).map fun p => ∑ r ∈ range N, (ent p.2 r (j / p.1 % N) : ℂ) • e (j - j / p.1 % N * p.1 + r * p.1)).sum := by
  simp only [mul_smul, ← smul_sum]
  rw [Fin.sum_univ_four]
  unfold lvs dgt
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, add_assoc, add_assoc]
theorem gen_array {A : Type*} [AddCommGroup A] [Module ℂ A] (K : A →ₗ[ℂ] A) (E : Cfg → A) (a x : Fin 3)
    (hK : ∀ z, K (E z) = ∑ b, ∑ p, ip (loc a x b p (z (bl b 0)) (z (bl b 1))) • E (mv a x b p z)) {k : ℕ} (hk : k < 7) (v : ℕ → ℤ) :
    K (ex (fun j => E (cf k j)) (DD (nn k)) v) = (2 * uc (un a.val x.val k)) • ex (fun j => E (cf k j)) (DD (nn k)) (sumV (nn k) (lvs (nn k) (R a.val x.val k)) v) := by
  obtain ⟨hl, hM⟩ := R_shape a x k hk
  rw [← sumV_sum (nn_pos hk) (fun j => E (cf k j)) v _ (lvs_ok (nn_pos hk) hl hM), smul_sum]
  unfold ex
  rw [map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul, smul_comm]
  have h1 := lvs_sum (fun j => E (cf k j)) (nn k) j (R a.val x.val k) (2 * uc (un a.val x.val k))
  have h2 := column E a x hk (mem_range.mp hj)
  exact congrArg (fun y => (v j : ℂ) • y) ((hK (cf k j)).trans (h2.trans h1))
section Total
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
/-- `Σ_k c k Σ_j v k j · e k j`, all block occupations together. The instances are fixed here: statements at
`Fermion 2` use this definition only, never a bare sum or scalar. -/
def exV (e : ℕ → ℕ → A) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) : A := ∑ k ∈ range 7, c k • ex (e k) (DD (nn k)) (v k)
theorem gen_total (K : A →L[ℂ] A) (E : Cfg → A) (a x : Fin 3)
    (hK : ∀ z, K (E z) = ∑ b, ∑ p, ip (loc a x b p (z (bl b 0)) (z (bl b 1))) • E (mv a x b p z)) (B : ℕ → ℕ → A) (hB : B = fun k j => E (cf k j)) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) :
    K (exV B c v) = exV B (fun k => 2 * uc (un a.val x.val k) * c k) (fun k => sumV (nn k) (lvs (nn k) (R a.val x.val k)) (v k)) := by
  subst hB; unfold exV; rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_smul]
  have := gen_array K.toLinearMap E a x hK (mem_range.mp hk) (v k)
  exact (congrArg (fun y => c k • y) this).trans (by rw [smul_smul, mul_comm])
end Total
/-- The vector of a family of arrays. -/
def EV (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) : Fermion 2 := exV bs c v
theorem bs_eq : bs = fun k j => ew' (cf k j) := rfl
/-- **A literal contraction on arrays.** -/
theorem K_array (a x : Fin 3) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) :
    KK a x (EV c v) = EV (fun k => 2 * uc (un a.val x.val k) * c k) (fun k => sumV (nn k) (lvs (nn k) (R a.val x.val k)) (v k)) :=
  gen_total (KK a x) ew' a x (KK_ew a x) bs bs_eq c v

/-! ### Orthogonality -/
/-- Block occupation and number of a state. -/
def rk (t : Fin 8 × Fin 8) : ℕ × ℕ :=
  let k := ([0, 1, 1, 2, 1, 2, 2, 3] : List ℕ).getD t.1.val 0 + ([0, 1, 1, 2, 1, 2, 2, 3] : List ℕ).getD t.2.val 0
  (k, ix k t)
theorem rk_stt : ∀ k < 7, ∀ d < nn k, rk (stt k d) = (k, d) := by decide +kernel
theorem stt_inj (k) (hk : k < 7) (d) (hd : d < nn k) (k') (hk' : k' < 7) (d') (hd' : d' < nn k') (h : stt k d = stt k' d') : k = k' ∧ d = d' := by
  have e := (rk_stt k hk d hd).symm.trans ((congrArg rk h).trans (rk_stt k' hk' d' hd'))
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
theorem cf_inj {k j k' j' : ℕ} (hk : k < 7) (hk' : k' < 7) (hj : j < DD (nn k)) (hj' : j' < DD (nn k')) (h : cf k j = cf k' j') : k = k' ∧ j = j' := by
  have e (b : Fin 4) : stt k (dgt (nn k) b j) = stt k' (dgt (nn k') b j') := by rw [← cf_block, ← cf_block, h]
  have i (b : Fin 4) := stt_inj k hk _ (dgt_lt (nn_pos hk) b j) k' hk' _ (dgt_lt (nn_pos hk') b j') (e b)
  obtain ⟨rfl, -⟩ := i 0
  refine ⟨rfl, ?_⟩
  rw [enc_all (nn_pos hk) hj, enc_all (nn_pos hk) hj']
  exact congrArg _ (funext fun b => (i b).2)

/- Named on purpose, as in `TreeRecords`. -/
theorem carrier_inner (u v : PackedCoordinates) : ⟪packedCarrier u, packedCarrier v⟫_ℂ = ⟪u, v⟫_ℂ :=
  LinearIsometry.inner_map_map (⟨(packedCarrier : PackedCoordinates →ₗ[ℂ] Fermion 2), packedCarrier_norm⟩ : PackedCoordinates →ₗᵢ[ℂ] Fermion 2) u v
theorem gen_inner {n : Type*} [Fintype n] [DecidableEq n] (f : Cfg → n) (hf : Function.Injective f) (c : Cfg → ℂ) (hc : ∀ z, ‖c z‖ = 1) (z w : Cfg) :
    ⟪c z • (EuclideanSpace.single (f z) (1 : ℂ) : EuclideanSpace ℂ n), c w • EuclideanSpace.single (f w) (1 : ℂ)⟫_ℂ = if z = w then 1 else 0 := by
  rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases h : z = w
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Complex.conj_mul', hc]; norm_num
  · rw [ite_eq_right h, ite_eq_right fun e => h (hf e), mul_zero, mul_zero]
theorem ew_inner (z w : Cfg) : ⟪ew z, ew w⟫_ℂ = if z = w then 1 else 0 := gen_inner mk FCP.TreeRecords.mk_injective FCP.TreeRecords.gz FCP.TreeRecords.gz_norm z w
theorem ew'_inner (z w : Cfg) : ⟪ew' z, ew' w⟫_ℂ = if z = w then 1 else 0 := (carrier_inner _ _).trans (ew_inner z w)

theorem bs_inner {k j k' j' : ℕ} (hk : k < 7) (hk' : k' < 7) (hj : j < DD (nn k)) (hj' : j' < DD (nn k')) : ⟪bs k j, bs k' j'⟫_ℂ = if k = k' ∧ j = j' then 1 else 0 := by
  unfold bs; rw [ew'_inner]
  by_cases h : cf k j = cf k' j'
  · rw [ite_eq_left h, ite_eq_left (cf_inj hk hk' hj hj' h)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (by rw [e.1, e.2])]

section Inner
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
theorem ex_expand (e e' : ℕ → A) (D D' : ℕ) (v w : ℕ → ℤ) :
    ⟪ex e D v, ex e' D' w⟫_ℂ = ∑ i ∈ range D, ∑ j ∈ range D', ((v i * w j : ℤ) : ℂ) * ⟪e i, e' j⟫_ℂ := by
  unfold ex; rw [sum_inner]; refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]; refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, map_intCast]; push_cast; ring
theorem exV_inner (e : ℕ → ℕ → A) (h : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪e k i, e k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (c c' : ℕ → ℂ) (v w : ℕ → ℕ → ℤ) :
    ⟪exV e c v, exV e c' w⟫_ℂ = ∑ k ∈ range 7, (starRingEnd ℂ) (c k) * c' k * ((∑ j ∈ range (DD (nn k)), v k j * w k j : ℤ) : ℂ) := by
  unfold exV; rw [sum_inner]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [inner_sum, sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, ← mul_assoc, ex_expand]
    refine congrArg _ ?_
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single i]
    · rw [h k hk k hk i (mem_range.mp hi) i (mem_range.mp hi), ite_eq_left ⟨rfl, rfl⟩, mul_one]
    · intro j hj n; rw [h k hk k hk i (mem_range.mp hi) j (mem_range.mp hj), ite_eq_right fun e => n e.2.symm, mul_zero]
    · exact fun h => absurd hi h
  · intro k' hk' n
    rw [inner_smul_left, inner_smul_right, ex_expand, sum_eq_zero, mul_zero, mul_zero]
    exact fun i hi => sum_eq_zero fun j hj => by rw [h k hk k' (mem_range.mp hk') i (mem_range.mp hi) j (mem_range.mp hj), ite_eq_right fun e => n e.1.symm, mul_zero]
  · exact fun h => absurd (mem_range.mpr hk) h
end Inner

/-- **Inner products are integer sums.** -/
theorem EV_inner (c c' : ℕ → ℂ) (v w : ℕ → ℕ → ℤ) :
    ⟪EV c v, EV c' w⟫_ℂ = ∑ k ∈ range 7, (starRingEnd ℂ) (c k) * c' k * ((∑ j ∈ range (DD (nn k)), v k j * w k j : ℤ) : ℂ) :=
  exV_inner bs (fun _ hk _ hk' _ hi _ hj => bs_inner hk hk' hi hj) c c' v w

#print axioms K_array
#print axioms EV_inner
end
end FCP.BlockArrays
