import GramField

/-! LOCAL CANDIDATE, not qualified. When does a homogeneous polynomial of the right symmetry vanish?

`solve0`: coefficients that satisfy given linear relations are zero if a table of weights combines the relations to the unit matrix.
`Sh m h`: `h` is homogeneous of degree `2 m` in three variables, even in each, symmetric in the last two, and zero for `σ₀ = 0`.
**`Sh.uniq`**: if moreover `h(σ) + h(σ with 0,1 exchanged) + h(σ with 0,2 exchanged) = 0` and `h` vanishes at given integer points, a table
checked by the kernel gives `h = 0`. **`scal_uniq`**: the same for functions invariant under all rotations. -/

set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.MatField
noncomputable section
open Finset FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape

abbrev Ix := ℕ × ℕ × ℕ
/-- `Σ w_i ρ_i(t)`. -/
def cmb : List ℚ → List (Ix → ℚ) → Ix → ℚ
  | q :: w, ρ :: R, t => q * ρ t + cmb w R t
  | _, _, _ => 0
def solved : List Ix → List (List ℚ) → List Ix → List (Ix → ℚ) → Bool
  | t :: S, w :: W, T, R => (T.all fun t' => decide (cmb w R t' = if t = t' then 1 else 0)) && solved S W T R
  | [], _, _, _ => true
  | _, _, _, _ => false

theorem cmb_zero (T : List Ix) (hT : T.Nodup) (c : Ix → ℝ) : ∀ (R : List (Ix → ℚ)) (w : List ℚ), (∀ ρ ∈ R, ∑ t ∈ T.toFinset, c t * (ρ t : ℝ) = 0) → ∑ t ∈ T.toFinset, c t * (cmb w R t : ℝ) = 0
  | [], w, _ => sum_eq_zero fun t _ => by cases w <;> simp [cmb]
  | _ :: _, [], _ => sum_eq_zero fun t _ => by simp [cmb]
  | ρ :: R, q :: w, h => by
    have a := h ρ List.mem_cons_self
    have b := cmb_zero T hT c R w fun ρ' h' => h ρ' (List.mem_cons_of_mem _ h')
    have e : ∑ t ∈ T.toFinset, c t * (cmb (q :: w) (ρ :: R) t : ℝ) = q * ∑ t ∈ T.toFinset, c t * (ρ t : ℝ) + ∑ t ∈ T.toFinset, c t * (cmb w R t : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_
      change c t * ((q * ρ t + cmb w R t : ℚ) : ℝ) = _
      push_cast; ring
    rw [e, a, b]; ring
theorem solve0 {T : List Ix} (hT : T.Nodup) {c : Ix → ℝ} {R : List (Ix → ℚ)} (h : ∀ ρ ∈ R, ∑ t ∈ T.toFinset, c t * (ρ t : ℝ) = 0) :
    ∀ (S : List Ix) (W : List (List ℚ)), (∀ t ∈ S, t ∈ T) → solved S W T R = true → ∀ t ∈ S, c t = 0
  | [], _, _, _, t, hs => absurd hs (List.not_mem_nil)
  | _ :: _, [], _, k, _, _ => absurd k Bool.false_ne_true
  | s :: S, w :: W, m, k, t, hs => by
    have k' : ((T.all fun t' => decide (cmb w R t' = if s = t' then 1 else 0)) && solved S W T R) = true := k
    rw [Bool.and_eq_true] at k'
    rcases List.mem_cons.mp hs with rfl | hs
    · have z := cmb_zero T hT c R w h
      have e : ∑ t' ∈ T.toFinset, c t' * (cmb w R t' : ℝ) = c t := by
        rw [sum_congr rfl fun t' ht' => by rw [of_decide_eq_true (List.all_eq_true.mp k'.1 t' (List.mem_toFinset.mp ht'))]]
        rw [sum_eq_single t (fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; simp) (fun hn => absurd (List.mem_toFinset.mpr (m t List.mem_cons_self)) hn)]
        simp
      rw [← e, z]
    · exact solve0 hT h S W (fun t h' => m t (List.mem_cons_of_mem _ h')) k'.2 t hs

/-! ### Entries of matrix fields -/
def pmo (t : Ix) : Fn := fun σ => σ 0 ^ (2 * t.1) * (σ 1 ^ (2 * t.2.1) * σ 2 ^ (2 * t.2.2) + σ 1 ^ (2 * t.2.2) * σ 2 ^ (2 * t.2.1))
/-- Exponents `(i, j, k)`, `i ≥ 1`, `j ≥ k`, of weight `m`. -/
def pl (m : ℕ) : List Ix := (List.range m).flatMap fun i => ((List.range (m - (i + 1) + 1)).filter fun j => Nat.ble (m - (i + 1) - j) j).map fun j => (i + 1, j, m - (i + 1) - j)
theorem mem_pl {m : ℕ} {t : Ix} (h1 : 1 ≤ t.1) (h2 : t.2.2 ≤ t.2.1) (h3 : t.1 + t.2.1 + t.2.2 = m) : t ∈ pl m := by
  obtain ⟨i, j, k⟩ := t
  dsimp only at h1 h2 h3
  unfold pl
  refine List.mem_flatMap.mpr ⟨i - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), Nat.ble_eq_true_of_le (by omega)⟩, ?_⟩⟩
  refine Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega))

structure Sh (m : ℕ) (h : Fn) : Prop where
  mon : h ∈ Mon (2 * m)
  sg : ∀ a b c, h ![-a, b, c] = h ![a, b, c] ∧ h ![a, -b, c] = h ![a, b, c] ∧ h ![a, b, -c] = h ![a, b, c]
  sw : ∀ a b c, h ![a, c, b] = h ![a, b, c]
  zr : ∀ b c, h ![0, b, c] = 0

theorem vec3 (σ : Fin 3 → ℝ) : σ = ![σ 0, σ 1, σ 2] := by funext i; fin_cases i <;> rfl
/-- Signs, exchange of the last two, and removal of the part without `σ₀`. -/
def prj : Fn →ₗ[ℝ] Fn where
  toFun f σ := (sgns f ![σ 0, σ 1, σ 2] + sgns f ![σ 0, σ 2, σ 1]) - (sgns f ![0, σ 1, σ 2] + sgns f ![0, σ 2, σ 1])
  map_add' f g := by funext σ; simp only [sgns, Pi.add_apply]; ring
  map_smul' r f := by funext σ; simp only [sgns, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem prj_mn {m : ℕ} (t : Ix) (ht : t.1 + t.2.1 + t.2.2 = 2 * m) : prj (mn t) ∈ Submodule.span ℝ (pmo '' ((pl m).toFinset : Set Ix)) := by
  obtain ⟨i, j, k⟩ := t
  dsimp only at ht
  by_cases h : (i % 2 = 0 ∧ j % 2 = 0 ∧ k % 2 = 0) ∧ i ≠ 0
  · obtain ⟨⟨hi, hj, hk⟩, h0⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i', i = 2 * i' := ⟨i / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ i', j = 2 * i' := ⟨j / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ i', k = 2 * i' := ⟨k / 2, by omega⟩
    have e : prj (mn (2 * i, 2 * j, 2 * k)) = (8 : ℝ) • pmo (i, max j k, min j k) := by
      funext σ
      change (sgns (mn _) _ + sgns (mn _) _) - (sgns (mn _) _ + sgns (mn _) _) = 8 * pmo _ σ
      simp only [sgns_mn]
      have z : (0 : ℝ) ^ (2 * i) = 0 := zero_pow (by omega)
      have s (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      simp only [mn, pmo, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, z]
      rcases le_total j k with hh | hh
      · rw [max_eq_right hh, min_eq_left hh]; ring
      · rw [max_eq_left hh, min_eq_right hh]; ring
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_pl ?_ ?_ ?_)), rfl⟩)
    · dsimp only; omega
    · dsimp only; exact min_le_max
    · dsimp only; omega
  · have e : prj (mn (i, j, k)) = 0 := by
      funext σ
      change (sgns (mn _) _ + sgns (mn _) _) - (sgns (mn _) _ + sgns (mn _) _) = 0
      simp only [sgns_mn]
      by_cases h0 : i = 0
      · subst h0; simp only [mn, Matrix.cons_val_zero, pow_zero]; ring_nf; simp only [Matrix.cons_val_one, Matrix.cons_val]; ring
      · have o : i % 2 = 1 ∨ j % 2 = 1 ∨ k % 2 = 1 := by omega
        have s (n : ℕ) (hn : n % 2 = 1) : (-1 : ℝ) ^ n = -1 := (Nat.odd_iff.mpr hn).neg_one_pow
        rcases o with o | o | o <;> · rw [s _ o]; ring
    rw [e]; exact Submodule.zero_mem _

theorem Sh.coef {m : ℕ} {h : Fn} (H : Sh m h) : ∃ c : Ix → ℝ, ∀ σ, h σ = ∑ t ∈ (pl m).toFinset, c t * pmo t σ := by
  have le : Mon (2 * m) ≤ (Submodule.span ℝ (pmo '' ((pl m).toFinset : Set Ix))).comap prj := Submodule.span_le.mpr (by rintro _ ⟨t, ht, rfl⟩; exact prj_mn t ht)
  have k : prj h ∈ Submodule.span ℝ (pmo '' ((pl m).toFinset : Set Ix)) := le H.mon
  have e : prj h = (16 : ℝ) • h := by
    funext σ
    have s0 (a b c) := (H.sg a b c).1; have s1 (a b c) := (H.sg a b c).2.1; have s2 (a b c) := (H.sg a b c).2.2
    change (sgns h _ + sgns h _) - (sgns h _ + sgns h _) = 16 * h σ
    conv_rhs => rw [vec3 σ]
    simp only [sgns, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s0, s1, s2, H.zr, H.sw]; ring
  rw [e] at k
  have k' : h ∈ Submodule.span ℝ (pmo '' ((pl m).toFinset : Set Ix)) := by
    have := Submodule.smul_mem _ (1 / 16 : ℝ) k
    rwa [smul_smul, show (1 / 16 : ℝ) * 16 = 1 by norm_num, one_smul] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp k'
  exact ⟨c, fun σ => by rw [← hc, Finset.sum_apply]; exact sum_congr rfl fun t _ => rfl⟩

abbrev P3 := ℤ × ℤ × ℤ
def pmq (t : Ix) (X : P3) : ℤ := X.1 ^ (2 * t.1) * (X.2.1 ^ (2 * t.2.1) * X.2.2 ^ (2 * t.2.2) + X.2.1 ^ (2 * t.2.2) * X.2.2 ^ (2 * t.2.1))
def relZ (X : P3) (t : Ix) : ℚ := pmq t X
def relT (X : P3) (t : Ix) : ℚ := (pmq t X + pmq t (X.2.1, X.1, X.2.2) + pmq t (X.2.2, X.2.1, X.1) : ℤ)
def rv (X : P3) : Fin 3 → ℝ := ![(X.1 : ℝ), (X.2.1 : ℝ), (X.2.2 : ℝ)]
theorem pmq_eq (t : Ix) (X : P3) : ((pmq t X : ℤ) : ℝ) = pmo t (rv X) := by unfold pmq pmo rv; push_cast; simp
/-- The table for the points `Z` (values) and `Y` (sums over exchanges). -/
def tabM (m : ℕ) (Z Y : List P3) (W : List (List ℚ)) : Bool := decide (pl m).Nodup && solved (pl m) W (pl m) (Z.map relZ ++ Y.map relT)

/-- **Uniqueness.** -/
theorem Sh.uniq {m : ℕ} {h : Fn} (H : Sh m h) {Z Y : List P3} {W : List (List ℚ)} (k : tabM m Z Y W = true) (hz : ∀ X ∈ Z, h (rv X) = 0)
    (ht : ∀ a b c, h ![a, b, c] + h ![b, a, c] + h ![c, b, a] = 0) (σ : Fin 3 → ℝ) : h σ = 0 := by
  obtain ⟨c, hc⟩ := H.coef
  unfold tabM at k; rw [Bool.and_eq_true] at k
  have z := solve0 (of_decide_eq_true k.1) (c := c) (R := Z.map relZ ++ Y.map relT) (fun ρ hρ => by
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hρ
      rw [← hz X hX, hc]; refine sum_congr rfl fun t _ => ?_
      rw [← pmq_eq]; unfold relZ; push_cast; rfl
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hρ
      have := ht X.1 X.2.1 X.2.2
      rw [hc, hc, hc, ← sum_add_distrib, ← sum_add_distrib] at this
      rw [← this]; refine sum_congr rfl fun t _ => ?_
      have a := pmq_eq t X; have b := pmq_eq t (X.2.1, X.1, X.2.2); have d := pmq_eq t (X.2.2, X.2.1, X.1)
      unfold rv at a b d; dsimp only at b d
      rw [← a, ← b, ← d]; unfold relT; push_cast; ring) (pl m) W (fun _ h => h) k.2
  rw [hc]; exact sum_eq_zero fun t ht => by rw [z t (List.mem_toFinset.mp ht), zero_mul]

/-! ### Invariant functions -/
/-- Exponents of `s^a u^b v^c`, weight `n`. -/
def il (n : ℕ) : List Ix := (List.range (n / 3 + 1)).flatMap fun c => (List.range ((n - 3 * c) / 2 + 1)).map fun b => (n - 3 * c - 2 * b, b, c)
theorem mem_il {n : ℕ} {t : Ix} (h : t.1 + 2 * t.2.1 + 3 * t.2.2 = n) : t ∈ il n := by
  obtain ⟨a, b, c⟩ := t
  dsimp only at h
  exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), Prod.ext (by dsimp only; omega) rfl⟩⟩
def emq (t : Ix) (X : P3) : ℤ := (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2) ^ t.1 * (X.1 ^ 2 * X.2.1 ^ 2 + X.1 ^ 2 * X.2.2 ^ 2 + X.2.1 ^ 2 * X.2.2 ^ 2) ^ t.2.1 * (X.1 ^ 2 * X.2.1 ^ 2 * X.2.2 ^ 2) ^ t.2.2
def relS (X : P3) (t : Ix) : ℚ := emq t X
def tabS (n : ℕ) (Z : List P3) (W : List (List ℚ)) : Bool := decide (il n).Nodup && ((il n).all fun t => decide (t.1 + 2 * t.2.1 + 3 * t.2.2 = n)) && solved (il n) W (il n) (Z.map relS)

/-- The scalars at a diagonal point. -/
theorem sm_lit (e : Ix) (σ : Fin 3 → ℝ) : sm e (lit σ) = (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2) ^ e.1 * (σ 0 ^ 2 * σ 1 ^ 2 + σ 0 ^ 2 * σ 2 ^ 2 + σ 1 ^ 2 * σ 2 ^ 2) ^ e.2.1 * (σ 0 ^ 2 * σ 1 ^ 2 * σ 2 ^ 2) ^ e.2.2 := by
  have d01 : ((0 : Fin 3) = 1) = False := by simp
  have d02 : ((0 : Fin 3) = 2) = False := by simp
  have d12 : ((1 : Fin 3) = 2) = False := by simp
  unfold sm
  rw [ss_eq, uu_eq]; unfold vv V3
  simp only [dot_lit, d01, d02, d12, ite_true, ite_false]
  congr 2 <;> ring

/-- **Uniqueness for invariant functions.** -/
theorem scal_uniq {n : ℕ} {f : Pt → ℝ} (hf : Inv f) (cf : Continuous f) (hp : (fun σ => f (dg σ)) ∈ Mon (2 * n)) {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true)
    (hz : ∀ X ∈ Z, f (lit (rv X)) = 0) (x : Pt) : f x = 0 := by
  obtain ⟨c, hc⟩ := form_even hf cf hp
  unfold tabS at k; rw [Bool.and_eq_true, Bool.and_eq_true] at k
  have hi : idx n = (il n).toFinset := by
    ext t; rw [mem_idx, List.mem_toFinset]
    exact ⟨mem_il, fun h => of_decide_eq_true (List.all_eq_true.mp k.1.2 t h)⟩
  have hc' (x : Pt) : f x = ∑ t ∈ (il n).toFinset, c t * sm t x := by rw [hc, hi]; rfl
  have z := solve0 (of_decide_eq_true k.1.1) (c := c) (R := Z.map relS) (fun ρ hρ => by
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hρ
    rw [← hz X hX, hc']; refine sum_congr rfl fun t _ => ?_
    rw [sm_lit]; unfold relS emq rv; push_cast; simp) (il n) W (fun _ h => h) k.2
  rw [hc']; exact sum_eq_zero fun t ht => by rw [z t (List.mem_toFinset.mp ht), zero_mul]

#print axioms Sh.uniq
#print axioms scal_uniq
end
end FCP.MatField
