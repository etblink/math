import TwoArr

/-! LOCAL CANDIDATE, not qualified. A combination of two-block bilinears on a vector given by arrays.

`X0 h k L κ v`: creation in the blocks `2h, 2h+1`, from the array `v` of the states with `k` particles in each block; `Y0`: annihilation from `k + 1`.
**`two_sum`**: the image of a vector with equal occupations is supported on the two families `Wt h (k+1) k`, and on each of them it is the sum of the
two contributions, `XX` from below and `YY` from above, each with its phase. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TwoCol
noncomputable section
open FCP.PackedColumns FCP.BlockForm FCP.DigitArrays FCP.PackOps
open FCP.BlockArrays (nn nn_pos stt sB dgt dgt_lt DD enc)
open FCP.TwoTab
open Finset

abbrev OL := List (ℤ × O3)
/-- Units agree along a list. -/
def okK (L : OL) (κ : ℕ → Bool) : Prop := ∀ e ∈ L, ∀ K < 7, kp (oi e.2) K = κ K

theorem np_ok : ∀ k < 6, (0 < np k ∧ nn k ≤ np k ∧ nn (k + 1) ≤ np k) := by decide
theorem tab_ok : ∀ (w : Bool) (μ : Fin 6), ∀ k < 6, okT (np k) (aU (tb2 w) μ.val k) = true ∧ okT (np k) (aD (tb2 w) μ.val k) = true ∧ Nat.ble (mw (aU (tb2 w) μ.val k).M) 1 = true ∧ Nat.ble (mw (aD (tb2 w) μ.val k).M) 1 = true := by decide +kernel

/-- One product. -/
def lv2 (N : ℕ) (h : Fin 2) (M0 M1 : Mat) (v : ℕ → ℤ) : ℕ → ℤ := lv M0 N (sB N (b0 h)) (lv M1 N (sB N (b1 h)) v)
def X0 (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  (L.map fun e => ∑ p : Fin 4, e.1 * cu (oi e.2) p.val k * lv2 (np k) h (aU (tb2 κ) (f0 e.2 p).val k).M (aU (tb2 κ) (f1 e.2 p).val k).M v j).sum
def Y0 (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  (L.map fun e => ∑ p : Fin 4, e.1 * cd (oi e.2) p.val (k + 1) * lv2 (np k) h (aD (tb2 κ) (f0 e.2 p).val k).M (aD (tb2 κ) (f1 e.2 p).val k).M v j).sum
/-- Parity of the first triangle, for the digit of a block. -/
def cx (N k' : ℕ) (b : Fin 4) (j : ℕ) : ZMod 2 := ch (stt k' (dgt N b j))
def XX (h : Fin 2) (k : ℕ) (L : OL) (κ : ℕ → Bool) (v : ℕ → ℤ) (j : ℕ) : ℤ := sg2 (cx (np k) (k + 1) (b0 h) j) (cx (np k) (k + 1) (b1 h) j) * X0 h k L (κ k) (pdv (nn k) (np k) v) j
def YY (h : Fin 2) (k : ℕ) (L : OL) (κ : ℕ → Bool) (v : ℕ → ℤ) (j : ℕ) : ℤ := sg2 (cx (np k) k (b0 h) j) (cx (np k) k (b1 h) j) * Y0 h k L (κ (k + 1)) (pdv (nn (k + 1)) (np k) v) j

/-- States of the changed pair and of the others. -/
def Wt (h : Fin 2) (k' k'' : ℕ) (q : Fin 4 → ℕ) : Fin 4 → B2 := fun b => if b = b0 h ∨ b = b1 h then stt k' (q b) else stt k'' (q b)
theorem Wt_upd (h : Fin 2) (k' k'' : ℕ) (q : Fin 4 → ℕ) (r0 r1 : ℕ) :
    Function.update (Function.update (fun b => stt k'' (q b)) (b0 h) (stt k' r0)) (b1 h) (stt k' r1) = Wt h k' k'' (Function.update (Function.update q (b0 h) r0) (b1 h) r1) := by
  have n := b01 h
  funext b; unfold Wt
  by_cases e1 : b = b1 h
  · subst e1; rw [Function.update_self, Function.update_self, ite_eq_left (Or.inr rfl)]
  · rw [Function.update_of_ne e1, Function.update_of_ne e1]
    by_cases e0 : b = b0 h
    · subst e0; rw [Function.update_self, Function.update_self, ite_eq_left (Or.inl rfl)]
    · rw [Function.update_of_ne e0, Function.update_of_ne e0, ite_eq_right (by rintro (e | e); exacts [e0 e, e1 e])]
theorem Wt_swap (h : Fin 2) (k' k'' : ℕ) (q : Fin 4 → ℕ) : Wt (1 - h) k' k'' q = Wt h k'' k' q := by
  have c : ∀ (h : Fin 2) (b : Fin 4), (b = b0 (1 - h) ∨ b = b1 (1 - h)) ↔ ¬ (b = b0 h ∨ b = b1 h) := by decide
  funext b; unfold Wt
  by_cases e : b = b0 h ∨ b = b1 h
  · rw [ite_eq_left e, ite_eq_right fun e' => (c h b).mp e' e]
  · rw [ite_eq_right e, ite_eq_left ((c h b).mpr e)]

section Gen
variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : (Fin 4 → B2) → A)
/-- One product on all digits. -/
theorem prod_sum (h : Fin 2) {k K k' : ℕ} {N : ℕ} (hN : 0 < N) (κ : Bool) {T0 T1 : Tb} (t0 : okT N T0 = true) (t1 : okT N T1 = true) (w : ℕ → ℤ) :
    ∑ j ∈ range (DD N), (w j : ℂ) • dbS N T0.M T1.M (dgt N (b0 h) j) (dgt N (b1 h) j) (HU E h k' κ fun b => stt K (dgt N b j)) =
      ∑ j ∈ range (DD N), ((sg2 (cx N k' (b0 h) j) (cx N k' (b1 h) j) * lv2 N h T0.M T1.M w j : ℤ) : ℂ) • ip (ff κ (cx N k' (b0 h) j) (cx N k' (b1 h) j)) • E (Wt h k' K fun b => dgt N b j) := by
  obtain ⟨-, l0, q0⟩ := okT_get t0
  obtain ⟨-, l1, q1⟩ := okT_get t1
  have n := b01 h
  let H : (Fin 4 → ℕ) → A := fun q => ((sg2 (ch (stt k' (q (b0 h)))) (ch (stt k' (q (b1 h)))) : ℂ) * ip (ff κ (ch (stt k' (q (b0 h)))) (ch (stt k' (q (b1 h)))))) • E (Wt h k' K q)
  have e := pair_lv hN l0 l1 q0 q1 n H w
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (e.trans (sum_congr rfl fun j _ => ?_))
  · refine congrArg (fun F => (w j : ℂ) • dbS N T0.M T1.M (dgt N (b0 h) j) (dgt N (b1 h) j) F) (funext fun r0 => funext fun r1 => ?_)
    dsimp only [H]; unfold HU
    rw [Wt_upd, Function.update_self, Function.update_of_ne n, Function.update_self]
  · dsimp only [H]; unfold lv2 cx
    simp only [smul_smul]; congr 1; push_cast; ring

variable (Q : O3 → A →ₗ[ℂ] A)
/-- The column property. -/
def Col : Prop := ∀ (o : O3) (κ : ZMod 2) (τ : Fin 4 → B2), (∀ b, pt (τ b) = κ) →
    Q o (E τ) = ∑ h, ∑ p, (∑ r, ip (Uf (f0 o p) (τ (b0 h)) + Uf (f1 o p) (τ (b1 h)) + cst o h p r κ (oc (f0 o p) (τ (b0 h))) (oc (f1 o p) (τ (b1 h))))) • E (fl o h p τ)
/-- The vector of an array of states with `K` particles in each block. -/
def lvl (K : ℕ) (v : ℕ → ℤ) : A := ∑ j ∈ range (DD (nn K)), (v j : ℂ) • E fun b => stt K (dgt (nn K) b j)
def LQ (L : OL) (w : A) : A := (L.map fun e => (e.1 : ℂ) • Q e.2 w).sum
theorem LQ_sum {ι : Type*} (s : Finset ι) (L : OL) (f : ι → A) : LQ Q L (∑ i ∈ s, f i) = ∑ i ∈ s, LQ Q L (f i) := by
  unfold LQ; induction L with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib]; rw [← ih, map_sum, smul_sum]

def outX (h : Fin 2) (k : ℕ) (κ : Bool) (w : ℕ → ℤ) : A :=
  ∑ j ∈ range (DD (np k)), (w j : ℂ) • ip (ff κ (cx (np k) (k + 1) (b0 h) j) (cx (np k) (k + 1) (b1 h) j)) • E (Wt h (k + 1) k fun b => dgt (np k) b j)
def outY (h : Fin 2) (k : ℕ) (κ : Bool) (w : ℕ → ℤ) : A :=
  ∑ j ∈ range (DD (np k)), (w j : ℂ) • ip (ff κ (cx (np k) k (b0 h) j) (cx (np k) k (b1 h) j)) • E (Wt h k (k + 1) fun b => dgt (np k) b j)

theorem list_smul_sum {ι κ' : Type*} [Fintype κ'] (s : Finset ι) (L : List (ℤ × O3)) (g : ℤ × O3 → κ' → ι → ℤ) (F : ι → A) (sg : ι → ℤ) :
    ∑ j ∈ s, ((sg j * (L.map fun e => ∑ p, g e p j).sum : ℤ) : ℂ) • F j = (L.map fun e => ∑ p, ∑ j ∈ s, ((sg j * g e p j : ℤ) : ℂ) • F j).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ← ih, sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_cons, List.sum_cons, ← sum_smul, ← add_smul]; congr 1; push_cast; rw [mul_add, mul_sum]
theorem list_smul (c : ℂ) {α : Type*} (L : List α) (f : α → A) : c • (L.map f).sum = (L.map fun e => c • f e).sum := by
  induction L with
  | nil => simp
  | cons e L ih => rw [List.map_cons, List.sum_cons, smul_add, ih, List.map_cons, List.sum_cons]
theorem list_add {α : Type*} (L : List α) (f g : α → A) : (L.map fun e => f e + g e).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, ih]; abel
theorem list_fsum {α ι : Type*} (s : Finset ι) (L : List α) (f : α → ι → A) : (L.map fun e => ∑ i ∈ s, f e i).sum = ∑ i ∈ s, (L.map fun e => f e i).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

/-- One level. -/
theorem level_col (hQ : Col E Q) {L : OL} {κ : ℕ → Bool} (hL : okK L κ) {K : ℕ} (hK : K < 7) (v : ℕ → ℤ) :
    LQ Q L (lvl E K v) = ∑ h, ((if K < 6 then (2 : ℂ) • outX E h K (κ K) (XX h K L κ v) else 0) + (if 0 < K then (2 : ℂ) • outY E h (K - 1) (κ K) (YY h (K - 1) L κ v) else 0)) := by
  have hn := nn_pos hK
  -- one bilinear
  have one : ∀ e ∈ L, (e.1 : ℂ) • Q e.2 (lvl E K v) = ∑ h, ((if K < 6 then (2 : ℂ) • ∑ p : Fin 4, ∑ j ∈ range (DD (np K)), ((sg2 (cx (np K) (K + 1) (b0 h) j) (cx (np K) (K + 1) (b1 h) j) * (e.1 * cu (oi e.2) p.val K * lv2 (np K) h (aU (tb2 (κ K)) (f0 e.2 p).val K).M (aU (tb2 (κ K)) (f1 e.2 p).val K).M (pdv (nn K) (np K) v) j) : ℤ) : ℂ) • ip (ff (κ K) (cx (np K) (K + 1) (b0 h) j) (cx (np K) (K + 1) (b1 h) j)) • E (Wt h (K + 1) K fun b => dgt (np K) b j) else 0) +
      (if 0 < K then (2 : ℂ) • ∑ p : Fin 4, ∑ j ∈ range (DD (np (K - 1))), ((sg2 (cx (np (K - 1)) (K - 1) (b0 h) j) (cx (np (K - 1)) (K - 1) (b1 h) j) * (e.1 * cd (oi e.2) p.val K * lv2 (np (K - 1)) h (aD (tb2 (κ K)) (f0 e.2 p).val (K - 1)).M (aD (tb2 (κ K)) (f1 e.2 p).val (K - 1)).M (pdv (nn K) (np (K - 1)) v) j) : ℤ) : ℂ) • ip (ff (κ K) (cx (np (K - 1)) (K - 1) (b0 h) j) (cx (np (K - 1)) (K - 1) (b1 h) j)) • E (Wt h (K - 1) K fun b => dgt (np (K - 1)) b j) else 0)) := fun e he => by
    have hκ := hL e he K hK
    unfold lvl
    rw [map_sum, smul_sum]
    have c (j : ℕ) : (e.1 : ℂ) • Q e.2 ((v j : ℂ) • E fun b => stt K (dgt (nn K) b j)) = ∑ h, ∑ p, (e.1 : ℂ) • (v j : ℂ) •
        ((if K < 6 then (2 * (cu (oi e.2) p.val K : ℂ)) • dbS (np K) (aU (tb2 (κ K)) (f0 e.2 p).val K).M (aU (tb2 (κ K)) (f1 e.2 p).val K).M (dgt (nn K) (b0 h) j) (dgt (nn K) (b1 h) j) (HU E h (K + 1) (κ K) fun b => stt K (dgt (nn K) b j)) else 0) +
        (if 0 < K then (2 * (cd (oi e.2) p.val K : ℂ)) • dbS (np (K - 1)) (aD (tb2 (κ K)) (f0 e.2 p).val (K - 1)).M (aD (tb2 (κ K)) (f1 e.2 p).val (K - 1)).M (dgt (nn K) (b0 h) j) (dgt (nn K) (b1 h) j) (HU E h (K - 1) (κ K) fun b => stt K (dgt (nn K) b j)) else 0)) := by
      rw [map_smul, hQ e.2 (K : ℕ) _ fun b => pt_stt K hK _ (dgt_lt hn b j)]
      simp only [smul_sum]
      refine sum_congr rfl fun h _ => sum_congr rfl fun p _ => ?_
      have := col_part E e.2 h p hK (fun b => dgt (nn K) b j) (fun b => dgt_lt hn b j)
      rw [hκ] at this; rw [← this]
    simp only [c]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    simp only [smul_add, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases k6 : K < 6
      · simp only [ite_eq_left k6]
        rw [smul_sum]
        refine sum_congr rfl fun p _ => ?_
        obtain ⟨t0, -⟩ := tab_ok (κ K) (f0 e.2 p) K k6
        obtain ⟨t1, -⟩ := tab_ok (κ K) (f1 e.2 p) K k6
        have ps := pad_sum hn (np_ok K k6).2.1 v fun q => dbS (np K) (aU (tb2 (κ K)) (f0 e.2 p).val K).M (aU (tb2 (κ K)) (f1 e.2 p).val K).M (q (b0 h)) (q (b1 h)) (HU E h (K + 1) (κ K) fun b => stt K (q b))
        have pr := prod_sum (k := K) (K := K) (k' := K + 1) E h (np_ok K k6).1 (κ K) t0 t1 (pdv (nn K) (np K) v)
        have a (j : ℕ) (w : A) : (e.1 : ℂ) • (v j : ℂ) • (2 * (cu (oi e.2) p.val K : ℂ)) • w = ((e.1 : ℂ) * (2 * (cu (oi e.2) p.val K : ℂ))) • (v j : ℂ) • w := by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
        simp only [a]
        rw [← smul_sum, ps, pr, smul_sum, smul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [smul_smul]; congr 1; push_cast; ring
      · simp only [ite_eq_right k6, smul_zero, sum_const_zero]
    · by_cases k0 : 0 < K
      · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
        have k6 : k < 6 := by omega
        simp only [ite_eq_left k0, Nat.add_sub_cancel]
        rw [smul_sum]
        refine sum_congr rfl fun p _ => ?_
        obtain ⟨-, t0, -⟩ := tab_ok (κ (k + 1)) (f0 e.2 p) k k6
        obtain ⟨-, t1, -⟩ := tab_ok (κ (k + 1)) (f1 e.2 p) k k6
        have ps := pad_sum hn (np_ok k k6).2.2 v fun q => dbS (np k) (aD (tb2 (κ (k + 1))) (f0 e.2 p).val k).M (aD (tb2 (κ (k + 1))) (f1 e.2 p).val k).M (q (b0 h)) (q (b1 h)) (HU E h k (κ (k + 1)) fun b => stt (k + 1) (q b))
        have pr := prod_sum (k := k) (K := k + 1) (k' := k) E h (np_ok k k6).1 (κ (k + 1)) t0 t1 (pdv (nn (k + 1)) (np k) v)
        have a (j : ℕ) (w : A) : (e.1 : ℂ) • (v j : ℂ) • (2 * (cd (oi e.2) p.val (k + 1) : ℂ)) • w = ((e.1 : ℂ) * (2 * (cd (oi e.2) p.val (k + 1) : ℂ))) • (v j : ℂ) • w := by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
        simp only [a]
        rw [← smul_sum, ps, pr, smul_sum, smul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [smul_smul]; congr 1; push_cast; ring
      · simp only [ite_eq_right k0, smul_zero, sum_const_zero]
  unfold LQ
  rw [List.map_congr_left one, list_fsum]
  refine sum_congr rfl fun h _ => ?_
  rw [list_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases k6 : K < 6
    · simp only [ite_eq_left k6]
      rw [← list_smul]; unfold outX XX X0
      rw [list_smul_sum (range (DD (np K))) L (fun e (p : Fin 4) j => e.1 * cu (oi e.2) p.val K * lv2 (np K) h (aU (tb2 (κ K)) (f0 e.2 p).val K).M (aU (tb2 (κ K)) (f1 e.2 p).val K).M (pdv (nn K) (np K) v) j)]
    · simp only [ite_eq_right k6]; simp
  · by_cases k0 : 0 < K
    · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      simp only [ite_eq_left k0, Nat.add_sub_cancel]
      rw [← list_smul]; unfold outY YY Y0
      rw [list_smul_sum (range (DD (np k))) L (fun e (p : Fin 4) j => e.1 * cd (oi e.2) p.val (k + 1) * lv2 (np k) h (aD (tb2 (κ (k + 1))) (f0 e.2 p).val k).M (aD (tb2 (κ (k + 1))) (f1 e.2 p).val k).M (pdv (nn (k + 1)) (np k) v) j)]
    · simp only [ite_eq_right k0]; simp

/-- **All levels.** -/
theorem two_sum (hQ : Col E Q) {L : OL} {κ : ℕ → Bool} (hL : okK L κ) (v : ℕ → ℕ → ℤ) :
    LQ Q L (∑ K ∈ range 7, lvl E K (v K)) = (2 : ℂ) • ∑ h : Fin 2, ∑ k ∈ range 6, (outX E h k (κ k) (XX h k L κ (v k)) + outY E (1 - h) k (κ (k + 1)) (YY (1 - h) k L κ (v (k + 1)))) := by
  rw [LQ_sum, sum_congr rfl fun K hK => level_col E Q hQ hL (mem_range.mp hK) (v K), sum_comm, smul_sum]
  simp only [sum_add_distrib, smul_add, smul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun h _ => ?_) ?_
  · rw [sum_range_succ, ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)
  · have : ∀ F : Fin 2 → A, ∑ h, F (1 - h) = ∑ h, F h := fun F => by rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]; rfl
    rw [this fun h => ∑ k ∈ range 6, (2 : ℂ) • outY E h k (κ (k + 1)) (YY h k L κ (v (k + 1)))]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_range_succ', ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun k hk => by rw [ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel]
end Gen

#print axioms two_sum
end
end FCP.TwoCol
