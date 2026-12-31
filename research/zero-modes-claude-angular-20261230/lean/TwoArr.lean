import TwoCol
import SeedArrays

/-! LOCAL CANDIDATE, not qualified. The two-block bilinears on digit arrays, before evaluation.

The matrices of `TwoTab` are compared with the exponents of `BlockForm` (`up_ok`, `dn_ok`) and the coefficients with the constant exponents (`coef_ok`).
**`col_up`**: one bilinear on a configuration with `K` particles in every block, as sums over the digits of the two changed blocks. `pair_lv`: such a sum
over all digits is two successive packed level operators. `pad_sum`: change of the base. Everything here holds for any module and any family `E`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TwoCol
noncomputable section
open OAI.BFSSQuantum FCP.PackedColumns FCP.BlockForm FCP.DigitArrays FCP.PackOps
open FCP.TriangleGauge (sp b3)
open FCP.BlockArrays (nn nn_pos stt ix uz ipZ cz cz_add cz_ip cz_uz cz_zero uc sB sB_pos dgt dgt_lt dgt_set DD enc enc_dig enc_all lvs_ok)
open FCP.TwoTab
open Finset

/-! ### Finite checks -/
/-- Parity of the first triangle. -/
def ch (t : B2) : ZMod 2 := ∑ y, b3 t.1 y
def c4 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 1
def bz4 (κ : Bool) : ZMod 4 := bif κ then 1 else 0
/-- Constant part of `Uf` (creation `o = 0`, annihilation `o = 1`). -/
def gc (μ : Fin 6) (o : ZMod 2) (k : ℕ) : ZMod 4 :=
  if o = 0 then (match μ.val with | 0 => 1 | 1 => 1 | 2 => 0 | 5 => ((1 - k % 2 : ℕ) : ZMod 4) | _ => ((k % 2 : ℕ) : ZMod 4))
  else (match μ.val with | 0 => 0 | 1 => 0 | 2 => 1 | 5 => ((k % 2 : ℕ) : ZMod 4) | _ => ((1 - k % 2 : ℕ) : ZMod 4))

theorem coef_ok : ∀ (o : O3) (h : Fin 2) (p : Fin 4), ∀ k < 7, ∀ o0 o1 : ZMod 2,
    ipZ (cst o h p 0 (k : ℕ) o0 o1 + gc (f0 o p) o0 k + gc (f1 o p) o1 k) + ipZ (cst o h p 1 (k : ℕ) o0 o1 + gc (f0 o p) o0 k + gc (f1 o p) o1 k) =
      if o0 = 0 ∧ o1 = 0 then uz (kp (oi o) k) (cu (oi o) p.val k) else if o0 = 1 ∧ o1 = 1 then uz (kp (oi o) k) (cd (oi o) p.val k) else (0, 0) := by decide +kernel

/-- An entry `±1` and the exponent it stands for. -/
def sgOk (x : ℤ) (a b : ZMod 4) : Bool := (decide (x = 1) && decide (a = b)) || (decide (x = -1) && decide (a = b + 2))
theorem sgOk_ip {x : ℤ} {a b : ZMod 4} (h : sgOk x a b = true) : ip a = (x : ℂ) * ip b := by
  unfold sgOk at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · push_cast; ring
  · rw [ip_add, ip_two]; push_cast; ring
def tb2 (w : Bool) : ℕ := bif w then 1 else 0
/-- One column of a table: the entry of the image state, and zeros elsewhere. -/
def colB (M : Mat) (N k' q : ℕ) (t : B2) (U g : ZMod 4) : Bool :=
  (Nat.ble (Nat.succ (ix k' t)) (nn k') && Nat.ble (Nat.succ (ix k' t)) N) && (decide (stt k' (ix k' t) = t) && (sgOk (ent M (ix k' t) q) U g && (List.range N).all fun r => Nat.beq r (ix k' t) || decide (ent M r q = 0)))
def zerB (M : Mat) (N q : ℕ) : Bool := (List.range N).all fun r => decide (ent M r q = 0)
theorem colB_get {M : Mat} {N k' q : ℕ} {t : B2} {U g : ZMod 4} (h : colB M N k' q t U g = true) :
    (ix k' t < nn k' ∧ ix k' t < N ∧ stt k' (ix k' t) = t) ∧ sgOk (ent M (ix k' t) q) U g = true ∧ ∀ r < N, r ≠ ix k' t → ent M r q = 0 := by
  unfold colB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, h.2.1⟩, h.2.2.1, fun r hr n => ?_⟩
  have := List.all_eq_true.mp h.2.2.2 r (List.mem_range.mpr hr)
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  exact this.resolve_left fun e => n (Nat.eq_of_beq_eq_true e)
theorem zerB_get {M : Mat} {N q : ℕ} (h : zerB M N q = true) : ∀ r < N, ent M r q = 0 := fun r hr => of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))
def gx (w : Bool) (t : B2) : ZMod 4 := c4 (ch t) + bif w then dbl (ch t) else 0
def upB (w : Bool) (μ : Fin 6) (k q : ℕ) : Bool := bif decide (oc μ (stt k q) = 0) then colB (aU (tb2 w) μ.val k).M (np k) (k + 1) q (fm μ (stt k q)) (Uf μ (stt k q)) (gc μ 0 k + gx w (fm μ (stt k q))) else zerB (aU (tb2 w) μ.val k).M (np k) q
def dnB (w : Bool) (μ : Fin 6) (k q : ℕ) : Bool := bif decide (oc μ (stt (k + 1) q) = 1) then colB (aD (tb2 w) μ.val k).M (np k) k q (fm μ (stt (k + 1) q)) (Uf μ (stt (k + 1) q)) (gc μ 1 (k + 1) + gx w (fm μ (stt (k + 1) q))) else zerB (aD (tb2 w) μ.val k).M (np k) q
theorem upB_ok : ∀ (w : Bool) (μ : Fin 6), ∀ k < 6, ∀ q < nn k, upB w μ k q = true := by decide +kernel
theorem dnB_ok : ∀ (w : Bool) (μ : Fin 6), ∀ k < 6, ∀ q < nn (k + 1), dnB w μ k q = true := by decide +kernel
theorem up_ok (w : Bool) (μ : Fin 6) (k : ℕ) (hk : k < 6) (q : ℕ) (hq : q < nn k) : (oc μ (stt k q) = 0 →
      (ix (k + 1) (fm μ (stt k q)) < nn (k + 1) ∧ ix (k + 1) (fm μ (stt k q)) < np k ∧ stt (k + 1) (ix (k + 1) (fm μ (stt k q))) = fm μ (stt k q)) ∧
      sgOk (ent (aU (tb2 w) μ.val k).M (ix (k + 1) (fm μ (stt k q))) q) (Uf μ (stt k q)) (gc μ 0 k + gx w (fm μ (stt k q))) = true ∧
      ∀ r < np k, r ≠ ix (k + 1) (fm μ (stt k q)) → ent (aU (tb2 w) μ.val k).M r q = 0) ∧
    (oc μ (stt k q) = 1 → ∀ r < np k, ent (aU (tb2 w) μ.val k).M r q = 0) := by
  have h := upB_ok w μ k hk q hq
  unfold upB at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [decide_eq_true e] at h; exact colB_get h
  · rw [decide_eq_false (by rw [e]; decide)] at h; exact zerB_get h
theorem dn_ok (w : Bool) (μ : Fin 6) (k : ℕ) (hk : k < 6) (q : ℕ) (hq : q < nn (k + 1)) : (oc μ (stt (k + 1) q) = 1 →
      (ix k (fm μ (stt (k + 1) q)) < nn k ∧ ix k (fm μ (stt (k + 1) q)) < np k ∧ stt k (ix k (fm μ (stt (k + 1) q))) = fm μ (stt (k + 1) q)) ∧
      sgOk (ent (aD (tb2 w) μ.val k).M (ix k (fm μ (stt (k + 1) q))) q) (Uf μ (stt (k + 1) q)) (gc μ 1 (k + 1) + gx w (fm μ (stt (k + 1) q))) = true ∧
      ∀ r < np k, r ≠ ix k (fm μ (stt (k + 1) q)) → ent (aD (tb2 w) μ.val k).M r q = 0) ∧
    (oc μ (stt (k + 1) q) = 0 → ∀ r < np k, ent (aD (tb2 w) μ.val k).M r q = 0) := by
  have h := dnB_ok w μ k hk q hq
  unfold dnB at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [decide_eq_true e] at h; exact colB_get h
  · rw [decide_eq_false (by rw [e]; decide)] at h; exact zerB_get h
theorem ends_ok : ∀ μ : Fin 6, oc μ (stt 0 0) = 0 ∧ oc μ (stt 6 0) = 1 := by decide +kernel
theorem pt_stt : ∀ k < 7, ∀ q < nn k, pt (stt k q) = (k : ℕ) := by decide +kernel
theorem z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-! ### Phases -/
/-- Sign and phase of a pair of changed blocks. -/
def sg2 (x y : ZMod 2) : ℤ := if x = 1 ∧ y = 1 then -1 else 1
def ff (κ : Bool) (x y : ZMod 2) : ZMod 4 := if (bif κ then 1 else 0 : ZMod 2) + x + y = 0 then 0 else 1
theorem phase_ok : ∀ (κ : Bool) (x y : ZMod 2), bz4 κ + (c4 x + bif κ then dbl x else 0) + (c4 y + bif κ then dbl y else 0) = ff κ x y + if x = 1 ∧ y = 1 then 2 else 0 := by decide
theorem uc_ip (κ : Bool) : uc κ = ip (bz4 κ) := by cases κ <;> unfold uc bz4 <;> dsimp only [cond] <;> [exact ip_zero.symm; exact ip_one.symm]
theorem phase_ip (κ : Bool) (x y : ZMod 2) :
    uc κ * ip (c4 x + bif κ then dbl x else 0) * ip (c4 y + bif κ then dbl y else 0) = (sg2 x y : ℂ) * ip (ff κ x y) := by
  rw [uc_ip, ← ip_add, ← ip_add, phase_ok, ip_add]; unfold sg2
  split_ifs
  · rw [ip_two]; push_cast; ring
  · rw [ip_zero]; push_cast; ring

section Gen
variable {A : Type*} [AddCommGroup A] [Module ℂ A]
theorem pick (N : ℕ) (f : ℕ → ℤ) (g : ℕ → A) {r : ℕ} (hr : r < N) (h : ∀ r' < N, r' ≠ r → f r' = 0) : ∑ r' ∈ range N, (f r' : ℂ) • g r' = (f r : ℂ) • g r :=
  sum_eq_single r (fun r' h1 h2 => by rw [h r' (mem_range.mp h1) h2, Int.cast_zero, zero_smul]) fun k => absurd (mem_range.mpr hr) k
theorem pick0 (N : ℕ) (f : ℕ → ℤ) (g : ℕ → A) (h : ∀ r < N, f r = 0) : ∑ r ∈ range N, (f r : ℂ) • g r = 0 :=
  sum_eq_zero fun r h1 => by rw [h r (mem_range.mp h1), Int.cast_zero, zero_smul]

/-- The sum over the images of two digits. -/
def dbS (N : ℕ) (M0 M1 : Mat) (q0 q1 : ℕ) (H : ℕ → ℕ → A) : A := ∑ r0 ∈ range N, (ent M0 r0 q0 : ℂ) • ∑ r1 ∈ range N, (ent M1 r1 q1 : ℂ) • H r0 r1

variable (E : (Fin 4 → B2) → A)
/-- Image states with their sign and phase. -/
def HU (h : Fin 2) (k : ℕ) (κ : Bool) (τ : Fin 4 → B2) (r0 r1 : ℕ) : A :=
  ((sg2 (ch (stt k r0)) (ch (stt k r1)) : ℂ) * ip (ff κ (ch (stt k r0)) (ch (stt k r1)))) • E (Function.update (Function.update τ (b0 h) (stt k r0)) (b1 h) (stt k r1))

theorem two_prod {κ : Bool} {x y : ZMod 2} {e0 e1 c : ℤ} {U0 U1 g0 g1 : ZMod 4} {z : ℂ}
    (h0 : ip U0 = (e0 : ℂ) * ip (g0 + (c4 x + bif κ then dbl x else 0))) (h1 : ip U1 = (e1 : ℂ) * ip (g1 + (c4 y + bif κ then dbl y else 0)))
    (hz : ip g0 * ip g1 * z = 2 * uc κ * c) : ip U0 * ip U1 * z = 2 * (c : ℂ) * ((e0 : ℂ) * ((e1 : ℂ) * ((sg2 x y : ℂ) * ip (ff κ x y)))) := by
  rw [h0, h1, ip_add g0, ip_add g1, ← phase_ip]
  linear_combination ((e0 : ℂ) * ip (c4 x + bif κ then dbl x else 0) * ((e1 : ℂ) * ip (c4 y + bif κ then dbl y else 0))) * hz

theorem coef_ip (o : O3) (h : Fin 2) (p : Fin 4) {k : ℕ} (hk : k < 7) (o0 o1 : ZMod 2) :
    ip (gc (f0 o p) o0 k) * ip (gc (f1 o p) o1 k) * ∑ r, ip (cst o h p r (k : ℕ) o0 o1) =
      if o0 = 0 ∧ o1 = 0 then 2 * uc (kp (oi o) k) * (cu (oi o) p.val k : ℂ) else if o0 = 1 ∧ o1 = 1 then 2 * uc (kp (oi o) k) * (cd (oi o) p.val k : ℂ) else 0 := by
  have c := congrArg cz (coef_ok o h p k hk o0 o1)
  rw [cz_add, cz_ip, cz_ip, ip_add, ip_add, ip_add, ip_add] at c
  rw [Fin.sum_univ_two]
  refine Eq.trans ?_ (c.trans ?_)
  · ring
  · split_ifs
    · exact cz_uz _ _
    · exact cz_uz _ _
    · exact cz_zero

/-- **Column in digits.** The four blocks have `K` particles; `q` are the numbers of their states. -/
theorem col_part (o : O3) (h : Fin 2) (p : Fin 4) {K : ℕ} (hK : K < 7) (q : Fin 4 → ℕ) (hq : ∀ b, q b < nn K) :
    (∑ r, ip (Uf (f0 o p) (stt K (q (b0 h))) + Uf (f1 o p) (stt K (q (b1 h))) + cst o h p r (K : ℕ) (oc (f0 o p) (stt K (q (b0 h)))) (oc (f1 o p) (stt K (q (b1 h)))))) • E (fl o h p fun b => stt K (q b)) =
      (if K < 6 then (2 * (cu (oi o) p.val K : ℂ)) • dbS (np K) (aU (tb2 (kp (oi o) K)) (f0 o p).val K).M (aU (tb2 (kp (oi o) K)) (f1 o p).val K).M (q (b0 h)) (q (b1 h)) (HU E h (K + 1) (kp (oi o) K) fun b => stt K (q b)) else 0) +
      (if 0 < K then (2 * (cd (oi o) p.val K : ℂ)) • dbS (np (K - 1)) (aD (tb2 (kp (oi o) K)) (f0 o p).val (K - 1)).M (aD (tb2 (kp (oi o) K)) (f1 o p).val (K - 1)).M (q (b0 h)) (q (b1 h)) (HU E h (K - 1) (kp (oi o) K) fun b => stt K (q b)) else 0) := by
  have c := coef_ip o h p hK (oc (f0 o p) (stt K (q (b0 h)))) (oc (f1 o p) (stt K (q (b1 h))))
  simp only [ip_add, ← mul_sum]
  have h0 := hq (b0 h)
  have h1 := hq (b1 h)
  have fle : fl o h p (fun b => stt K (q b)) = Function.update (Function.update (fun b => stt K (q b)) (b0 h) (fm (f0 o p) (stt K (q (b0 h))))) (b1 h) (fm (f1 o p) (stt K (q (b1 h)))) := rfl
  rw [fle]
  generalize q (b0 h) = q0 at *
  generalize q (b1 h) = q1 at *
  generalize (fun b => stt K (q b)) = τ
  generalize f0 o p = μ0 at *
  generalize f1 o p = μ1 at *
  generalize kp (oi o) K = κ at *
  -- the two parts
  have U0 : K < 6 → oc μ0 (stt K q0) = 1 ∨ oc μ1 (stt K q1) = 1 → ∀ H : ℕ → ℕ → A, dbS (np K) (aU (tb2 κ) μ0.val K).M (aU (tb2 κ) μ1.val K).M q0 q1 H = 0 := fun k6 e H => by
    unfold dbS
    rcases e with e | e
    · exact pick0 _ _ _ fun r hr => (up_ok κ μ0 K k6 q0 h0).2 e r hr
    · refine sum_eq_zero fun r0 _ => ?_
      rw [pick0 _ _ _ fun r hr => (up_ok κ μ1 K k6 q1 h1).2 e r hr, smul_zero]
  have D0 : 0 < K → oc μ0 (stt K q0) = 0 ∨ oc μ1 (stt K q1) = 0 → ∀ H : ℕ → ℕ → A, dbS (np (K - 1)) (aD (tb2 κ) μ0.val (K - 1)).M (aD (tb2 κ) μ1.val (K - 1)).M q0 q1 H = 0 := fun k0 e H => by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    unfold dbS
    rcases e with e | e
    · exact pick0 _ _ _ fun r hr => (dn_ok κ μ0 k (by omega) q0 h0).2 e r hr
    · refine sum_eq_zero fun r0 _ => ?_
      rw [pick0 _ _ _ fun r hr => (dn_ok κ μ1 k (by omega) q1 h1).2 e r hr, smul_zero]
  have t01 : ¬ (1 : ZMod 2) = 0 := by decide
  have t10 : ¬ (0 : ZMod 2) = 1 := by decide
  rcases z2_cases (oc μ0 (stt K q0)) with e0 | e0 <;> rcases z2_cases (oc μ1 (stt K q1)) with e1 | e1 <;> rw [e0, e1] at c ⊢
  · -- creation
    have k6 : K < 6 := by
      by_contra n
      have : K = 6 := by omega
      subst this
      have : q0 = 0 := by change q0 < 1 at h0; omega
      subst this; rw [(ends_ok μ0).2] at e0; exact t01 e0
    rw [ite_eq_left ⟨rfl, rfl⟩] at c
    rw [ite_eq_left k6]
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := (up_ok κ μ0 K k6 q0 h0).1 e0
    obtain ⟨⟨b1', b2, b3'⟩, b4, b5⟩ := (up_ok κ μ1 K k6 q1 h1).1 e1
    have z : (if 0 < K then (2 * (cd (oi o) p.val K : ℂ)) • dbS (np (K - 1)) (aD (tb2 κ) μ0.val (K - 1)).M (aD (tb2 κ) μ1.val (K - 1)).M q0 q1 (HU E h (K - 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k0
      · rw [D0 k0 (Or.inl e0), smul_zero]
      · rfl
    rw [z, add_zero]; unfold dbS
    rw [pick _ _ _ a2 a5, pick _ _ _ b2 b5]; unfold HU
    rw [a3, b3', smul_smul, smul_smul, smul_smul, two_prod (sgOk_ip a4) (sgOk_ip b4) c]
    congr 1; ring
  · rw [ite_eq_right fun h => t01 h.2, ite_eq_right fun h => t10 h.1] at c
    have z1 : (if K < 6 then (2 * (cu (oi o) p.val K : ℂ)) • dbS (np K) (aU (tb2 κ) μ0.val K).M (aU (tb2 κ) μ1.val K).M q0 q1 (HU E h (K + 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k6
      · rw [U0 k6 (Or.inr e1), smul_zero]
      · rfl
    have z2 : (if 0 < K then (2 * (cd (oi o) p.val K : ℂ)) • dbS (np (K - 1)) (aD (tb2 κ) μ0.val (K - 1)).M (aD (tb2 κ) μ1.val (K - 1)).M q0 q1 (HU E h (K - 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k0
      · rw [D0 k0 (Or.inl e0), smul_zero]
      · rfl
    have n (z : ZMod 4) : ip z ≠ 0 := fun e => by have := ip_norm z; rw [e, norm_zero] at this; exact zero_ne_one this
    rw [z1, z2, (mul_eq_zero.mp c).resolve_left (mul_ne_zero (n _) (n _)), mul_zero, zero_smul, add_zero]
  · rw [ite_eq_right fun h => t01 h.1, ite_eq_right fun h => t10 h.2] at c
    have z1 : (if K < 6 then (2 * (cu (oi o) p.val K : ℂ)) • dbS (np K) (aU (tb2 κ) μ0.val K).M (aU (tb2 κ) μ1.val K).M q0 q1 (HU E h (K + 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k6
      · rw [U0 k6 (Or.inl e0), smul_zero]
      · rfl
    have z2 : (if 0 < K then (2 * (cd (oi o) p.val K : ℂ)) • dbS (np (K - 1)) (aD (tb2 κ) μ0.val (K - 1)).M (aD (tb2 κ) μ1.val (K - 1)).M q0 q1 (HU E h (K - 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k0
      · rw [D0 k0 (Or.inr e1), smul_zero]
      · rfl
    have n (z : ZMod 4) : ip z ≠ 0 := fun e => by have := ip_norm z; rw [e, norm_zero] at this; exact zero_ne_one this
    rw [z1, z2, (mul_eq_zero.mp c).resolve_left (mul_ne_zero (n _) (n _)), mul_zero, zero_smul, add_zero]
  · -- annihilation
    have k0 : 0 < K := by
      by_contra n
      have : K = 0 := by omega
      subst this
      have : q0 = 0 := by change q0 < 1 at h0; omega
      subst this; rw [(ends_ok μ0).1] at e0; exact t10 e0
    rw [ite_eq_right fun h => t01 h.1, ite_eq_left ⟨rfl, rfl⟩] at c
    rw [ite_eq_left k0]
    have z : (if K < 6 then (2 * (cu (oi o) p.val K : ℂ)) • dbS (np K) (aU (tb2 κ) μ0.val K).M (aU (tb2 κ) μ1.val K).M q0 q1 (HU E h (K + 1) κ τ) else 0 : A) = 0 := by
      split_ifs with k6
      · rw [U0 k6 (Or.inl e0), smul_zero]
      · rfl
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel] at *
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := (dn_ok κ μ0 k (by omega) q0 h0).1 e0
    obtain ⟨⟨b1', b2, b3'⟩, b4, b5⟩ := (dn_ok κ μ1 k (by omega) q1 h1).1 e1
    rw [z, zero_add]; unfold dbS
    rw [pick _ _ _ a2 a5, pick _ _ _ b2 b5]; unfold HU
    rw [a3, b3', smul_smul, smul_smul, smul_smul, two_prod (sgOk_ip a4) (sgOk_ip b4) c]
    congr 1; ring

/-! ### All digits -/
/-- Two levels at once. -/
theorem pair_lv {N : ℕ} (hN : 0 < N) {M0 M1 : Mat} (l0 : M0.length = N) (l1 : M1.length = N) (q0 : ∀ row ∈ M0, ∀ q ∈ row, q.1 < N) (q1 : ∀ row ∈ M1, ∀ q ∈ row, q.1 < N)
    {c d : Fin 4} (n : c ≠ d) (H : (Fin 4 → ℕ) → A) (v : ℕ → ℤ) :
    ∑ j ∈ range (DD N), (v j : ℂ) • dbS N M0 M1 (dgt N c j) (dgt N d j) (fun r0 r1 => H (Function.update (Function.update (fun b => dgt N b j) c r0) d r1)) =
      ∑ j ∈ range (DD N), (lv M0 N (sB N c) (lv M1 N (sB N d) v) j : ℂ) • H fun b => dgt N b j := by
  have ex' (b : Fin 4) : ∃ g, DD N = sB N b * N * g := by
    have := lvs_ok hN l0 q0
    unfold FCP.BlockArrays.lvs at this
    fin_cases b
    · exact (this _ List.mem_cons_self).2.1
    · exact (this _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
    · exact (this _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2.1
    · exact (this _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2.1
  have st (b : Fin 4) {M : Mat} (l : M.length = N) (q : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) (e : ℕ → A) (v : ℕ → ℤ) :
      ∑ j ∈ range (DD N), (v j : ℂ) • ∑ r ∈ range N, (ent M r (dgt N b j) : ℂ) • e (j - dgt N b j * sB N b + r * sB N b) = ∑ j ∈ range (DD N), (lv M N (sB N b) v j : ℂ) • e j := by
    obtain ⟨g, hg⟩ := ex' b
    have := level_sum (h := g) hN (sB_pos hN b) l q e v
    rw [← hg] at this; exact this
  rw [← st c l0 q0 (fun j => H fun b => dgt N b j), ← st d l1 q1 fun j => ∑ r ∈ range N, (ent M0 r (dgt N c j) : ℂ) • H fun b => dgt N b (j - dgt N c j * sB N c + r * sB N c)]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have hj := mem_range.mp hj
  unfold dbS
  simp only [smul_sum]; rw [sum_comm]
  refine sum_congr rfl fun r1 h1 => sum_congr rfl fun r0 h0 => ?_
  have h1 := mem_range.mp h1
  have h0 := mem_range.mp h0
  have hd (j : ℕ) (hj : j < DD N) (b : Fin 4) (r : ℕ) (hr : r < N) : (fun b' => dgt N b' (j - dgt N b j * sB N b + r * sB N b)) = Function.update (fun b' => dgt N b' j) b r := by
    funext b'; rw [dgt_set hN hj hr]
    by_cases e : b' = b
    · subst e; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right e, Function.update_of_ne e]
  have lt : j - dgt N d j * sB N d + r1 * sB N d < DD N := by
    have a := enc_all hN hj
    have b := FCP.BlockArrays.enc_upd (N := N) (fun b => dgt N b j) d r1
    rw [← a] at b; rw [b]
    have u : ∀ b', Function.update (fun b => dgt N b j) d r1 b' < N := fun b' => by
      by_cases e : b' = d
      · subst e; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne e]; exact dgt_lt hN _ _
    have x0 := u 0; have x1 := u 1; have x2 := u 2; have x3 := u 3
    generalize Function.update (fun b => dgt N b j) d r1 = w at *
    unfold enc DD
    calc _ < w 0 * (1 * N * N * N) + w 1 * (1 * N * N) + w 2 * (1 * N) + N := by omega
      _ ≤ w 0 * (1 * N * N * N) + w 1 * (1 * N * N) + N * N := by nlinarith
      _ ≤ w 0 * (1 * N * N * N) + N * N * N := by nlinarith [Nat.mul_le_mul_right (N * N) (Nat.succ_le_of_lt x1)]
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (N * N * N) (Nat.succ_le_of_lt x0)]
  rw [hd _ lt c r0 h0, hd j hj d r1 h1, dgt_set hN hj h1, ite_eq_right n, Function.update_comm n, smul_smul, smul_smul, mul_comm]

/-- The array in the base `N`; zero where a digit is not below `n`. -/
def pdv (n N : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ := if ∀ b, dgt N b j < n then v (enc n fun b => dgt N b j) else 0
theorem enc_lt {n : ℕ} {q : Fin 4 → ℕ} (hq : ∀ b, q b < n) : enc n q < DD n := by
  have x0 := hq 0; have x1 := hq 1; have x2 := hq 2; have x3 := hq 3
  unfold enc DD
  calc _ < q 0 * (1 * n * n * n) + q 1 * (1 * n * n) + q 2 * (1 * n) + n := by omega
    _ ≤ q 0 * (1 * n * n * n) + q 1 * (1 * n * n) + n * n := by nlinarith
    _ ≤ q 0 * (1 * n * n * n) + n * n * n := by nlinarith [Nat.mul_le_mul_right (n * n) (Nat.succ_le_of_lt x1)]
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (n * n * n) (Nat.succ_le_of_lt x0)]
theorem pad_sum {n N : ℕ} (hn : 0 < n) (h : n ≤ N) (v : ℕ → ℤ) (G : (Fin 4 → ℕ) → A) :
    ∑ j ∈ range (DD n), (v j : ℂ) • G (fun b => dgt n b j) = ∑ j ∈ range (DD N), (pdv n N v j : ℂ) • G fun b => dgt N b j := by
  have hN := hn.trans_le h
  refine sum_bij_ne_zero (fun j _ _ => enc N fun b => dgt n b j) (fun j hj _ => ?_) (fun j hj _ i hi _ e => ?_) (fun j hj z => ?_) fun j hj _ => ?_
  · exact mem_range.mpr (enc_lt fun b => (dgt_lt hn b j).trans_le h)
  · rw [enc_all hn (mem_range.mp hj), enc_all hn (mem_range.mp hi)]
    refine congrArg _ (funext fun b => ?_)
    have := congrArg (dgt N b) e
    rwa [enc_dig fun b => (dgt_lt hn b _).trans_le h, enc_dig fun b => (dgt_lt hn b _).trans_le h] at this
  · have hj := mem_range.mp hj
    have k : ∀ b, dgt N b j < n := by
      by_contra k; apply z; unfold pdv; rw [ite_eq_right k, Int.cast_zero, zero_smul]
    refine ⟨enc n fun b => dgt N b j, mem_range.mpr (enc_lt k), ?_, ?_⟩
    · intro e; apply z; unfold pdv; rw [ite_eq_left k]
      have : (fun b => dgt n b (enc n fun b => dgt N b j)) = fun b => dgt N b j := funext fun b => enc_dig k b
      rw [this] at e; exact e
    · have : (fun b => dgt n b (enc n fun b => dgt N b j)) = fun b => dgt N b j := funext fun b => enc_dig k b
      rw [this]; exact (enc_all hN hj).symm
  · have k : ∀ b, dgt N b (enc N fun b => dgt n b j) = dgt n b j := fun b => enc_dig (fun b => (dgt_lt hn b j).trans_le h) b
    have e : (fun b => dgt N b (enc N fun b => dgt n b j)) = fun b => dgt n b j := funext k
    unfold pdv; rw [ite_eq_left fun b => by rw [k]; exact dgt_lt hn b j, e, ← enc_all hn (mem_range.mp hj)]
end Gen

#print axioms coef_ok
#print axioms col_part
#print axioms pair_lv
#print axioms pad_sum
end
end FCP.TwoCol
