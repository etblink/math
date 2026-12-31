import BlockOps
import SeedCompare
import PointPowers

/-! LOCAL CANDIDATE, not qualified. From the sector tensors of the seed to seven arrays.

`cross`: the inner product of a sector tensor with an array, by one lookup per leaf; the position of a leaf is a fixed base
plus one stride per active triangle. `seed_arrays`: if arrays `x k` have total squared length 8072064 and total inner product
8072064 with the sectors, the seed is `EV 1 x` up to the factor `1/√8072064`. Nothing is evaluated here. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open OAI.BFSSQuantum FCP.BlockColumns FCP.DigitArrays FCP.TensorTree
open FCP.TriangleGauge (Cfg ew)
open FCP.TreeRecords (ew' vec vecG)
open Finset

/-! ### Positions -/
/-- Label of a state among those with the same occupation. -/
def rks (t : Fin 8) : ℕ := ([0, 0, 1, 2, 2, 1, 0, 0] : List ℕ).getD t.val 0
def ch (o : ℕ) : ℕ := ([1, 3, 3, 1] : List ℕ).getD o 0
/-- First state with given occupations. -/
def bas (o o' : ℕ) : ℕ := (([[0, 0, 0, 0], [3, 3, 1, 0], [12, 10, 3, 0], [19, 12, 3, 0]] : List (List ℕ)).getD o []).getD o' 0
def num (t t' : Fin 8) : ℕ := bas (oc t) (oc t') + rks t * ch (oc t') + rks t'
theorem num_ok : ∀ t t' : Fin 8, num t t' < nn (oc t + oc t') ∧ stt (oc t + oc t') (num t t') = (t, t') := by decide +kernel
theorem rks_st : ∀ (s : Bool) (q : Fin 3), rks (st s q) = q.val := by decide

/-- Stride of a triangle, for a fixed occupation pattern. -/
def sd (N : ℕ) (o : Fin 8 → ℕ) (j : Fin 8) : ℕ := if j.val % 2 = 0 then ch (o (bl (blk j) 1)) * sB N (blk j) else sB N (blk j)
def base (N : ℕ) (o : Fin 8 → ℕ) : ℕ := enc N fun b => bas (o (bl b 0)) (o (bl b 1))

theorem pos_eq (N : ℕ) (o : Fin 8 → ℕ) (z : Cfg) (h : ∀ j, oc (z j) = o j) :
    enc N (fun b => num (z (bl b 0)) (z (bl b 1))) = base N o + ∑ j, rks (z j) * sd N o j := by
  have e0 (b : Fin 4) : sd N o (bl b 0) = ch (o (bl b 1)) * sB N b := by unfold sd; rw [ite_eq_left (by revert b; decide), bl_blk]
  have e1 (b : Fin 4) : sd N o (bl b 1) = sB N b := by unfold sd; rw [ite_eq_right (by revert b; decide), bl_blk]
  have r : ∑ j, rks (z j) * sd N o j = ∑ b, (rks (z (bl b 0)) * sd N o (bl b 0) + rks (z (bl b 1)) * sd N o (bl b 1)) := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp only [add_assoc]; rfl
  rw [r]; simp only [e0, e1]
  unfold base enc num
  simp only [h]
  rw [Fin.sum_univ_four]
  change _ = _ + ((_ * (_ * (1 * N * N * N)) + _ * (1 * N * N * N)) + (_ * (_ * (1 * N * N)) + _ * (1 * N * N)) + (_ * (_ * (1 * N)) + _ * (1 * N)) + (_ * (_ * 1) + _ * 1))
  ring

/-- A configuration with `k` particles in every block. -/
theorem cf_pos {k : ℕ} (hk : k < 7) (z : Cfg) (h : ∀ b, oc (z (bl b 0)) + oc (z (bl b 1)) = k) :
    cf k (enc (nn k) fun b => num (z (bl b 0)) (z (bl b 1))) = z := by
  have q (b : Fin 4) := num_ok (z (bl b 0)) (z (bl b 1))
  simp only [h] at q
  funext t
  unfold cf
  rw [enc_dig fun b => (q b).1, (q _).2]
  rcases bl_cases (blk t) t rfl with e | e
  · have := (pr_bl (blk t) (z (bl (blk t) 0), z (bl (blk t) 1))).1
    rwa [← e] at this ⊢
  · have := (pr_bl (blk t) (z (bl (blk t) 0), z (bl (blk t) 1))).2
    rwa [← e] at this ⊢
theorem enc_lt {N : ℕ} {q : Fin 4 → ℕ} (hq : ∀ b, q b < N) : enc N q < DD N := by
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
  have a : enc N q = N * (N * (N * q 0 + q 1) + q 2) + q 3 := by unfold enc; ring
  have b1 : N * q 0 + q 1 + 1 ≤ N * N := by nlinarith
  have b2 : N * (N * q 0 + q 1) + q 2 + 1 ≤ N * (N * N) := by nlinarith
  have b3 : N * (N * (N * q 0 + q 1) + q 2) + q 3 + 1 ≤ N * (N * (N * N)) := by nlinarith
  rw [a]; unfold DD; calc _ < N * (N * (N * N)) := b3
    _ = _ := by ring

/-! ### One lookup per leaf -/
def cr (f : ℕ → ℤ) : List ℕ → ℕ → T → ℤ
  | [], p, .l v => Int.mul v (f p)
  | d :: ds, p, .n a b c => Int.add (cr f ds p a) (Int.add (cr f ds (Nat.add p d) b) (cr f ds (Nat.add p (Nat.mul 2 d)) c))
  | _, _, _ => 0
theorem cr_z (f : ℕ → ℤ) (ds : List ℕ) (p : ℕ) : cr f ds p .z = 0 := by cases ds <;> rfl

theorem occ_nil (z : Cfg) : occ [] z = z := rfl

theorem cross {k : ℕ} (hk : k < 7) (o : Fin 8 → ℕ) (ho : ∀ b, o (bl b 0) + o (bl b 1) = k) (f : ℕ → ℤ) :
    ∀ (as : Act) (z : Cfg) (t : T), (as.map Prod.fst).Nodup → (∀ j ∈ as.map Prod.fst, z j = 0) → (∀ j, oc (occ as z j) = o j) →
      ∑ i ∈ range (DD (nn k)), den as z t (cf k i) * f i = cr f (as.map fun a => sd (nn k) o a.1) (base (nn k) o + ∑ j, rks (z j) * sd (nn k) o j) t
  | as, z, .z, _, _, _ => by rw [cr_z]; exact sum_eq_zero fun i _ => by rw [den_z, zero_mul]
  | [], z, .n _ _ _, _, _, _ => sum_eq_zero fun i _ => zero_mul _
  | _ :: _, z, .l _, _, _, _ => sum_eq_zero fun i _ => zero_mul _
  | [], z, .l v, _, _, h => by
    have h : ∀ j, oc (z j) = o j := h
    have hb : ∀ b, oc (z (bl b 0)) + oc (z (bl b 1)) = k := fun b => by rw [h, h, ho]
    have q (b : Fin 4) := (num_ok (z (bl b 0)) (z (bl b 1))).1
    simp only [hb] at q
    have e := cf_pos hk z hb
    have l := enc_lt q
    rw [pos_eq _ o z h] at e l
    generalize base (nn k) o + ∑ j, rks (z j) * sd (nn k) o j = p at *
    change ∑ i ∈ range (DD (nn k)), (if cf k i = z then v else 0) * f i = v * f p
    rw [sum_eq_single p]
    · rw [ite_eq_left e]
    · intro i hi n
      rw [ite_eq_right fun c => n (cf_inj hk hk (mem_range.mp hi) l (c.trans e.symm)).2, zero_mul]
    · exact fun n => absurd (mem_range.mpr l) n
  | (j, s) :: as, z, .n a b c, hn, hz, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have zj := hz j List.mem_cons_self
    have zs (q) : ∀ i ∈ as.map Prod.fst, Function.update z j (st s q) i = 0 := fun i hi => by
      rw [Function.update_of_ne (fun e => hn.1 (by rw [← e]; exact hi))]; exact hz i (List.mem_cons_of_mem _ hi)
    have oq (q : Fin 3) : ∀ i, oc (occ as (Function.update z j (st s q)) i) = o i := fun i => by
      rw [← h i]
      refine occ_congr as _ _ (fun i => ?_) i
      by_cases e : i = j
      · subst e; rw [Function.update_self, Function.update_self]; exact oc_st s q
      · rw [Function.update_of_ne e, Function.update_of_ne e]
    have pq (q : Fin 3) : ∑ i, rks (Function.update z j (st s q) i) * sd (nn k) o i = ∑ i, rks (z i) * sd (nn k) o i + q.val * sd (nn k) o j := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => rks (z i) * sd (nn k) o i) (mem_univ j), Function.update_self, rks_st, zj]
      have : ∑ i ∈ univ.erase j, rks (Function.update z j (st s q) i) * sd (nn k) o i = ∑ i ∈ univ.erase j, rks (z i) * sd (nn k) o i :=
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
      rw [this, show rks 0 = 0 from rfl]; ring
    have r0 := cross hk o ho f as _ a hn.2 (zs 0) (oq 0)
    have r1 := cross hk o ho f as _ b hn.2 (zs 1) (oq 1)
    have r2 := cross hk o ho f as _ c hn.2 (zs 2) (oq 2)
    rw [pq, ← add_assoc] at r0 r1 r2
    have d : ∀ w, den ((j, s) :: as) z (.n a b c) w = den as (Function.update z j (st s 0)) a w + den as (Function.update z j (st s 1)) b w + den as (Function.update z j (st s 2)) c w := fun _ => rfl
    simp only [d, add_mul, sum_add_distrib]
    rw [r0, r1, r2]
    change _ = cr f _ _ a + (cr f _ (_ + _) b + cr f _ (_ + 2 * _) c)
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl, zero_mul, add_zero, one_mul, add_assoc]

/-! ### The seed -/
section Gen
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
/-- A function on configurations that agrees with arrays, by squares. -/
theorem gen_seed (F : Cfg → ℤ) (x : ℕ → ℕ → ℤ) (n : ℤ) (hF : ∑ z, F z * F z = n)
    (hx : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), x k j * x k j = n) (hc : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), F (cf k j) * x k j = n) (E : Cfg → A) :
    vecG E F = exV (fun k j => E (cf k j)) (fun _ => 1) x := by
  let I : Finset (Σ _ : ℕ, ℕ) := (range 7).sigma fun k => range (DD (nn k))
  let c : (Σ _ : ℕ, ℕ) → Cfg := fun p => cf p.1 p.2
  have hi : Set.InjOn c I := fun p hp q hq e => by
    have hp := mem_sigma.mp hp; have hq := mem_sigma.mp hq
    obtain ⟨a, b⟩ := cf_inj (mem_range.mp hp.1) (mem_range.mp hq.1) (mem_range.mp hp.2) (mem_range.mp hq.2) e
    exact Sigma.ext a (heq_of_eq b)
  have s (g : ℕ → ℕ → ℤ) : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), g k j = ∑ p ∈ I, g p.1 p.2 := sum_sigma' _ _ _
  have s' (g : ℕ → ℕ → A) : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), g k j = ∑ p ∈ I, g p.1 p.2 := sum_sigma' _ _ _
  rw [s] at hx hc
  have hs : ∑ z ∈ I.image c, F z * F z = ∑ p ∈ I, F (c p) * F (c p) := sum_image hi
  have le : ∑ p ∈ I, F (c p) * F (c p) ≤ n := by
    rw [← hs, ← hF]; exact sum_le_univ_sum_of_nonneg fun z => mul_self_nonneg _
  have sq : ∑ p ∈ I, (x p.1 p.2 - F (c p)) * (x p.1 p.2 - F (c p)) ≤ 0 := by
    have : ∑ p ∈ I, (x p.1 p.2 - F (c p)) * (x p.1 p.2 - F (c p)) = n - 2 * n + ∑ p ∈ I, F (c p) * F (c p) := by
      rw [← hx]; nth_rw 2 [hx]; rw [← hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by change _ = _ - 2 * (F (c p) * _) + _; ring
    rw [this]; linarith
  have eq : ∀ p ∈ I, F (c p) = x p.1 p.2 := fun p hp => by
    have := (sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg _).mp (le_antisymm sq (sum_nonneg fun p _ => mul_self_nonneg _)) p hp
    have := mul_self_eq_zero.mp this; linarith
  have out : ∀ z, z ∉ I.image c → F z = 0 := fun z hz => by
    have h1 := sum_add_sum_compl (I.image c) fun z => F z * F z
    rw [hF, hs, sum_congr rfl fun p hp => by rw [eq p hp], hx] at h1
    have h2 : ∑ z ∈ (I.image c)ᶜ, F z * F z = 0 := by linarith
    exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg _).mp h2 z (mem_compl.mpr hz))
  unfold vecG exV ex
  simp only [one_smul]
  rw [s', ← sum_subset (subset_univ (I.image c)) fun z _ hz => by rw [out z hz, Int.cast_zero, zero_smul], sum_image hi]
  exact sum_congr rfl fun p hp => by rw [eq p hp]
end Gen

/-- Occupation pattern of a sector, and its block number. -/
def pat (S : Sec) (j : Fin 8) : ℕ := oc (occ S.as S.z j)
def bk (S : Sec) : ℕ := pat S (bl 0 0) + pat S (bl 0 1)
def okS (S : Sec) : Bool := decide (bk S < 7 ∧ ∀ b, pat S (bl b 0) + pat S (bl b 1) = bk S)
/-- Inner product of a sector with arrays. -/
def crS (f : ℕ → ℕ → ℤ) (S : Sec) : ℤ := Int.mul S.g (cr (f (bk S)) (S.as.map fun a => sd (nn (bk S)) (pat S) a.1) (base (nn (bk S)) (pat S) + ∑ j, rks (S.z j) * sd (nn (bk S)) (pat S) j) S.t)

theorem sector_cross (S : Sec) (h : okS S = true) (hn : (S.as.map Prod.fst).Nodup) (hz : ∀ j ∈ S.as.map Prod.fst, S.z j = 0) (f : ℕ → ℕ → ℤ) :
    ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), (S.g * den S.as S.z S.t (cf k j)) * f k j = crS f S := by
  obtain ⟨hk, hb⟩ := of_decide_eq_true h
  rw [sum_eq_single (bk S)]
  · simp only [mul_assoc]; rw [← mul_sum, cross hk (pat S) hb (f (bk S)) S.as S.z S.t hn hz fun _ => rfl]; rfl
  · intro k hk' n
    refine sum_eq_zero fun j hj => ?_
    by_cases d : den S.as S.z S.t (cf k j) = 0
    · rw [d, mul_zero, zero_mul]
    · exfalso; apply n
      have e := den_occ S.as S.z S.t (cf k j) d
      have hk' := mem_range.mp hk'
      have c := cf_block k j 0
      have q : ∀ k < 7, ∀ d < nn k, oc (stt k d).1 + oc (stt k d).2 = k := by decide +kernel
      have r := q k hk' _ (dgt_lt (nn_pos hk') 0 j)
      rw [← c] at r
      rw [← r]; unfold bk pat
      rw [← e, ← e]
  · exact fun n => absurd (mem_range.mpr hk) n

theorem fam_cross (f : ℕ → ℕ → ℤ) : ∀ L : List Sec, (∀ S ∈ L, okS S = true ∧ (S.as.map Prod.fst).Nodup ∧ ∀ j ∈ S.as.map Prod.fst, S.z j = 0) →
    ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), fam L (cf k j) * f k j = (L.map (crS f)).sum
  | [], _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => zero_mul _
  | S :: L, h => by
    have ih := fam_cross f L fun S' h' => h S' (List.mem_cons_of_mem _ h')
    obtain ⟨a, b, c⟩ := h S List.mem_cons_self
    have e : ∀ w, fam (S :: L) w = S.g * den S.as S.z S.t w + fam L w := fun w => by unfold fam; rw [List.map_cons, List.sum_cons]
    simp only [e, add_mul, sum_add_distrib]
    rw [ih, sector_cross S a b c f, List.map_cons, List.sum_cons]

theorem sectors_shape : ∀ S ∈ FCP.SeedTensor.sectors, okS S = true ∧ (S.as.map Prod.fst).Nodup ∧ ∀ j ∈ S.as.map Prod.fst, S.z j = 0 := by
  have h : (FCP.SeedTensor.sectors.all okS) = true := by decide +kernel
  intro S hS
  refine ⟨List.all_eq_true.mp h S hS, (FCP.SeedTensor.sectors_ok S hS).1.1, ?_⟩
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hS
  rw [FCP.SeedTensor.sec_fst hM]; exact (FCP.SeedTensor.mem_spec hM).2.2

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
theorem fam_sq : ∑ z, fam FCP.SeedTensor.sectors z * fam FCP.SeedTensor.sectors z = 8072064 := by
  rw [← FCP.SeedCompare.family_value]
  exact FCP.TensorTree.fam_norm _ FCP.SeedTensor.sectors_ok FCP.SeedTensor.sectors_apart

/-- **The seed as seven arrays.** -/
theorem seed_arrays (x : ℕ → ℕ → ℤ) (hx : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), x k j * x k j = 8072064)
    (hc : (FCP.SeedTensor.sectors.map (crS x)).sum = 8072064) : vecG ew' (fam FCP.SeedTensor.sectors) = EV (fun _ => 1) x :=
  gen_seed (fam FCP.SeedTensor.sectors) x 8072064 fam_sq hx ((fam_cross x _ sectors_shape).trans hc) ew'

#print axioms cross
#print axioms seed_arrays
end FCP.BlockArrays
