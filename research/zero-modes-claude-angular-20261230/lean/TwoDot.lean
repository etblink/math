import TwoEval

/-! LOCAL CANDIDATE, not qualified. Stored arrays of the two-block bilinears and their inner products.

`spB`: the Boolean check of one stored array (both incoming contributions, bounds, support). **`sp_out`**: the two contributions have the same phase on the
support, so the image is `osum` of the sum of the two arrays. **`SV_inner`**: images are orthogonal coordinates; inner products are integer sums. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TwoCol
noncomputable section
open FCP.PackedColumns FCP.BlockForm FCP.DigitArrays FCP.PackOps
open FCP.BlockArrays (nn nn_pos stt stt_inj sB dgt dgt_lt DD enc enc_all par W B St tg)
open FCP.TwoTab
open Finset
open scoped InnerProductSpace

/-- The level with the common base. -/
def kk : ℕ → ℕ | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0
theorem kk_ok : ∀ k < 6, kk k < 7 ∧ nn (kk k) = np k := by decide

def cO (h : Fin 2) (k : ℕ) (L : OL) (κ κ' : Bool) (A A' : ℕ) : ℕ := lcX W (DD (np k)) (2 ^ B) [(1, cX h k L κ A), (1, cY (1 - h) k L κ' A')]
/-- The check of one stored array. -/
def spB (h : Fin 2) (k : ℕ) (L : OL) (κ κ' : Bool) (A A' R : ℕ) : Bool :=
  (Nat.ble (Nat.mul (lcW (nX h k L κ (pd4 (nn k) (np k) A))) (2 ^ 46)) (2 ^ 51) && Nat.ble (Nat.mul (lcW (nY (1 - h) k L κ' (pd4 (nn (k + 1)) (np k) A'))) (2 ^ 46)) (2 ^ 51)) &&
    ((spD h k (κ == κ') (cX h k L κ A) && spD h k (κ == κ') (cY (1 - h) k L κ' A')) && (tight W (DD (np k)) B 49 (cO h k L κ κ' A A') && Nat.beq (cO h k L κ κ' A A') R))

theorem ff_eq : ∀ (κ κ' : Bool) (x0 x1 y0 y1 : ZMod 2), (if x0 = 0 then (1 : ℤ) else -1) * ((if x1 = 0 then (1 : ℤ) else -1) * ((if y0 = 0 then (1 : ℤ) else -1) * (if y1 = 0 then (1 : ℤ) else -1))) = (bif κ == κ' then 1 else -1) →
    ff κ x0 x1 = ff κ' y0 y1 := by decide
theorem phase_eq {h : Fin 2} {k j : ℕ} {κ κ' : Bool} (e : qD h k j = bif κ == κ' then 1 else -1) (v : ∀ b, dgt (np k) b j < nn (k + lb h b)) :
    ff κ (cx (np k) (k + 1) (b0 h) j) (cx (np k) (k + 1) (b1 h) j) = ff κ' (cx (np k) k (b0 (1 - h)) j) (cx (np k) k (b1 (1 - h)) j) := by
  apply ff_eq
  rw [← e]
  have q (b) : dq k (lb h b) (dgt (np k) b j) = if ch (stt (k + lb h b) (dgt (np k) b j)) = 0 then 1 else -1 := ite_eq_left (v b)
  unfold qD cx; rw [q, q, q, q]
  fin_cases h
  · change _ = (if ch (stt (k + 1) (dgt (np k) 0 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt (k + 1) (dgt (np k) 1 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt (k + 0) (dgt (np k) 2 j)) = 0 then (1 : ℤ) else -1) * if ch (stt (k + 0) (dgt (np k) 3 j)) = 0 then (1 : ℤ) else -1)); rfl
  · change _ = (if ch (stt (k + 0) (dgt (np k) 0 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt (k + 0) (dgt (np k) 1 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt (k + 1) (dgt (np k) 2 j)) = 0 then (1 : ℤ) else -1) * if ch (stt (k + 1) (dgt (np k) 3 j)) = 0 then (1 : ℤ) else -1))
    change (if ch (stt (k + 1) (dgt (np k) 2 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt (k + 1) (dgt (np k) 3 j)) = 0 then (1 : ℤ) else -1) * ((if ch (stt k (dgt (np k) 0 j)) = 0 then (1 : ℤ) else -1) * if ch (stt k (dgt (np k) 1 j)) = 0 then (1 : ℤ) else -1)) = _
    rw [Nat.add_zero]; ring_nf

theorem two_rep {D X Y : ℕ} {w w' : ℕ → ℤ} (a : Rep W D (2 ^ B) (2 ^ 53) w X) (b : Rep W D (2 ^ B) (2 ^ 53) w' Y) (c : tight W D B 49 (lcX W D (2 ^ B) [(1, X), (1, Y)]) = true) :
    Rep W D (2 ^ B) (2 ^ 49) (fun j => w j + w' j) (lcX W D (2 ^ B) [(1, X), (1, Y)]) := by
  have l : lcW [((1 : ℤ), X), (1, Y)] * 2 ^ 53 ≤ 2 ^ B := by change (1 + (1 + 0)) * 2 ^ 53 ≤ _; decide
  have o := lc_rep par (m := 2 ^ 53) (by decide) (m' := 2 ^ B) le_rfl (.cons (c := 1) a (.cons (c := 1) b .nil)) l
  have o := tight_rep par o le_rfl (by decide : 49 < B) (by decide) c
  refine rep_congr o fun j _ => ?_
  unfold lcV lcV lcV; ring_nf

/-- Valid digits of an output. -/
def Vd (h : Fin 2) (k j : ℕ) : Prop := ∀ b, dgt (np k) b j < nn (k + lb h b)
section Gen
variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : (Fin 4 → B2) → A)
def osum (h : Fin 2) (k : ℕ) (κ : Bool) (O : ℕ → ℤ) : A :=
  ∑ j ∈ range (DD (np k)), (O j : ℂ) • ip (ff κ (cx (np k) (k + 1) (b0 h) j) (cx (np k) (k + 1) (b1 h) j)) • E (Wt h (k + 1) k fun b => dgt (np k) b j)

/-- **One stored array.** -/
theorem sp_out {h : Fin 2} {k : ℕ} (hk : k < 6) {L : OL} {κ : ℕ → Bool} {v v' : ℕ → ℤ} {X X' R : ℕ} (r : St k 46 v X) (r' : St (k + 1) 46 v' X') (c : spB h k L (κ k) (κ (k + 1)) X X' R = true) :
    ∃ O, St (kk k) 49 O R ∧ (∀ j < DD (np k), O j ≠ 0 → Vd h k j) ∧ outX E h k (κ k) (XX h k L κ v) + outY E (1 - h) k (κ (k + 1)) (YY (1 - h) k L κ v') = osum E h k (κ k) O := by
  unfold spB at c; simp only [Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := c
  obtain ⟨w, a1, a2, a3⟩ := XX_eq (h := h) hk r c1
  obtain ⟨w', b1', b2, b3⟩ := YY_eq (h := 1 - h) hk r' c2
  have s := spD_get hk a1 (by decide) c3
  have s' := spD_get hk b1' (by decide) c4
  have o := two_rep a1 b1' c5
  have l0 : ∀ h : Fin 2, lb h (b0 h) = 1 ∧ lb h (b1 h) = 1 ∧ lb h (b0 (1 - h)) = 0 ∧ lb h (b1 (1 - h)) = 0 := by decide
  obtain ⟨l1, l2, l3, l4⟩ := l0 h
  have key : ∀ j < DD (np k), (w j = 0 ∧ w' j = 0 ∧ XX h k L κ v j = 0 ∧ YY (1 - h) k L κ v' j = 0) ∨ (Vd h k j ∧ qD h k j = bif κ k == κ (k + 1) then 1 else -1) := fun j hj => by
    by_cases z : w j = 0 ∧ w' j = 0
    · exact Or.inl ⟨z.1, z.2, a3 j z.1, b3 j z.2⟩
    · have q : qD h k j = bif κ k == κ (k + 1) then 1 else -1 := by
        by_cases z0 : w j = 0
        · exact qD_ne hk s' hj fun z1 => z ⟨z0, z1⟩
        · exact qD_ne hk s hj z0
      exact Or.inr ⟨qD_valid hk q, q⟩
  refine ⟨fun j => w j + w' j, ?_, fun j hj n => ?_, ?_⟩
  · have e := Nat.eq_of_beq_eq_true c6
    unfold St; rw [(kk_ok k hk).2, ← e]
    exact o
  · rcases key j hj with ⟨z, z', -⟩ | ⟨V, -⟩
    · exact absurd (by change w j + w' j = 0; rw [z, z']; rfl) n
    · exact V
  · unfold outX outY osum; rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rcases key j (mem_range.mp hj) with ⟨z, z', y, y'⟩ | ⟨V, q⟩
    · dsimp only; rw [z, z', y, y']; simp
    · have v0 := V (b0 h); have v1 := V (b1 h); have v2 := V (b0 (1 - h)); have v3 := V (b1 (1 - h))
      rw [l1] at v0; rw [l2] at v1; rw [l3] at v2; rw [l4] at v3
      dsimp only; rw [← a2 j v0 v1, ← b2 j v2 v3, ← phase_eq q V, Wt_swap, ← add_smul]; push_cast; rfl
end Gen

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : (Fin 4 → B2) → V} (hE : ∀ τ τ', ⟪E τ, E τ'⟫_ℂ = if τ = τ' then 1 else 0)
def SV (E : (Fin 4 → B2) → V) (κ : ℕ → Bool) (O : Fin 2 → ℕ → ℕ → ℤ) : V := ∑ h : Fin 2, ∑ k ∈ range 6, osum E h k (κ k) (O h k)
theorem Wt_lb (h : Fin 2) (k : ℕ) (q : Fin 4 → ℕ) : Wt h (k + 1) k q = fun b => stt (k + lb h b) (q b) := by
  funext b; unfold Wt lb; split_ifs <;> rfl
theorem Wt_inj {h h' : Fin 2} {k k' j j' : ℕ} (hk : k < 6) (hk' : k' < 6) (hj : j < DD (np k)) (hj' : j' < DD (np k')) (V : Vd h k j) (V' : Vd h' k' j')
    (e : Wt h (k + 1) k (fun b => dgt (np k) b j) = Wt h' (k' + 1) k' fun b => dgt (np k') b j') : h = h' ∧ k = k' ∧ j = j' := by
  rw [Wt_lb, Wt_lb] at e
  have i (b : Fin 4) := stt_inj (k + lb h b) (by have := lb_lt h b; omega) _ (V b) (k' + lb h' b) (by have := lb_lt h' b; omega) _ (V' b) (congrFun e b)
  have a0 := (i 0).1
  have a2 := (i 2).1
  have t : ∀ h h' : Fin 2, (h = h' ∧ lb h 0 = lb h' 0) ∨ (h ≠ h' ∧ lb h 0 + lb h' 0 = 1 ∧ lb h 2 + lb h' 2 = 1 ∧ lb h 0 + lb h 2 = 1) := by decide
  rcases t h h' with ⟨rfl, -⟩ | ⟨-, t1, t2, t3⟩
  · have : k = k' := by omega
    subst this
    refine ⟨rfl, rfl, ?_⟩
    have n := (np_ok k hk).1
    rw [enc_all n hj, enc_all n hj']
    exact congrArg _ (funext fun b => (i b).2)
  · omega
include hE in
/-- **Inner products are integer sums.** -/
theorem SV_inner {κ : ℕ → Bool} {O O' : Fin 2 → ℕ → ℕ → ℤ} (h1 : ∀ h, ∀ k < 6, ∀ j < DD (np k), O h k j ≠ 0 → Vd h k j) (h2 : ∀ h, ∀ k < 6, ∀ j < DD (np k), O' h k j ≠ 0 → Vd h k j) :
    ⟪SV E κ O, SV E κ O'⟫_ℂ = ((∑ h : Fin 2, ∑ k ∈ range 6, ∑ j ∈ range (DD (np k)), O h k j * O' h k j : ℤ) : ℂ) := by
  have t {h h' : Fin 2} {k k' j j' : ℕ} (hk : k < 6) (hk' : k' < 6) (hj : j < DD (np k)) (hj' : j' < DD (np k')) (z z' : ZMod 4) :
      ⟪(O h k j : ℂ) • ip z • E (Wt h (k + 1) k fun b => dgt (np k) b j), (O' h' k' j' : ℂ) • ip z' • E (Wt h' (k' + 1) k' fun b => dgt (np k') b j')⟫_ℂ =
        if h = h' ∧ k = k' ∧ j = j' then (starRingEnd ℂ (ip z)) * ip z' * ((O h k j * O' h' k' j' : ℤ) : ℂ) else 0 := by
    simp only [inner_smul_left, inner_smul_right, hE]
    by_cases c : Wt h (k + 1) k (fun b => dgt (np k) b j) = Wt h' (k' + 1) k' fun b => dgt (np k') b j'
    · rw [ite_eq_left c]
      by_cases z0 : O h k j = 0
      · rw [z0]; simp
      · by_cases z1 : O' h' k' j' = 0
        · rw [z1]; simp
        · rw [ite_eq_left (Wt_inj hk hk' hj hj' (h1 h k hk j hj z0) (h2 h' k' hk' j' hj' z1) c)]
          push_cast; rw [map_intCast]; ring
    · rw [ite_eq_right c, ite_eq_right fun e => c (by obtain ⟨rfl, rfl, rfl⟩ := e; rfl)]; simp
  have n (z : ZMod 4) : (starRingEnd ℂ (ip z)) * ip z = 1 := by rw [Complex.conj_mul', ip_norm]; norm_num
  unfold SV osum
  simp only [sum_inner, inner_sum]
  push_cast
  refine sum_congr rfl fun h _ => sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
  have hk := mem_range.mp hk
  have hj := mem_range.mp hj
  rw [sum_eq_single h, sum_eq_single k, sum_eq_single j]
  · rw [t hk hk hj hj, ite_eq_left ⟨rfl, rfl, rfl⟩, n, one_mul]; push_cast; rfl
  · intro j' hj' ne; rw [t hk hk (mem_range.mp hj') hj, ite_eq_right fun e => ne e.2.2]
  · exact fun c => absurd (mem_range.mpr hj) c
  · intro k' hk' ne; exact sum_eq_zero fun j' hj' => by rw [t (mem_range.mp hk') hk (mem_range.mp hj') hj, ite_eq_right fun e => ne e.2.1]
  · exact fun c => absurd (mem_range.mpr hk) c
  · intro h' _ ne; exact sum_eq_zero fun k' hk' => sum_eq_zero fun j' hj' => by rw [t (mem_range.mp hk') hk (mem_range.mp hj') hj, ite_eq_right fun e => ne e.1]
  · exact fun c => absurd (mem_univ _) c
end Inner

#print axioms sp_out
#print axioms SV_inner
end
end FCP.TwoCol
