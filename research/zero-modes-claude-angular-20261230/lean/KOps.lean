import KTab
import OneCol
import PhiDer

/-! LOCAL CANDIDATE, not qualified. The contractions of `BlockArrays` with the fast engine.

`kap L k A` stores `opT L k v` (`kap_rep`). `opF`, `dF`: the checks of `DirEval` and `PhiDer` for one contraction and for the derivative step, with this
engine. `cmT`: a signed combination of two arrays with a sharper bound `2^36` on the inputs, for larger coefficients. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open Finset FCP.BFSSFixed52 FCP.DigitArrays FCP.WardDiag FCP.PackOps FCP.KTab FCP.OneCol
open FCP.LineRule (Lp)

theorem tK_ok : ∀ (a x : Fin 3), ∀ k < 7, okT (nn k) (tK a.val x.val k) = true := by decide +kernel
theorem tK_M : ∀ (a x : Fin 3), ∀ k < 7, (tK a.val x.val k).M = R a.val x.val k := by
  intro a x k hk; interval_cases k <;> fin_cases a <;> fin_cases x <;> rfl
def kl (L : Li) (k : ℕ) : TL := L.map fun e => (e.1, tK e.2.1.val e.2.2.val k)
def kap (L : Li) (k X : ℕ) : ℕ := gap (nn k) (st4 (nn k)) (zr (DD (nn k))) (kl L k) X
theorem kap_op {k : ℕ} (hk : k < 7) (L : Li) (v : ℕ → ℤ) (j : ℕ) : gop (nn k) (st4 (nn k)) (kl L k) v j = opT L k v j := by
  rw [opT_eq hk]; unfold gop kl; rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  dsimp only [Function.comp_apply]; rw [tK_M _ _ k hk]; rfl
def opF1 (L : Li) (k A : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul (gW (kl L k)) 4) (Nat.pow 2 46)) (Nat.pow 2 B) && tg k 46 (kap L k A)
theorem kap_rep {L : Li} {k A : ℕ} {v : ℕ → ℤ} (hk : k < 7) (h : St k 46 v A) (c : opF1 L k A = true) : St k 46 (opT L k v) (kap L k A) := by
  unfold opF1 at c; rw [Bool.and_eq_true] at c
  have t : ∀ e ∈ kl L k, okT (nn k) e.2 = true := fun e he => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact tK_ok b.2.1 b.2.2 k hk
  have r := gap_rep (nn_pos hk) (st4_ok k hk) h (Nat.pow_le_pow_right (by norm_num) (by decide)) _ t (Nat.le_of_ble_eq_true c.1) le_rfl
  have r := tight_rep par r le_rfl (by decide : 46 < B) (by decide) c.2
  exact rep_congr r fun j _ => (kap_op hk L v j).symm
def opF (L : Li) (A R : Ar) : Bool := al7 fun k => opF1 L k (A k) && Nat.beq (kap L k (A k)) (R k)
theorem StA.opF {v : ℕ → ℕ → ℤ} {A R : Ar} {L : Li} (h : StA v A) (c : opF L A R = true) : StA (fun k => opT L k (v k)) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true] at t
  exact beq_st (kap_rep hk (h k hk) t.1) t.2
theorem StA.cF {f : Family} {p : ℕ} {X : Fin 3 → ℤ} {A R : Ar} (h : StA (ca (f, p) X) A) (c : FCP.BlockArrays.opF (zL X) A R = true) : StA (ca (f, p + 1) X) R := fun k hk => by
  have r := h.opF c k hk; rw [ca_succ]; exact r
/-- The derivative step: `K_j c + Z d`, from the stored `K_j c` and `Z d`. -/
theorem StA.dyF {f : Family} {X : Fin 3 → ℤ} {j : Fin 3} {p : ℕ} {K D Z R : Ar} (hK : StA (fun k => opT (kL j) k (ca (f, p) X k)) K) (hD : StA (dy f X j p) D) (z : FCP.BlockArrays.opF (zL X) D Z = true)
    (c : cmC (fun _ => 1) (fun _ => 1) K Z R = true) : StA (dy f X j (p + 1)) R := hK.add1 (hD.opF z) c
/-- Combination with a sharper input bound. -/
def cmT (c c' : ℤ) (A A' R : Ar) : Bool := al7 fun k => (tg k 36 (A k) && tg k 36 (A' k)) && (Nat.ble (Nat.mul (Nat.add c.natAbs c'.natAbs) (Nat.pow 2 36)) (Nat.pow 2 B) && (tg k 46 (cb k [(c, A k), (c', A' k)]) && Nat.beq (cb k [(c, A k), (c', A' k)]) (R k)))
theorem StA.cmT {v v' : ℕ → ℕ → ℤ} {A A' R : Ar} {c c' : ℤ} (h : StA v A) (h' : StA v' A') (t : cmT c c' A A' R = true) : StA (fun k i => c * v k i + c' * v' k i) R := fun k hk => by
  have t := al7_get t k hk; simp only [Bool.and_eq_true] at t
  obtain ⟨⟨a, a'⟩, w, g, e⟩ := t
  have sh {v : ℕ → ℤ} {A : ℕ} (h : St k 46 v A) (c : tg k 36 A = true) : St k 36 v A := tight_rep par h (Nat.pow_le_pow_right (by norm_num) (by decide)) (by decide : 36 < B) (by decide) c
  have r := cb_rep (V := [(c, v k), (c', v' k)]) (L := [(c, A k), (c', A' k)]) (.cons (sh (h k hk) a) (.cons (sh (h' k hk) a') .nil)) (by decide) (by
    have w' : lcW [(c, A k), (c', A' k)] = Nat.add c.natAbs c'.natAbs := by change c.natAbs + (c'.natAbs + 0) = _; rfl
    rw [w']; exact w) (by decide) g
  refine beq_st (rep_congr r fun j _ => ?_) e
  change c * v k j + c' * v' k j = c * v k j + (c' * v' k j + 0); ring
/-- `dpq`, `dpz` from the vectors themselves. -/
theorem StA.dpqF {X : Fin 3 → ℤ} {j : Fin 3} {d c : Fin 3} {Z1 ZE A1 B1 C1 S1 U1 W1 R : Ar} (h1 : StA (ca (.S, 1) X) Z1) (he : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) ZE)
    (a : FCP.BlockArrays.opF (aL X d c) Z1 A1 = true) (b : FCP.BlockArrays.opF (aL (ue j) d c) Z1 B1 = true) (g : FCP.BlockArrays.opF (aL X d c) ZE C1 = true) (s : cmC (fun _ => 1) (fun _ => 1) B1 C1 S1 = true)
    (u : FCP.BlockArrays.opF (aL (ue j) d c) A1 U1 = true) (w : FCP.BlockArrays.opF (aL X d c) S1 W1 = true) (r : cmC (fun _ => 1) (fun _ => 1) U1 W1 R = true) : StA (dpQ X j d c) R :=
  ((h1.opF a).opF u).add1 (((h1.opF b).add1 (he.opF g) s).opF w) r
theorem StA.dpzF {X : Fin 3 → ℤ} {j : Fin 3} {Z1 ZE K1 K2 E3 S1 W1 T1 T2 R : Ar} (h1 : StA (ca (.S, 1) X) Z1) (he : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) ZE)
    (k1 : StA (fun k => opT (kL j) k (ca (.S, 1) X k)) K1) (k2 : StA (fun k => opT (kL j) k (ca (.S, 2) X k)) K2)
    (a : FCP.BlockArrays.opF (zL X) ZE E3 = true) (s : cmC (fun _ => 1) (fun _ => 1) K1 E3 S1 = true) (w : FCP.BlockArrays.opF (zL X) S1 W1 = true) (t1 : FCP.BlockArrays.cmT (80 * X j) (40 * ss3 X) Z1 ZE T1 = true)
    (t2 : cmC (fun _ => 1) (fun _ => 1) K2 W1 T2 = true) (r : cmC (fun _ => 1) (fun _ => -1) T1 T2 R = true) : StA (dpZ X j) R :=
  ((h1.cmT he t1).cmk (k2.add1 ((k1.add1 (he.opF a) s).opF w) t2) r).cg fun k _ i => by
    unfold dpZ; rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; rfl

#print axioms StA.opF
#print axioms StA.dpzF
end
end FCP.BlockArrays
