import TreeRecords

/-! LOCAL CANDIDATE, not qualified. Nine literal contractions act block by block.

The contractions `K_{a,i}` with spatial label `i ∈ {8, 7, 0}` and any colour `a` couple only the two triangles of one
block `b = (2b, 2b+1)`: in the gauge of `TriangleGauge` no phase coefficient lies outside the block (`coef_out`), and the
sixteen literal terms split into four per block (`terms_bij`). `block_column` is the resulting column formula. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

namespace FCP.BlockColumns
noncomputable section
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.PackedColumns
open FCP.ChargeProjectors (tg sg)
open FCP.TriangleGauge (vt tri ps ph sp inv quad polar quad_add low_sum low_flip b3 bz mk mk_bits om ew Cfg bits_inj packK_smul tri_vt vt_tri)
open Finset

/-- The two flipped modes of a literal term of `K_{a,i}`. -/
def n1 (a : Fin 3) (i : Fin 9) (s : Fin 16) : Fin 24 := md (tg i s) (a + 2)
def n2 (a : Fin 3) (s : Fin 16) : Fin 24 := md s (a + 1)
def hop (a : Fin 3) (i : Fin 9) (s : Fin 16) (k : Fin 24) : ZMod 2 := (if k = n1 a i s then 1 else 0) + if k = n2 a s then 1 else 0
def f1 (a : Fin 3) (i : Fin 9) (s : Fin 16) : ℕ := (n1 a i s).val + (tg i s).val % 2
def f2 (a : Fin 3) (s : Fin 16) : ℕ := (n2 a s).val + s.val % 2
def coef (a : Fin 3) (i : Fin 9) (s : Fin 16) (k : Fin 24) : ZMod 2 := polar (hop a i s) k + (if k.val < f1 a i s then 1 else 0) + if k.val < f2 a s then 1 else 0
def cst (a : Fin 3) (i : Fin 9) (s : Fin 16) : ZMod 2 := quad (hop a i s) + if (n1 a i s).val < f2 a s then 1 else 0
def c4 (i : Fin 9) (s : Fin 16) : ZMod 4 := 1 + sgx i s + ((tg i s).val % 2 : ℕ) + (s.val % 2 : ℕ)

theorem flip_two (a : Fin 3) (i : Fin 9) (s : Fin 16) (b : Fin 24 → ZMod 2) : flp (flp b (n1 a i s)) (n2 a s) = fun k => b k + hop a i s k := by
  funext k; unfold flp hop; ring

/-- The exponent of a literal term with the reordering form, every colour and label. -/
theorem expo_affine (a : Fin 3) (i : Fin 9) (s : Fin 16) (b : Fin 24 → ZMod 2) :
    dbl (quad b) + expo a i s b = dbl (∑ k, b k * coef a i s k + cst a i s) + c4 i s + dbl (quad (flp (flp b (n1 a i s)) (n2 a s))) := by
  have h : expo a i s b = c4 i s + dbl (low b (f1 a i s) + (low b (f2 a s) + if (n1 a i s).val < f2 a s then 1 else 0)) := by
    unfold expo ex1 c4
    rw [show md (tg i s) (a + 2) = n1 a i s from rfl, show md s (a + 1) = n2 a s from rfl, low_flip]
    change 1 + sgx i s + (((tg i s).val % 2 : ℕ) + dbl (low b (f1 a i s))) + ((s.val % 2 : ℕ) + dbl (low b (f2 a s) + if (n1 a i s).val < f2 a s then 1 else 0)) = _
    rw [dbl_add (low b (f1 a i s))]; ring
  rw [h, flip_two, quad_add]
  have e : ∑ k, b k * coef a i s k = ∑ k, b k * polar (hop a i s) k + low b (f1 a i s) + low b (f2 a s) := by
    rw [low_sum, low_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold coef; ring
  rw [e]; unfold cst
  generalize ∑ k, b k * polar (hop a i s) k = p
  generalize low b (f1 a i s) = l1
  generalize low b (f2 a s) = l2
  generalize (if (n1 a i s).val < f2 a s then (1 : ZMod 2) else 0) = l3
  generalize quad (hop a i s) = q
  generalize quad b = r
  generalize c4 i s = c
  revert p l1 l2 l3 q r c; decide +kernel

/-! ### Blocks -/
/-- Triangle `u` of block `b`. -/
def bl (b : Fin 4) (u : Fin 2) : Fin 8 := ⟨2 * b.val + u.val, by omega⟩
def blk (j : Fin 8) : Fin 4 := ⟨j.val / 2, by omega⟩
/-- Literal term `p` of block `b`. -/
def tm (b : Fin 4) (p : Fin 4) : Fin 16 := ⟨2 * b.val + 8 * (p.val / 2) + p.val % 2, by omega⟩
theorem terms_bij : Function.Bijective fun q : Fin 4 × Fin 4 => tm q.1 q.2 := by decide +kernel

/-- **No coefficient outside the block**, for the 144 literal terms. -/
theorem coef_out : ∀ (a x : Fin 3) (b p : Fin 4) (k : Fin 24), blk (tri k) ≠ b → coef a (sp x) (tm b p) k = 0 := by decide +kernel
theorem hop_out : ∀ (a x : Fin 3) (b p : Fin 4) (k : Fin 24), blk (tri k) ≠ b → hop a (sp x) (tm b p) k = 0 := by decide +kernel

/-- Local masks of a hop. -/
def msk (a x : Fin 3) (b p : Fin 4) (u : Fin 2) : ℕ := ∑ y : Fin 3, if hop a (sp x) (tm b p) (vt (bl b u) y) = 1 then 2 ^ y.val else 0
def tgt (a x : Fin 3) (b p : Fin 4) (u : Fin 2) (t : Fin 8) : Fin 8 := ⟨(t.val ^^^ msk a x b p u) % 8, Nat.mod_lt _ (by norm_num)⟩
theorem tgt_bit : ∀ (a x : Fin 3) (b p : Fin 4) (u : Fin 2) (t : Fin 8) (y : Fin 3), b3 (tgt a x b p u t) y = b3 t y + hop a (sp x) (tm b p) (vt (bl b u) y) := by decide +kernel

/-- Exponent of a literal term relative to the gauge, on a block state. -/
def loc (a x : Fin 3) (b p : Fin 4) (t t' : Fin 8) : ZMod 4 :=
  dbl (∑ y, b3 t y * coef a (sp x) (tm b p) (vt (bl b 0) y) + ∑ y, b3 t' y * coef a (sp x) (tm b p) (vt (bl b 1) y) + cst a (sp x) (tm b p)) + c4 (sp x) (tm b p) +
    ph (bl b 0) t + ph (bl b 1) t' - ph (bl b 0) (tgt a x b p 0 t) - ph (bl b 1) (tgt a x b p 1 t')

/-- Replace the state of block `b`. -/
def up (b : Fin 4) (t t' : Fin 8) (z : Cfg) : Cfg := Function.update (Function.update z (bl b 0) t) (bl b 1) t'

theorem bl_ne (b : Fin 4) : bl b 0 ≠ bl b 1 := by revert b; decide
theorem bl_cases : ∀ (b : Fin 4) (j : Fin 8), blk j = b → j = bl b 0 ∨ j = bl b 1 := by decide
theorem bl_blk : ∀ (b : Fin 4) (u : Fin 2), blk (bl b u) = b := by decide
theorem up_zero (b t t' z) : up b t t' z (bl b 0) = t := by unfold up; rw [Function.update_of_ne (bl_ne b), Function.update_self]
theorem up_one (b t t' z) : up b t t' z (bl b 1) = t' := by unfold up; rw [Function.update_self]
theorem up_out (b t t' z) {j : Fin 8} (h : blk j ≠ b) : up b t t' z j = z j := by
  unfold up; rw [Function.update_of_ne fun e => h (by rw [e]; exact bl_blk b 1), Function.update_of_ne fun e => h (by rw [e]; exact bl_blk b 0)]

/-- The moved configuration. -/
def mv (a x : Fin 3) (b p : Fin 4) (z : Cfg) : Cfg := up b (tgt a x b p 0 (z (bl b 0))) (tgt a x b p 1 (z (bl b 1))) z

theorem bz_mv (a x : Fin 3) (b p : Fin 4) (z : Cfg) : bz (mv a x b p z) = fun k => bz z k + hop a (sp x) (tm b p) k := by
  funext k
  unfold bz mv
  by_cases h : blk (tri k) = b
  · rcases bl_cases b _ h with e | e
    · rw [e, up_zero, tgt_bit, ← e, vt_tri]
    · rw [e, up_one, tgt_bit, ← e, vt_tri]
  · rw [up_out _ _ _ _ h, hop_out a x b p k h, add_zero]

theorem mk_mv (a x : Fin 3) (b p : Fin 4) (z : Cfg) :
    xorMask (xorMask (mk z) (n1 a (sp x) (tm b p))) (n2 a (tm b p)) = mk (mv a x b p z) :=
  bits_inj (by rw [bits_xor, bits_xor, mk_bits, mk_bits, flip_two, bz_mv])

theorem sum_block {M : Type*} [AddCommMonoid M] (b : Fin 4) (f : Fin 8 → M) : ∑ j, f j = f (bl b 0) + f (bl b 1) + ∑ j with blk j ≠ b, f j := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => blk j = b)]
  congr 1
  rw [show univ.filter (fun j => blk j = b) = {bl b 0, bl b 1} by revert b; decide, sum_pair (bl_ne b)]

theorem sum_ph (a x : Fin 3) (b p : Fin 4) (z : Cfg) : ∑ j, ph j (mv a x b p z j) =
    ∑ j, ph j (z j) - ph (bl b 0) (z (bl b 0)) - ph (bl b 1) (z (bl b 1)) + ph (bl b 0) (tgt a x b p 0 (z (bl b 0))) + ph (bl b 1) (tgt a x b p 1 (z (bl b 1))) := by
  have e : ∑ j with blk j ≠ b, ph j (mv a x b p z j) = ∑ j with blk j ≠ b, ph j (z j) :=
    sum_congr rfl fun j hj => by unfold mv; rw [up_out _ _ _ _ (mem_filter.mp hj).2]
  rw [sum_block b, sum_block b fun j => ph j (z j), e]; unfold mv; rw [up_zero, up_one]; ring

theorem lin_local (a x : Fin 3) (b p : Fin 4) (z : Cfg) : ∑ k, bz z k * coef a (sp x) (tm b p) k =
    ∑ y, b3 (z (bl b 0)) y * coef a (sp x) (tm b p) (vt (bl b 0) y) + ∑ y, b3 (z (bl b 1)) y * coef a (sp x) (tm b p) (vt (bl b 1) y) := by
  have r (g : Fin 24 → ZMod 2) : ∑ k, g k = ∑ j, ∑ y, g (vt j y) := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin 8 × Fin 3 => g (vt q.1 q.2))]
    exact (Function.Bijective.sum_comp (show Function.Bijective fun q : Fin 8 × Fin 3 => vt q.1 q.2 by decide +kernel) g).symm
  rw [r, sum_block b, sum_eq_zero (s := univ.filter _), add_zero]
  · unfold bz; simp only [(tri_vt _ _).1, (tri_vt _ _).2]
  · intro j hj
    exact sum_eq_zero fun y _ => by rw [coef_out a x b p _ (by rw [(tri_vt _ _).1]; exact (mem_filter.mp hj).2), mul_zero]

theorem om_step (a x : Fin 3) (b p : Fin 4) (z : Cfg) :
    om z + expo a (sp x) (tm b p) (bz z) = loc a x b p (z (bl b 0)) (z (bl b 1)) + om (mv a x b p z) := by
  have h := expo_affine a (sp x) (tm b p) (bz z)
  rw [flip_two, ← bz_mv, lin_local] at h
  unfold om loc
  rw [sum_ph]
  linear_combination h

/-- **Columns of the nine contractions in the gauged basis.** -/
theorem block_column (a x : Fin 3) (z : Cfg) :
    packK a (sp x) (ew z) = ∑ b, ∑ p, ip (loc a x b p (z (bl b 0)) (z (bl b 1))) • ew (mv a x b p z) := by
  unfold ew
  rw [packK_smul, packK_column, smul_sum, ← terms_bij.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => ?_
  change ip (om z) • ip (expo a (sp x) (tm b p) (bits (mk z))) • em (xorMask (xorMask (mk z) (n1 a (sp x) (tm b p))) (n2 a (tm b p))) = _
  rw [smul_smul, smul_smul, ← ip_add, ← ip_add, mk_bits, om_step, mk_mv]

#print axioms coef_out
#print axioms block_column

end
end FCP.BlockColumns
