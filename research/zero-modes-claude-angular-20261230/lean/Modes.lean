import BlockOps
import LiteralGenerators

/-! LOCAL CANDIDATE, not qualified. One literal Majorana operator in the gauged basis, and products of two.

`ew' z` is the gauged basis vector of the configuration `z` (`TriangleGauge`, `TreeRecords`). `theta_ew`: `√2 θ_{s,a} ew' z = i^(ee s a z) ew' (fz m z)`,
where `m = md s a` is the mode and `fz m` flips it. The part of the exponent `ee` that depends on the other modes is a `ZMod 2`-linear form with
coefficients `wv s a`. `pair_ew`: the product of two. No list of configurations is evaluated. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.Modes
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear FCP.PackedColumns
open FCP.TriangleGauge (vt tri ps ph inv quad polar quad_add low_sum b3 bz mk mk_bits om ew Cfg bits_inj tri_vt vt_tri)
open FCP.TreeRecords (ew')
open FCP.LiteralGenerators (th)
open Finset

/-- Coefficients of the linear form of `θ_{s,a}`. -/
def wv (s : Fin 16) (a : Fin 3) (k : Fin 24) : ZMod 2 := (inv k (md s a) + inv (md s a) k) + if k.val < (md s a).val + s.val % 2 then 1 else 0

theorem polar_one (m i : Fin 24) : polar (fun k => if k = m then 1 else 0) i = inv i m + inv m i := by
  unfold polar; simp
theorem quad_one (m : Fin 24) : quad (fun k => if k = m then 1 else 0) = 0 := by
  unfold quad; simp [inv]
theorem single (s : Fin 16) (a : Fin 3) (b : Fin 24 → ZMod 2) :
    dbl (quad b) + ex1 s a b = dbl (∑ k, b k * wv s a k) + (s.val % 2 : ℕ) + dbl (quad (flp b (md s a))) := by
  have q := quad_add b fun k => if k = md s a then 1 else 0
  rw [quad_one, add_zero] at q
  have e : ∑ k, b k * wv s a k = ∑ i, b i * polar (fun k => if k = md s a then 1 else 0) i + low b ((md s a).val + s.val % 2) := by
    rw [low_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [polar_one]; unfold wv; ring
  have t : ∀ p : ZMod 2, dbl p + dbl p = 0 := by decide
  unfold ex1 flp
  rw [q, e, dbl_add, dbl_add]
  linear_combination -t (∑ i, b i * polar (fun k => if k = md s a then 1 else 0) i)

/-! ### Flips of configurations -/
def xf (y : Fin 3) (t : Fin 8) : Fin 8 := ⟨(t.val ^^^ 2 ^ y.val) % 8, Nat.mod_lt _ (by norm_num)⟩
def fz (m : Fin 24) (z : Cfg) : Cfg := Function.update z (tri m) (xf (ps m) (z (tri m)))
theorem xf_bit : ∀ (y k : Fin 3) (t : Fin 8), b3 (xf y t) k = b3 t k + if k = y then 1 else 0 := by decide +kernel
theorem bz_fz (m : Fin 24) (z : Cfg) : bz (fz m z) = flp (bz z) m := by
  funext k
  unfold bz fz flp
  by_cases h : tri k = tri m
  · have i : ps k = ps m ↔ k = m := ⟨fun e => (vt_tri k).symm.trans ((congrArg₂ vt h e).trans (vt_tri m)), fun e => congrArg ps e⟩
    dsimp only; rw [h, Function.update_self, xf_bit]
    exact congrArg _ (if_congr i rfl rfl)
  · rw [Function.update_of_ne h, ite_eq_right fun e => h (by rw [e]), add_zero]
theorem mk_fz (m : Fin 24) (z : Cfg) : xorMask (mk z) m = mk (fz m z) := bits_inj (by rw [bits_xor, mk_bits, mk_bits, bz_fz])

/-- The exponent. -/
def ee (s : Fin 16) (a : Fin 3) (z : Cfg) : ZMod 4 :=
  dbl (∑ k, bz z k * wv s a k) + (s.val % 2 : ℕ) + ph (tri (md s a)) (z (tri (md s a))) - ph (tri (md s a)) (xf (ps (md s a)) (z (tri (md s a))))
theorem om_ee (s : Fin 16) (a : Fin 3) (z : Cfg) : om z + ex1 s a (bz z) = ee s a z + om (fz (md s a) z) := by
  have h := single s a (bz z)
  have p : ∑ j, ph j (fz (md s a) z j) = ∑ j, ph j (z j) - ph (tri (md s a)) (z (tri (md s a))) + ph (tri (md s a)) (xf (ps (md s a)) (z (tri (md s a)))) := by
    rw [← add_sum_erase _ _ (mem_univ (tri (md s a))), ← add_sum_erase univ (fun i => ph i (z i)) (mem_univ (tri (md s a)))]
    have : ∑ i ∈ univ.erase (tri (md s a)), ph i (fz (md s a) z i) = ∑ i ∈ univ.erase (tri (md s a)), ph i (z i) :=
      sum_congr rfl fun i hi => by unfold fz; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [this]; unfold fz; rw [Function.update_self]; ring
  unfold om ee
  rw [p, bz_fz]
  linear_combination h

theorem act_ew (s : Fin 16) (a : Fin 3) (z : Cfg) : packedAction s a (ew z) = ip (ee s a z) • ew (fz (md s a) z) := by
  unfold ew
  rw [action_smul, action_column, smul_smul, ← ip_add, mk_bits, om_ee, ip_add, mk_fz, smul_smul]

/-- **Two literal Majorana operators on a gauged basis vector.** -/
theorem pair_ew (x y : Fin 16 × Fin 3) (z : Cfg) :
    (2 : ℂ) • th x (th y (ew' z)) = ip (ee y.1 y.2 z + ee x.1 x.2 (fz (md y.1 y.2) z)) • ew' (fz (md x.1 x.2) (fz (md y.1 y.2) z)) := by
  have h := packedBilinear_intertwines (x.1, x.2) (y.1, y.2) (ew z)
  have e : packedBilinear (x.1, x.2) (y.1, y.2) (ew z) = ip (ee y.1 y.2 z + ee x.1 x.2 (fz (md y.1 y.2) z)) • ew (fz (md x.1 x.2) (fz (md y.1 y.2) z)) := by
    unfold packedBilinear; dsimp only
    rw [act_ew, action_smul, act_ew, smul_smul, ← ip_add]
  rw [e, map_smul] at h
  exact h.symm

#print axioms single
#print axioms pair_ew
end
end FCP.Modes
