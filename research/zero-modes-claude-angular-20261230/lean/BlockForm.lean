import Modes

/-! LOCAL CANDIDATE, not qualified. The gauged Majorana operators are Jordan-Wigner operators of the four blocks.

A configuration is given by four block states `τ b` (`cf4`). In the gauge of `TriangleGauge` the exponent of `θ_{s,a}` is a function `Uf` of the state of
its own block, the same for the four blocks, and the parity of the lower blocks (**`ee_cf4`**). `pair_same`, `pair_two`: two operators in one block and
in two blocks. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockForm
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.PackedColumns FCP.Modes
open FCP.TriangleGauge (vt tri ps ph inv b3 bz ew Cfg tri_vt vt_tri)
open FCP.BlockColumns (bl blk bl_ne bl_cases bl_blk sum_block)
open FCP.BlockArrays (pr pr_bl)
open FCP.TreeRecords (ew')
open FCP.LiteralGenerators (th)
open Finset

abbrev B2 := Fin 8 × Fin 8
/-- The configuration with the block states `τ`. -/
def cf4 (τ : Fin 4 → B2) : Cfg := fun t => pr (τ (blk t)) t
/-- Its basis vector. -/
def Eb (τ : Fin 4 → B2) : Fermion 2 := ew' (cf4 τ)
theorem cf4_bl (τ : Fin 4 → B2) (b : Fin 4) : cf4 τ (bl b 0) = (τ b).1 ∧ cf4 τ (bl b 1) = (τ b).2 := by
  unfold cf4; rw [bl_blk, bl_blk]; exact pr_bl b _
theorem cf4_inj {τ τ' : Fin 4 → B2} (h : cf4 τ = cf4 τ') : τ = τ' := by
  funext b
  exact Prod.ext (by rw [← (cf4_bl τ b).1, ← (cf4_bl τ' b).1, h]) (by rw [← (cf4_bl τ b).2, ← (cf4_bl τ' b).2, h])

/-- Mode of `θ_{s,a}` in its block, and the block. -/
def mo (s : Fin 16) (a : Fin 3) : Fin 6 := ⟨3 * ((tri (md s a)).val % 2) + (ps (md s a)).val, by have := (ps (md s a)).isLt; omega⟩
def bq (s : Fin 16) (a : Fin 3) : Fin 4 := blk (tri (md s a))
def my (μ : Fin 6) : Fin 3 := ⟨μ.val % 3, Nat.mod_lt _ (by norm_num)⟩
/-- Flip and occupation of a mode. -/
def fm (μ : Fin 6) (t : B2) : B2 := if μ.val < 3 then (xf (my μ) t.1, t.2) else (t.1, xf (my μ) t.2)
def oc (μ : Fin 6) (t : B2) : ZMod 2 := b3 (if μ.val < 3 then t.1 else t.2) (my μ)
/-- Parity of a block state. -/
def pt (t : B2) : ZMod 2 := ∑ y, b3 t.1 y + ∑ y, b3 t.2 y
/-- The exponent inside one block. -/
def Uf (μ : Fin 6) (t : B2) : ZMod 4 := ((Nat.mod (Nat.shiftRight 1378951616833129911526750943421617926981073876962513696072156107114953850718313913410608741554195168261135206504994629330947077272180172457850384666143990033520380946869917010824053057339552980488584130673853578224654661549838827520 (2 * (64 * μ.val + 8 * t.1.val + t.2.val))) 4 : ℕ) : ZMod 4)

theorem own_ok : ∀ (s : Fin 16) (a : Fin 3) (t1 t2 : Fin 8),
    dbl (∑ y, b3 t1 y * wv s a (vt (bl (bq s a) 0) y) + ∑ y, b3 t2 y * wv s a (vt (bl (bq s a) 1) y)) + ph (tri (md s a)) (pr (t1, t2) (tri (md s a))) -
      ph (tri (md s a)) (xf (ps (md s a)) (pr (t1, t2) (tri (md s a)))) = Uf (mo s a) (t1, t2) + dbl (oc (mo s a) (t1, t2) * (s.val % 2 : ℕ)) := by decide +kernel
theorem string_ok : ∀ (s : Fin 16) (a : Fin 3) (b : Fin 4) (u : Fin 2) (y : Fin 3), b ≠ bq s a → wv s a (vt (bl b u) y) = if b < bq s a then 1 else 0 := by decide +kernel

theorem modes_sum {M : Type*} [AddCommMonoid M] (g : Fin 24 → M) : ∑ k, g k = ∑ b, (∑ y, g (vt (bl b 0) y) + ∑ y, g (vt (bl b 1) y)) := by
  have r : ∑ k, g k = ∑ j, ∑ y, g (vt j y) := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin 8 × Fin 3 => g (vt q.1 q.2))]
    exact (Function.Bijective.sum_comp (show Function.Bijective fun q : Fin 8 × Fin 3 => vt q.1 q.2 by decide +kernel) g).symm
  rw [r]
  have e : ∀ F : Fin 8 → M, ∑ j, F j = ∑ b, (F (bl b 0) + F (bl b 1)) := fun F => by
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]
    change F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 = F 0 + F 1 + (F 2 + F 3) + (F 4 + F 5) + (F 6 + F 7)
    simp only [add_assoc]
  exact e fun j => ∑ y, g (vt j y)

/-- **Jordan-Wigner form.** -/
theorem ee_cf4 (s : Fin 16) (a : Fin 3) (τ : Fin 4 → B2) :
    ee s a (cf4 τ) = Uf (mo s a) (τ (bq s a)) + dbl (oc (mo s a) (τ (bq s a)) * (s.val % 2 : ℕ)) + (s.val % 2 : ℕ) + dbl (∑ b, if b < bq s a then pt (τ b) else 0) := by
  have h := own_ok s a (τ (bq s a)).1 (τ (bq s a)).2
  have l : ∑ k, bz (cf4 τ) k * wv s a k = (∑ y, b3 (τ (bq s a)).1 y * wv s a (vt (bl (bq s a) 0) y) + ∑ y, b3 (τ (bq s a)).2 y * wv s a (vt (bl (bq s a) 1) y)) + ∑ b, if b < bq s a then pt (τ b) else 0 := by
    rw [modes_sum, ← add_sum_erase _ _ (mem_univ (bq s a)), ← add_sum_erase univ (fun b => if b < bq s a then pt (τ b) else 0) (mem_univ (bq s a)), ite_eq_right (lt_irrefl _), zero_add]
    have z (b : Fin 4) (y : Fin 3) : bz (cf4 τ) (vt (bl b 0) y) = b3 (τ b).1 y ∧ bz (cf4 τ) (vt (bl b 1) y) = b3 (τ b).2 y := by
      unfold bz; rw [(tri_vt _ _).1, (tri_vt _ _).2, (tri_vt _ _).1, (tri_vt _ _).2, (cf4_bl τ b).1, (cf4_bl τ b).2]; exact ⟨rfl, rfl⟩
    simp only [(z _ _).1, (z _ _).2]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    have hb := ne_of_mem_erase hb
    simp only [string_ok s a b _ _ hb, ← sum_mul, ← add_mul]
    change pt (τ b) * _ = _; split_ifs <;> simp
  have p : cf4 τ (tri (md s a)) = pr ((τ (bq s a)).1, (τ (bq s a)).2) (tri (md s a)) := rfl
  unfold ee
  rw [l, dbl_add, p]
  linear_combination h
theorem flip_ok : ∀ (m : Fin 24) (t1 t2 : Fin 8) (j : Fin 8), blk j = blk (tri m) → 
    (if j = tri m then xf (ps m) (pr (t1, t2) (tri m)) else pr (t1, t2) j) = pr (fm ⟨3 * ((tri m).val % 2) + (ps m).val, by have := (ps m).isLt; omega⟩ (t1, t2)) j := by decide +kernel
theorem fz_cf4 (s : Fin 16) (a : Fin 3) (τ : Fin 4 → B2) : fz (md s a) (cf4 τ) = cf4 (Function.update τ (bq s a) (fm (mo s a) (τ (bq s a)))) := by
  funext j
  by_cases h : blk j = bq s a
  · have k := flip_ok (md s a) (τ (bq s a)).1 (τ (bq s a)).2 j h
    unfold cf4 at *; rw [h, Function.update_self]
    refine Eq.trans ?_ k
    unfold fz
    by_cases e : j = tri (md s a)
    · subst e; rw [Function.update_self, ite_eq_left rfl]; rfl
    · rw [Function.update_of_ne e, ite_eq_right e, h]
  · have e : j ≠ tri (md s a) := fun e => h (by rw [e]; rfl)
    unfold fz cf4; rw [Function.update_of_ne e, Function.update_of_ne h]

/-- Exponent of one operator on block states. -/
def eo (s : Fin 16) (a : Fin 3) (τ : Fin 4 → B2) : ZMod 4 :=
  Uf (mo s a) (τ (bq s a)) + dbl (oc (mo s a) (τ (bq s a)) * (s.val % 2 : ℕ)) + (s.val % 2 : ℕ) + dbl (∑ b, if b < bq s a then pt (τ b) else 0)
def ft (s : Fin 16) (a : Fin 3) (τ : Fin 4 → B2) : Fin 4 → B2 := Function.update τ (bq s a) (fm (mo s a) (τ (bq s a)))
/-- **Two operators on a block configuration.** -/
theorem pair_Eb (x y : Fin 16 × Fin 3) (τ : Fin 4 → B2) :
    (2 : ℂ) • th x (th y (Eb τ)) = ip (eo y.1 y.2 τ + eo x.1 x.2 (ft y.1 y.2 τ)) • Eb (ft x.1 x.2 (ft y.1 y.2 τ)) := by
  unfold Eb
  rw [pair_ew, fz_cf4, ee_cf4, ee_cf4, fz_cf4]; rfl

#print axioms ee_cf4
#print axioms pair_Eb
end
end FCP.BlockForm
