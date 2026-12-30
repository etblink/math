import PackedColumns

/-! LOCAL CANDIDATE, not qualified. The eight mode triangles and the gauge that makes the literal diagonal field
one local operator, repeated eight times.

The field is `a K_{8,0} + b K_{7,1} + c K_{0,2}`. Triangle `j` consists of the modes `vt j x`, `x` the axis of the
opposite edge. A configuration is `z : Fin 8 → Fin 8`; bit `x` of `z j` is the occupation of `vt j x`. The basis
vector `ew z` is the packed basis vector of the mask of `z`, times `i^(om z)`; `om` contains twice the
reordering form `quad` (number of occupied inverted pairs) and a local phase `ph j (z j)`.

* `quad_flip`: the reordering form changes by an affine function under a hop;
* `coef_out`: for each of the 48 literal terms, the total linear form has no coefficient outside its triangle;
* `local_terms`: on each triangle, the two literal terms of an edge cancel on equal occupations and give the
  real sign `ell` on unequal ones;
* **`field_column`**: `K_x (ew z) = 2 Σ_j ell x (z j) · ew (z with the edge x of triangle j flipped)`, all `z`.

`ell x t` is `0` if the two bits of the edge agree, else `-1` or `1` as the third bit is occupied or not. This is
`H` on one particle and `-H` on two particles in the Project Lead's note. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

namespace FCP.TriangleGauge
noncomputable section
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.PackedColumns
open FCP.ChargeProjectors (tg sg)
open Finset

/-! ### Tables -/

/-- Mode of triangle `j` opposite to the edge of axis `x`. -/
def vt : Fin 8 → Fin 3 → Fin 24 := ![![0, 13, 14], ![12, 1, 2], ![3, 16, 17], ![15, 4, 5], ![6, 19, 20], ![18, 7, 8], ![9, 22, 23], ![21, 10, 11]]
def tri : Fin 24 → Fin 8 := ![0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 1, 0, 0, 3, 2, 2, 5, 4, 4, 7, 6, 6]
def ps : Fin 24 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- Position of a mode in the order by triangles. -/
def pos : Fin 24 → ℕ := ![0, 3, 4, 6, 9, 10, 12, 15, 16, 18, 21, 22, 5, 1, 2, 11, 7, 8, 17, 13, 14, 23, 19, 20]
/-- Local phases. -/
def ph : Fin 8 → Fin 8 → ZMod 4 := ![![0, 0, 0, 3, 1, 2, 0, 0], ![0, 0, 2, 1, 1, 2, 0, 0], ![0, 0, 0, 3, 1, 2, 0, 0], ![0, 0, 2, 1, 1, 2, 0, 0], ![0, 0, 0, 3, 1, 2, 0, 0], ![0, 0, 2, 1, 1, 2, 0, 0], ![0, 0, 0, 3, 1, 2, 0, 0], ![0, 0, 2, 1, 1, 2, 0, 0]]
/-- Spatial label of the axis; the colour is `x`. -/
def sp : Fin 3 → Fin 9 := ![8, 7, 0]
/-- The two spin labels of the edge `x` of triangle `j`. -/
def spin : Fin 3 → Fin 8 → Fin 2 → Fin 16 :=
  ![![![8, 9], ![0, 1], ![10, 11], ![2, 3], ![12, 13], ![4, 5], ![14, 15], ![6, 7]],
    ![![8, 9], ![0, 1], ![10, 11], ![2, 3], ![12, 13], ![4, 5], ![14, 15], ![6, 7]],
    ![![0, 1], ![8, 9], ![2, 3], ![10, 11], ![4, 5], ![12, 13], ![6, 7], ![14, 15]]]

theorem vt_tri : ∀ k, vt (tri k) (ps k) = k := by decide
theorem tri_vt : ∀ j x, tri (vt j x) = j ∧ ps (vt j x) = x := by decide
theorem spin_bij (x : Fin 3) : Function.Bijective fun p : Fin 8 × Fin 2 => spin x p.1 p.2 := by
  revert x; decide +kernel

/-! ### The reordering form -/

/-- Inverted pairs of the two mode orders. -/
def inv (i k : Fin 24) : ZMod 2 := if i.val < k.val ∧ pos k < pos i then 1 else 0
def quad (b : Fin 24 → ZMod 2) : ZMod 2 := ∑ i, ∑ k, inv i k * (b i * b k)
def polar (f : Fin 24 → ZMod 2) (i : Fin 24) : ZMod 2 := ∑ k, (inv i k + inv k i) * f k

theorem form_add {ι R : Type*} [Fintype ι] [CommRing R] (w : ι → ι → R) (b f : ι → R) :
    ∑ i, ∑ k, w i k * ((b i + f i) * (b k + f k)) = ∑ i, ∑ k, w i k * (b i * b k) + ∑ i, b i * ∑ k, (w i k + w k i) * f k + ∑ i, ∑ k, w i k * (f i * f k) := by
  have e : ∑ i, b i * ∑ k, (w i k + w k i) * f k = ∑ i, ∑ k, w i k * (b i * f k) + ∑ i, ∑ k, w i k * (f i * b k) := by
    rw [sum_comm (f := fun i k => w i k * (f i * b k)), ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]; simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem quad_add (b f : Fin 24 → ZMod 2) : quad (fun k => b k + f k) = quad b + ∑ i, b i * polar f i + quad f := form_add inv b f

theorem low_flip (b : Fin 24 → ZMod 2) (i : Fin 24) (j : ℕ) : low (flp b i) j = low b j + if i.val < j then 1 else 0 := by
  unfold low flp
  have : ∀ k : Fin 24, (if k.val < j then b k + (if k = i then 1 else 0) else 0) = (if k.val < j then b k else 0) + if k = i then (if i.val < j then 1 else 0) else 0 := fun k => by
    by_cases h : k = i
    · subst h; split_ifs <;> simp
    · simp only [ite_eq_right h, add_zero]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The two flipped modes of a literal term, first and second. -/
def m1 (x : Fin 3) (s : Fin 16) : Fin 24 := md (tg (sp x) s) (x + 2)
def m2 (x : Fin 3) (s : Fin 16) : Fin 24 := md s (x + 1)
def hop (x : Fin 3) (s : Fin 16) (k : Fin 24) : ZMod 2 := (if k = m1 x s then 1 else 0) + if k = m2 x s then 1 else 0
/-- Upper ends of the two parity strings. -/
def e1 (x : Fin 3) (s : Fin 16) : ℕ := (m1 x s).val + (tg (sp x) s).val % 2
def e2 (x : Fin 3) (s : Fin 16) : ℕ := (m2 x s).val + s.val % 2

/-- Linear and constant part of the mask-dependent parity of a term, reordering included. -/
def coef (x : Fin 3) (s : Fin 16) (i : Fin 24) : ZMod 2 := polar (hop x s) i + (if i.val < e1 x s then 1 else 0) + if i.val < e2 x s then 1 else 0
def cst (x : Fin 3) (s : Fin 16) : ZMod 2 := quad (hop x s) + if (m1 x s).val < e2 x s then 1 else 0
/-- Constant part of the phase. -/
def c4 (x : Fin 3) (s : Fin 16) : ZMod 4 := 1 + sgx (sp x) s + ((tg (sp x) s).val % 2 : ℕ) + (s.val % 2 : ℕ)

theorem flip_two (x : Fin 3) (s : Fin 16) (b : Fin 24 → ZMod 2) : flp (flp b (m1 x s)) (m2 x s) = fun k => b k + hop x s k := by
  funext k; unfold flp hop; ring

theorem low_sum (b : Fin 24 → ZMod 2) (j : ℕ) : low b j = ∑ i, b i * if i.val < j then 1 else 0 := by
  unfold low; exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **The exponent of a literal term, with the reordering form.** -/
theorem expo_affine (x : Fin 3) (s : Fin 16) (b : Fin 24 → ZMod 2) :
    dbl (quad b) + expo x (sp x) s b = dbl (∑ i, b i * coef x s i + cst x s) + c4 x s + dbl (quad (flp (flp b (m1 x s)) (m2 x s))) := by
  have t : ∀ y : ZMod 2, y + y = 0 := by decide
  have a : expo x (sp x) s b = c4 x s + dbl (low b (e1 x s) + (low b (e2 x s) + if (m1 x s).val < e2 x s then 1 else 0)) := by
    unfold expo ex1 c4
    rw [show md (tg (sp x) s) (x + 2) = m1 x s from rfl, show md s (x + 1) = m2 x s from rfl, low_flip]
    change 1 + sgx (sp x) s + (((tg (sp x) s).val % 2 : ℕ) + dbl (low b (e1 x s))) + ((s.val % 2 : ℕ) + dbl (low b (e2 x s) + if (m1 x s).val < e2 x s then 1 else 0)) = _
    rw [dbl_add (low b (e1 x s))]; ring
  rw [a, flip_two, quad_add]
  have e : ∑ i, b i * coef x s i = ∑ i, b i * polar (hop x s) i + low b (e1 x s) + low b (e2 x s) := by
    rw [low_sum, low_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold coef; ring
  rw [e]; unfold cst
  generalize ∑ i, b i * polar (hop x s) i = p
  generalize low b (e1 x s) = l1
  generalize low b (e2 x s) = l2
  generalize (if (m1 x s).val < e2 x s then (1 : ZMod 2) else 0) = l3
  generalize quad (hop x s) = q
  generalize quad b = r
  generalize c4 x s = c
  revert p l1 l2 l3 q r c; decide +kernel

/-! ### Finite checks on the tables -/

/-- **No coefficient outside the triangle**, all 48 literal terms. -/
theorem coef_out : ∀ x s i, tri i ≠ tri (m1 x s) → coef x s i = 0 := by decide +kernel
theorem ends_tri : ∀ x j r, tri (m1 x (spin x j r)) = j ∧ tri (m2 x (spin x j r)) = j := by decide +kernel

/-- Bit of a local state. -/
def b3 (t : Fin 8) (y : Fin 3) : ZMod 2 := if t.val.testBit y.val then 1 else 0
/-- Flip of the edge `x`. -/
def fl (x : Fin 3) (t : Fin 8) : Fin 8 := ⟨(t.val ^^^ (7 - 2 ^ x.val)) % 8, Nat.mod_lt _ (by norm_num)⟩
/-- The local amplitude, without the factor two. -/
def ell (x : Fin 3) (t : Fin 8) : ℤ := if b3 t (x + 1) = b3 t (x + 2) then 0 else if b3 t x = 1 then -1 else 1

theorem hop_local : ∀ x j r k t, tri k = j → b3 (fl x t) (ps k) = b3 t (ps k) + hop x (spin x j r) k := by decide +kernel
theorem hop_out : ∀ x j r k, tri k ≠ j → hop x (spin x j r) k = 0 := by decide +kernel

/-- Exponent of a literal term relative to the gauge, on a local state. -/
def loc (x : Fin 3) (j : Fin 8) (r : Fin 2) (t : Fin 8) : ZMod 4 :=
  dbl (∑ y, b3 t y * coef x (spin x j r) (vt j y) + cst x (spin x j r)) + c4 x (spin x j r) + ph j t - ph j (fl x t)

theorem local_terms : ∀ x j t, (ell x t = 0 ∧ loc x j 0 t = loc x j 1 t + 2) ∨ (ell x t = 1 ∧ loc x j 0 t = 0 ∧ loc x j 1 t = 0) ∨
    (ell x t = -1 ∧ loc x j 0 t = 2 ∧ loc x j 1 t = 2) := by decide +kernel

theorem pair_sum (x : Fin 3) (j t : Fin 8) : ip (loc x j 0 t) + ip (loc x j 1 t) = 2 * (ell x t : ℂ) := by
  rcases local_terms x j t with ⟨h, e⟩ | ⟨h, e, e'⟩ | ⟨h, e, e'⟩
  · rw [h, e, ip_add, ip_two]; push_cast; ring
  · rw [h, e, e', ip_zero]; norm_num
  · rw [h, e, e', ip_two]; norm_num

/-! ### Configurations and masks -/
abbrev Cfg := Fin 8 → Fin 8

def bz (z : Cfg) (k : Fin 24) : ZMod 2 := b3 (z (tri k)) (ps k)
/-- Mask of a local state. -/
def sm (j t : Fin 8) : ℕ := (if t.val.testBit 0 then 2 ^ (vt j 0).val else 0) ||| (if t.val.testBit 1 then 2 ^ (vt j 1).val else 0) ||| (if t.val.testBit 2 then 2 ^ (vt j 2).val else 0)
def nm (z : Cfg) : ℕ := sm 0 (z 0) ||| sm 1 (z 1) ||| sm 2 (z 2) ||| sm 3 (z 3) ||| sm 4 (z 4) ||| sm 5 (z 5) ||| sm 6 (z 6) ||| sm 7 (z 7)

theorem sm_bit : ∀ (j t : Fin 8) (k : Fin 24), (sm j t).testBit k.val = (decide (tri k = j) && t.val.testBit (ps k).val) := by decide +kernel
theorem sm_lt : ∀ j t, sm j t < 2 ^ 24 := by decide +kernel
theorem nm_lt (z : Cfg) : nm z < 2 ^ 24 := by
  unfold nm
  iterate 7 refine Nat.or_lt_two_pow ?_ (sm_lt _ _)
  exact sm_lt _ _
def mk (z : Cfg) : Fin (2 ^ 24) := ⟨nm z, nm_lt z⟩

theorem mk_bits (z : Cfg) : bits (mk z) = bz z := by
  funext k
  unfold bits bz b3
  have h : (mk z).val.testBit k.val = (z (tri k)).val.testBit (ps k).val := by
    change (nm z).testBit k.val = _
    unfold nm; simp only [Nat.testBit_or, sm_bit]
    generalize tri k = j
    revert j; intro j
    fin_cases j <;> simp
  rw [h]

theorem bits_inj {m n : Fin (2 ^ 24)} (h : bits m = bits n) : m = n := by
  apply decodeMask_injective
  ext k
  rw [mem_decodeMask, mem_decodeMask]
  have := congrFun h k
  unfold bits at this
  by_cases a : m.val.testBit k.val = true <;> by_cases b : n.val.testBit k.val = true <;> simp_all

/-- The hop on configurations. -/
def mv (x : Fin 3) (j : Fin 8) (z : Cfg) : Cfg := Function.update z j (fl x (z j))

theorem bz_mv (x : Fin 3) (j : Fin 8) (r : Fin 2) (z : Cfg) : bz (mv x j z) = fun k => bz z k + hop x (spin x j r) k := by
  funext k
  unfold bz mv
  by_cases h : tri k = j
  · rw [h, Function.update_self]; exact hop_local x j r k (z j) h
  · rw [Function.update_of_ne h, hop_out x j r k h, add_zero]

theorem mk_mv (x : Fin 3) (j : Fin 8) (r : Fin 2) (z : Cfg) :
    xorMask (xorMask (mk z) (m1 x (spin x j r))) (m2 x (spin x j r)) = mk (mv x j z) :=
  bits_inj (by rw [bits_xor, bits_xor, mk_bits, mk_bits, flip_two, bz_mv x j r])

/-- Exponent of the gauge. -/
def om (z : Cfg) : ZMod 4 := dbl (quad (bz z)) + ∑ j, ph j (z j)
/-- The gauged basis vector. -/
def ew (z : Cfg) : PackedCoordinates := ip (om z) • em (mk z)

theorem sum_ph (x : Fin 3) (j : Fin 8) (z : Cfg) : ∑ i, ph i (mv x j z i) = ∑ i, ph i (z i) - ph j (z j) + ph j (fl x (z j)) := by
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => ph i (z i)) (mem_univ j)]
  have : ∑ i ∈ univ.erase j, ph i (mv x j z i) = ∑ i ∈ univ.erase j, ph i (z i) :=
    sum_congr rfl fun i hi => by unfold mv; rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [this]; unfold mv; rw [Function.update_self]; ring

/-- The linear form sees only the triangle. -/
theorem lin_local (x : Fin 3) (j : Fin 8) (r : Fin 2) (z : Cfg) :
    ∑ i, bz z i * coef x (spin x j r) i = ∑ y, b3 (z j) y * coef x (spin x j r) (vt j y) := by
  have hj := (ends_tri x j r).1
  rw [← sum_subset (s₁ := univ.image (vt j)) (subset_univ _) fun i _ hi => ?_]
  · rw [sum_image fun a _ b _ h => by rw [← (tri_vt j a).2, h, (tri_vt j b).2]]
    refine sum_congr rfl fun y _ => ?_
    unfold bz; rw [(tri_vt j y).1, (tri_vt j y).2]
  · rw [coef_out, mul_zero]
    rw [hj]; intro h
    exact hi (mem_image.mpr ⟨ps i, mem_univ _, by rw [← h, vt_tri]⟩)

theorem om_step (x : Fin 3) (j : Fin 8) (r : Fin 2) (z : Cfg) :
    om z + expo x (sp x) (spin x j r) (bz z) = loc x j r (z j) + om (mv x j z) := by
  have h := expo_affine x (spin x j r) (bz z)
  rw [flip_two, ← bz_mv x j r, lin_local] at h
  unfold om loc
  rw [sum_ph]
  linear_combination h

theorem packK_smul (a : Fin 3) (i : Fin 9) (w : ℂ) (c : PackedCoordinates) : packK a i (w • c) = w • packK a i c := by
  apply packedCarrier.injective
  rw [← packK_literal, map_smul, map_smul, packK_literal, map_smul]

/-- **The literal field in the gauged basis**, for every configuration. -/
theorem field_column (x : Fin 3) (z : Cfg) :
    packK x (sp x) (ew z) = ∑ j, (2 * (ell x (z j) : ℂ)) • ew (mv x j z) := by
  unfold ew
  rw [packK_smul, packK_column, smul_sum, ← (spin_bij x).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have t (r : Fin 2) : ip (om z) • ip (expo x (sp x) (spin x j r) (bits (mk z))) • em (xorMask (xorMask (mk z) (md (tg (sp x) (spin x j r)) (x + 2))) (md (spin x j r) (x + 1))) =
      (ip (loc x j r (z j)) * ip (om (mv x j z))) • em (mk (mv x j z)) := by
    rw [smul_smul, ← ip_add, mk_bits, om_step, ip_add]
    exact congrArg _ (congrArg em (mk_mv x j r z))
  rw [Fin.sum_univ_two, t, t, ← add_smul, ← add_mul, pair_sum, smul_smul]

#print axioms coef_out
#print axioms local_terms
#print axioms field_column

end
end FCP.TriangleGauge
