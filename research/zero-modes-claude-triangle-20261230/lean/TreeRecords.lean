import TensorTree
import SeedSquares

/-! LOCAL CANDIDATE, not qualified. Reading a sector tree back as sparse mask records.

`flat as m e g t acc` lists the records (packed mask, integer value) of the sector tree `t` with scale `g`, the
gauge evaluated with the 78 inverted pairs; it returns `none` if a gauge phase were not real.
`vec F = Σ_z F(z) ew z` is the packed vector of an integer function; it is an isometric image (`vec_norm`) and
carries `opL X` to the literal field (`vec_field`). `flat_vec`: the records are the coordinates of `vec`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

namespace FCP.TreeRecords
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.PackedColumns FCP.TriangleGauge FCP.TensorTree
open FCP.BFSSFixed52 FCP.ListSquares FCP.BFSSSU2GaugeG1A
open Finset
open scoped InnerProductSpace

/-! ### Vectors from integer functions -/
noncomputable section
section Generic
variable {ι : Type*} [Fintype ι] {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- `Σ_z F(z) e_z`. -/
def vecG (e : ι → W) (F : ι → ℤ) : W := ∑ z, (F z : ℂ) • e z

theorem vecG_add (e : ι → W) (F G : ι → ℤ) : vecG e (fun z => F z + G z) = vecG e F + vecG e G := by
  unfold vecG; rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by rw [Int.cast_add, add_smul]
theorem vecG_smul (e : ι → W) (g : ℤ) (F : ι → ℤ) : vecG e (fun z => g * F z) = (g : ℂ) • vecG e F := by
  unfold vecG; rw [smul_sum]; exact sum_congr rfl fun z _ => by rw [Int.cast_mul, mul_smul]
theorem vecG_zero (e : ι → W) : vecG e (fun _ => 0) = 0 := sum_eq_zero fun z _ => by rw [Int.cast_zero, zero_smul]
theorem vecG_single [DecidableEq ι] (e : ι → W) (z : ι) (v : ℤ) : vecG e (fun w => if w = z then v else 0) = (v : ℂ) • e z := by
  unfold vecG
  refine (sum_eq_single z (fun w _ h => ?_) (fun h => absurd (mem_univ z) h)).trans ?_
  · dsimp only; rw [ite_eq_right h, Int.cast_zero, zero_smul]
  · dsimp only; rw [ite_eq_left rfl]
theorem vecG_map (L : W → W') (ha : ∀ a b, L (a + b) = L a + L b) (hs : ∀ (c : ℂ) a, L (c • a) = c • L a) (e : ι → W) (F : ι → ℤ) :
    L (vecG e F) = vecG (fun z => L (e z)) F := by
  let M : W →ₗ[ℂ] W' := ⟨⟨L, ha⟩, hs⟩
  change M (∑ z, (F z : ℂ) • e z) = ∑ z, (F z : ℂ) • M (e z)
  rw [map_sum]; exact sum_congr rfl fun z _ => map_smul _ _ _
end Generic

theorem vecG_field {W : Type*} [AddCommGroup W] [Module ℂ W] (K : Fin 3 → W →ₗ[ℂ] W) (e : Cfg → W)
    (hK : ∀ x z, K x (e z) = ∑ j, (2 * (ell x (z j) : ℂ)) • e (mv x j z)) (X : Fin 3 → ℤ) (F : Cfg → ℤ) :
    ∑ x, (X x : ℂ) • K x (vecG e F) = (2 : ℂ) • vecG e (opL X F) := by
  have h (x : Fin 3) : K x (vecG e F) = ∑ w, ∑ j, (2 * (ell x (w j) : ℂ) * F (mv x j w)) • e w := by
    unfold vecG
    rw [map_sum]
    simp only [map_smul, hK, smul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset Cfg))]
    refine sum_congr rfl fun j _ => ?_
    rw [← (show Function.Involutive (mv x j) from mv_mv x j).bijective.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    have e : ell x (mv x j w j) = ell x (w j) := by unfold mv; rw [Function.update_self, ell_fl]
    rw [mv_mv, e, smul_smul]; congr 1; ring
  simp only [h, smul_sum]
  rw [sum_comm]
  unfold vecG; rw [smul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [smul_smul, ← sum_smul]
  congr 1
  unfold opL tr
  push_cast
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem vecG_norm {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {u e : ι → W} (o : Orthonormal ℂ u) {c : ι → ℂ}
    (hc : ∀ z, ‖c z‖ = 1) (he : ∀ z, e z = c z • u z) (F : ι → ℤ) : ‖vecG e F‖ ^ 2 = ((∑ z, F z * F z : ℤ) : ℝ) := by
  have h : vecG e F = ∑ z, ((F z : ℂ) * c z) • u z := sum_congr rfl fun z _ => by rw [he, smul_smul]
  have k : ((‖vecG e F‖ ^ 2 : ℝ) : ℂ) = ⟪vecG e F, vecG e F⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [k, h, o.inner_sum]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.conj_mul', norm_mul, hc, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  push_cast; ring

/-- The packed vector of an integer function. -/
def vec (F : Cfg → ℤ) : PackedCoordinates := vecG ew F
/-- The same in the original carrier. -/
def ew' (z : Cfg) : Fermion 2 := packedCarrier (ew z)

/-- **The literal field carries `F` to `2 opL X F`.** -/
theorem vec_field (X : Fin 3 → ℤ) (F : Cfg → ℤ) :
    ∑ x, (X x : ℂ) • originalTrialK pairedAlgebraData x (sp x) (vecG ew' F) = (2 : ℂ) • vecG ew' (opL X F) := by
  refine vecG_field (fun x => (originalTrialK pairedAlgebraData x (sp x)).toLinearMap) ew' (fun x z => ?_) X F
  change originalTrialK pairedAlgebraData x (sp x) (packedCarrier (ew z)) = _
  rw [packK_literal, field_column, map_sum]
  exact sum_congr rfl fun j _ => map_smul _ _ _

theorem mk_inj {z w : Cfg} (h : mk z = mk w) : z = w := by
  have b : ∀ s t : Fin 8, (∀ y, b3 s y = b3 t y) → s = t := by decide +kernel
  funext j
  refine b _ _ fun y => ?_
  have e := congrFun ((mk_bits z).symm.trans ((congrArg bits h).trans (mk_bits w))) (vt j y)
  unfold bz at e; rwa [(tri_vt j y).1, (tri_vt j y).2] at e

theorem single_orth {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} {f : ι → n} (hf : Function.Injective f) :
    Orthonormal ℂ fun z => (EuclideanSpace.single (f z) (1 : ℂ)) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := n)).comp f hf

theorem norm_gen {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] {f : ι → n} (hf : Function.Injective f) {c : ι → ℂ} (hc : ∀ z, ‖c z‖ = 1) (F : ι → ℤ) :
    ‖vecG (fun z => c z • (EuclideanSpace.single (f z) (1 : ℂ))) F‖ ^ 2 = ((∑ z, F z * F z : ℤ) : ℝ) :=
  vecG_norm (u := fun z => EuclideanSpace.single (f z) (1 : ℂ)) (single_orth hf) (c := c) hc (fun _ => rfl) F
theorem vec_add3 (F G H : Cfg → ℤ) : vec (fun w => F w + G w + H w) = vec F + vec G + vec H := by
  unfold vec; rw [← vecG_add, ← vecG_add]

theorem mk_injective : Function.Injective mk := fun _ _ h => mk_inj h
/- The next three definitions are named on purpose: with a lambda in place of `gz` the kernel unfolds `2^24`. -/
def gz (z : Cfg) : ℂ := ip (om z)
theorem gz_norm (z : Cfg) : ‖gz z‖ = 1 := ip_norm (om z)
def vN {N : ℕ} (f : Cfg → Fin N) (F : Cfg → ℤ) : EuclideanSpace ℂ (Fin N) := vecG (fun z => gz z • (EuclideanSpace.single (f z) (1 : ℂ))) F
theorem vN_norm {N : ℕ} (f : Cfg → Fin N) (hf : Function.Injective f) (F : Cfg → ℤ) : ‖vN f F‖ ^ 2 = ((∑ z, F z * F z : ℤ) : ℝ) := norm_gen hf gz_norm F
theorem vN_vec (F : Cfg → ℤ) : vN mk F = vec F := rfl
theorem vec_norm (F : Cfg → ℤ) : ‖vec F‖ ^ 2 = ((∑ z, F z * F z : ℤ) : ℝ) := by
  rw [← vN_vec]; exact vN_norm mk mk_injective F

theorem vec_carrier (F : Cfg → ℤ) : packedCarrier (vec F) = vecG ew' F := 
  vecG_map (fun a => packedCarrier a) (fun a b => map_add packedCarrier a b) (fun c a => map_smul packedCarrier c a) ew F

/-- **Norms are preserved.** -/
theorem vec_norm' (F : Cfg → ℤ) : ‖vecG ew' F‖ ^ 2 = ((∑ z, F z * F z : ℤ) : ℝ) := by
  rw [← vec_carrier, packedCarrier_norm, vec_norm]
end

/-! ### The records -/

/-- Parity of the lowest 24 bits. -/
def P (x : ℕ) : Bool :=
  let a := Nat.xor x (Nat.shiftRight x 12)
  let b := Nat.xor a (Nat.shiftRight a 6)
  let c := Nat.xor b (Nat.shiftRight b 3)
  let d := Nat.xor c (Nat.xor (Nat.shiftRight c 1) (Nat.shiftRight c 2))
  Nat.beq (Nat.mod d 2) 1
def tb (m k : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1
theorem tb_eq (m k : ℕ) : tb m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold tb
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, decide_eq_true_iff])

def b2 (b : Bool) : ZMod 2 := if b then 1 else 0
theorem b2_xor : ∀ a b, b2 (a ^^ b) = b2 a + b2 b := by decide
theorem b2_and : ∀ a b, b2 (a && b) = b2 a * b2 b := by decide

theorem P_eq (x : ℕ) : b2 (P x) = ∑ k : Fin 24, b2 (x.testBit k.val) := by
  have h : P x = ((((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) ^^^ ((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) >>> 3) ^^^
      ((((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) ^^^ ((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) >>> 3) >>> 1 ^^^
        (((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) ^^^ ((x ^^^ x >>> 12) ^^^ (x ^^^ x >>> 12) >>> 6) >>> 3) >>> 2)).testBit 0 := (tb_eq _ 0)
  rw [h]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, b2_xor, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Nat.reduceAdd, univ_eq_empty, sum_empty]
  abel

/-- Rows of the inverted pairs, as masks. -/
def rows : List (ℕ × ℕ) := [(0, 0), (1, 24576), (2, 24576), (3, 28672), (4, 225280), (5, 225280), (6, 258048), (7, 1830912), (8, 1830912), (9, 2093056), (10, 14675968), (11, 14675968), (12, 24576), (13, 0), (14, 0), (15, 196608), (16, 0), (17, 0), (18, 1572864), (19, 0), (20, 0), (21, 12582912), (22, 0), (23, 0)]
theorem rows_eq : rows = (List.finRange 24).map fun i => (i.val, ((List.finRange 24).map fun k => if inv i k = 1 then 2 ^ k.val else 0).sum) := by decide +kernel
theorem rows_bit : ∀ i k : Fin 24, ((rows.getD i.val (0, 0)).2).testBit k.val = decide (inv i k = 1) := by decide +kernel
theorem rows_fst : ∀ i : Fin 24, (rows.getD i.val (0, 0)).1 = i.val := by decide +kernel

def Qp (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | r :: L => match tb m r.1 with
    | true => xor (P (Nat.land m r.2)) (Qp m L)
    | false => Qp m L

theorem Qp_sum (m : ℕ) : ∀ L : List (ℕ × ℕ), b2 (Qp m L) = (L.map fun r => b2 (m.testBit r.1) * b2 (P (m &&& r.2))).sum
  | [] => rfl
  | r :: L => by
    rw [List.map_cons, List.sum_cons, ← Qp_sum m L, ← tb_eq]
    have e : Qp m (r :: L) = match tb m r.1 with
      | true => xor (P (Nat.land m r.2)) (Qp m L)
      | false => Qp m L := rfl
    rw [e]
    cases tb m r.1
    · change b2 (Qp m L) = 0 * _ + _; rw [zero_mul, zero_add]
    · change b2 (xor _ _) = 1 * _ + _; rw [b2_xor, one_mul]; rfl

theorem Qp_quad (z : Cfg) : b2 (Qp (nm z) rows) = quad (bz z) := by
  have hb (k : Fin 24) : b2 ((nm z).testBit k.val) = bz z k := congrFun (mk_bits z) k
  have hi (i k : Fin 24) : b2 (decide (inv i k = 1)) = inv i k := by revert i k; decide +kernel
  have hr : rows = (List.finRange 24).map fun i => rows.getD i.val (0, 0) := by decide +kernel
  rw [Qp_sum, hr, List.map_map]
  unfold quad
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  change b2 ((nm z).testBit (rows.getD i.val (0, 0)).1) * b2 (P (nm z &&& (rows.getD i.val (0, 0)).2)) = _
  rw [rows_fst, P_eq, hb, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.testBit_and, rows_bit, b2_and, hb, hi]; ring

/-- Mask and phase of the local states, by triangle, kind and label. -/
def nd (j : Fin 8) (s : Bool) (q : Fin 3) : ℕ × ℕ := (sm j (st s q), (ph j (st s q)).val)
/-- The same as a table: triangle, then one particle or two, then label. -/
def ndT : List (List (ℕ × ℕ)) := [[(1, 0), (8192, 0), (16384, 1), (24576, 0), (16385, 2), (8193, 3)],
  [(4096, 0), (2, 2), (4, 1), (6, 0), (4100, 2), (4098, 1)],
  [(8, 0), (65536, 0), (131072, 1), (196608, 0), (131080, 2), (65544, 3)],
  [(32768, 0), (16, 2), (32, 1), (48, 0), (32800, 2), (32784, 1)],
  [(64, 0), (524288, 0), (1048576, 1), (1572864, 0), (1048640, 2), (524352, 3)],
  [(262144, 0), (128, 2), (256, 1), (384, 0), (262400, 2), (262272, 1)],
  [(512, 0), (4194304, 0), (8388608, 1), (12582912, 0), (8389120, 2), (4194816, 3)],
  [(2097152, 0), (1024, 2), (2048, 1), (3072, 0), (2099200, 2), (2098176, 1)]]
def nk (j : Fin 8) (s : Bool) (q : ℕ) : ℕ × ℕ := (ndT.getD j.val []).getD (Nat.add q (bif s then 0 else 3)) (0, 0)
theorem ndT_eq : ∀ j s (q : Fin 3), nk j s q.val = nd j s q := by decide +kernel

/-- A value with its gauge sign. -/
def sg (e : ℕ) (v : ℤ) : Option ℤ := match Nat.mod e 4 with
  | 0 => some v
  | 2 => some (Int.neg v)
  | _ => none

def flat : Act → ℕ → ℕ → ℤ → T → List (ℕ × ℤ) → Option (List (ℕ × ℤ))
  | [], m, e, g, .l v, acc => match sg (Nat.add e (bif Qp m rows then 2 else 0)) (Int.mul g v) with
    | some r => some ((m, r) :: acc)
    | none => none
  | (j, s) :: as, m, e, g, .n a b c, acc =>
    (flat as (Nat.lor m (nk j s 2).1) (Nat.add e (nk j s 2).2) g c acc).bind fun r =>
      (flat as (Nat.lor m (nk j s 1).1) (Nat.add e (nk j s 1).2) g b r).bind fun r' => flat as (Nat.lor m (nk j s 0).1) (Nat.add e (nk j s 0).2) g a r'
  | _, _, _, _, .z, acc => some acc
  | _, _, _, _, _, _ => none

theorem flat_node (j s as m e g a b c acc) : flat ((j, s) :: as) m e g (.n a b c) acc =
    ((flat as (m ||| (nd j s 2).1) (e + (nd j s 2).2) g c acc).bind fun r =>
      (flat as (m ||| (nd j s 1).1) (e + (nd j s 1).2) g b r).bind fun r' => flat as (m ||| (nd j s 0).1) (e + (nd j s 0).2) g a r') := by
  rw [← ndT_eq j s 2, ← ndT_eq j s 1, ← ndT_eq j s 0]; rfl

noncomputable section
/-- Records as a packed vector. -/
def emL (L : List (ℕ × ℤ)) : PackedCoordinates := WithLp.toLp 2 fun m => ((recordSum m.val L : ℤ) : ℂ)

theorem emL_cons (z : Cfg) (v : ℤ) (L : List (ℕ × ℤ)) : emL ((nm z, v) :: L) = (v : ℂ) • PackedColumns.em (mk z) + emL L := by
  ext m
  unfold emL PackedColumns.em
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, rs_cons, Int.cast_add, Int.cast_ite, Int.cast_zero, mul_ite, mul_one, mul_zero]
  have : (m.val = nm z) ↔ m = mk z := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [this]

theorem nm_update : ∀ (z : Cfg) (j t : Fin 8), z j = 0 → nm (Function.update z j t) = nm z ||| sm j t := fun z j t h => by
  have h0 : ∀ j, sm j 0 = 0 := by decide
  have u (k : Fin 8) : sm k (Function.update z j t k) = if k = j then sm j t else sm k (z k) := by
    by_cases e : k = j
    · subst e; rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne e, ite_eq_right e]
  have v (k : Fin 8) (e : k = j) : sm k (z k) = 0 := by rw [e, h, h0]
  unfold nm; simp only [u]
  generalize sm j t = a
  fin_cases j
  · rw [v 0 rfl]; simp; ac_rfl
  · rw [v 1 rfl]; simp; ac_rfl
  · rw [v 2 rfl]; simp; ac_rfl
  · rw [v 3 rfl]; simp; ac_rfl
  · rw [v 4 rfl]; simp; ac_rfl
  · rw [v 5 rfl]; simp; ac_rfl
  · rw [v 6 rfl]; simp; ac_rfl
  · rw [v 7 rfl]; simp
theorem ph_update (z : Cfg) (j t : Fin 8) (h : z j = 0) : ∑ i, ph i (Function.update z j t i) = ∑ i, ph i (z i) + ph j t := by
  have h0 : ∀ j, ph j 0 = 0 := by decide
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => ph i (z i)) (mem_univ j), Function.update_self]
  have : ∑ i ∈ univ.erase j, ph i (Function.update z j t i) = ∑ i ∈ univ.erase j, ph i (z i) :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [this, h, h0]; ring

theorem sg_spec (e : ℕ) (v r : ℤ) (h : sg e v = some r) : (v : ℂ) * ip (e : ZMod 4) = r := by
  have he : (e : ZMod 4) = ((e % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod e 4).symm
  have hl : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold sg at h
  change (match e % 4 with | 0 => some v | 2 => some (-v) | _ => none) = some r at h
  rw [he]
  generalize e % 4 = k at h hl
  interval_cases k
  · rw [← Option.some.inj h, Nat.cast_zero, ip_zero, mul_one]
  · exact absurd h (by simp)
  · rw [← Option.some.inj h, show ((2 : ℕ) : ZMod 4) = 2 from rfl, ip_two]; push_cast; ring
  · exact absurd h (by simp)

theorem flat_vec : ∀ (as : Act) (z : Cfg) (e : ℕ) (g : ℤ) (t : T) (acc R : List (ℕ × ℤ)), (as.map Prod.fst).Nodup → (∀ j ∈ as.map Prod.fst, z j = 0) →
    (e : ZMod 4) = ∑ i, ph i (z i) → flat as (nm z) e g t acc = some R → emL R = (g : ℂ) • vec (den as z t) + emL acc
  | [], z, e, g, .z, acc, R, _, _, _, h => by
    have h' : some acc = some R := h
    rw [← Option.some.inj h', show den [] z .z = fun _ => 0 from rfl, vec, vecG_zero, smul_zero, zero_add]
  | _ :: _, z, e, g, .z, acc, R, _, _, _, h => by
    have h' : some acc = some R := h
    rw [← Option.some.inj h', show ∀ as, den as z .z = fun _ => 0 from fun as => funext (den_z as z), vec, vecG_zero, smul_zero, zero_add]
  | [], z, e, g, .n _ _ _, _, _, _, _, _, h => absurd h (by simp [flat])
  | _ :: _, z, e, g, .l _, _, _, _, _, _, h => absurd h (by simp [flat])
  | [], z, e, g, .l v, acc, R, _, _, he, h => by
    unfold flat at h
    generalize hs : sg (Nat.add e (bif Qp (nm z) rows then 2 else 0)) (Int.mul g v) = o at h
    cases o with
    | none => exact absurd h (by simp)
    | some r =>
      have h' : some ((nm z, r) :: acc) = some R := h
      rw [← Option.some.inj h', emL_cons, show den [] z (.l v) = fun w => if w = z then v else 0 from rfl, vec, vecG_single, ew, smul_smul, smul_smul]
      congr 2
      have := sg_spec _ _ _ hs
      rw [← this]
      have q : ((Nat.add e (bif Qp (nm z) rows then 2 else 0) : ℕ) : ZMod 4) = om z := by
        change ((e + (bif Qp (nm z) rows then 2 else 0) : ℕ) : ZMod 4) = _
        rw [Nat.cast_add, he, om, ← Qp_quad]
        cases Qp (nm z) rows
        · change _ + 0 = 0 + _; ring
        · change _ + 2 = 2 + _; ring
      rw [q, show (Int.mul g v : ℤ) = g * v from rfl]; push_cast; ring
  | (j, s) :: as, z, e, g, .n a b c, acc, R, hn, hz, he, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have zj := hz j List.mem_cons_self
    have zs (q) : ∀ k ∈ as.map Prod.fst, Function.update z j (st s q) k = 0 := fun k hk => by
      rw [Function.update_of_ne (fun e => hn.1 (by rw [← e]; exact hk))]; exact hz k (List.mem_cons_of_mem _ hk)
    have es (q) : ((e + (nd j s q).2 : ℕ) : ZMod 4) = ∑ i, ph i (Function.update z j (st s q) i) := by
      rw [ph_update z j _ zj, Nat.cast_add, he]; congr 1
      change (((ph j (st s q)).val : ℕ) : ZMod 4) = _
      exact ZMod.natCast_zmod_val _
    have ms (q) : nm z ||| (nd j s q).1 = nm (Function.update z j (st s q)) := (nm_update z j _ zj).symm
    rw [flat_node, ms, ms, ms] at h
    obtain ⟨r, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', h2, h3⟩ := Option.bind_eq_some_iff.mp h
    rw [flat_vec as _ _ g a r' R hn.2 (zs 0) (es 0) h3, flat_vec as _ _ g b r r' hn.2 (zs 1) (es 1) h2, flat_vec as _ _ g c acc r hn.2 (zs 2) (es 2) h1]
    rw [show den ((j, s) :: as) z (.n a b c) = fun w => (den as (Function.update z j (st s 0)) a w + den as (Function.update z j (st s 1)) b w) + den as (Function.update z j (st s 2)) c w from rfl,
      vec_add3]
    simp only [smul_add]; abel

#print axioms vec_field
#print axioms vec_norm'
#print axioms flat_vec
end
end FCP.TreeRecords
