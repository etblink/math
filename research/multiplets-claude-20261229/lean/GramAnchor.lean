import GramHilbert

/-! LOCAL CANDIDATE, not qualified. The transverse Gram identity at an anchor, for any Hilbert space with three families of 16 anticommuting operators.

Data (`Anchor`): `θ s a` self-adjoint with the CAR; nine real symmetric Clifford matrices `γ`, `γ 8` diagonal with entries `ε`; the completeness identity of the
28 matrices `½(1+γ⁸)γ^iγ^j` on the plus eigenspace (a finite integer certificate for the literal matrices).

* `seed_transverse`: if the generators of the eight planes `(i,8)` annihilate `s`, so do those of all transverse planes; and
* `field_commutes`, `polynomial_kernel`: they annihilate every polynomial of the anchor field on `s`. No derivative and no point evaluation is needed.
* `single_colour`: on a lowest vector `Z` the generator of the remaining colour alone annihilates `Z`.
* `gram_identity`: `⟪v_ij, v_kl⟫ = 16 ‖Z‖² (δ_ik δ_jl − δ_il δ_jk)`, `v_ij = Σ_st Alt(γ⁸,γ^i,γ^j)_st θ⁰_s θ⁰_t Z`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.GramAnchor
noncomputable section
open Matrix Finset Complex Polynomial FCP.MixedAlgebra FCP.GramAlgebra FCP.GramHilbert

/-- A complex-linear map that commutes with a real-linear `Y` and kills `s` kills every real polynomial of `Y` on `s`. The real structure is arbitrary: on `Fermion 2` it is the one of
the product space, and identifying it with the restriction of scalars makes Lean unfold the dimension `2²⁴`. -/
theorem polynomial_kernel {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]
    (T : V →L[ℂ] V) (Y : V →L[ℝ] V) (com : ∀ v, T (Y v) = Y (T v)) {s : V} (hs : T s = 0) (q : ℝ[X]) : T (aeval Y q s) = 0 := by
  have hp : ∀ m : ℕ, T ((Y ^ m) s) = 0 := fun m => by
    induction m with
    | zero => exact hs
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, com, ih, map_zero]
  rw [aeval_eq_sum_range, _root_.sum_apply, map_sum]
  refine sum_eq_zero fun m _ => ?_
  rw [_root_.smul_apply, ← algebraMap_smul ℂ, map_smul, hp, smul_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The transverse axes. -/
abbrev up (i : Fin 8) : Fin 9 := i.castSucc
theorem up_ne (i : Fin 8) : up i ≠ 8 := Fin.castSucc_ne_last i
theorem up_inj {i j : Fin 8} : up i = up j ↔ i = j := Fin.castSucc_inj

structure Anchor (θ : Fin 16 → Fin 3 → H →L[ℂ] H) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (ε : Fin 16 → ℝ) (S : Finset (Fin 16)) : Prop where
  car : Car θ
  adj : ∀ s a x y, ⟪θ s a x, y⟫ = ⟪x, θ s a y⟫
  sym : ∀ i, (γ i)ᵀ = γ i
  real : ∀ i, IsReal (γ i)
  cliff : ∀ i j, γ i * γ j + γ j * γ i = (if i = j then (2 : ℂ) else 0) • 1
  sq : ∀ s, ε s * ε s = 1
  diag : γ 8 = Matrix.diagonal fun s => (ε s : ℂ)
  card : S.card = 8
  frame : ∀ a b e f, ∑ p : Fin 8 × Fin 8, (if p.1 = p.2 then (0 : Matrix (Fin 16) (Fin 16) ℂ) else (1 / 2 : ℂ) • ((1 + γ 8) * (γ (up p.1) * γ (up p.2)))) a b *
      (if p.1 = p.2 then (0 : Matrix (Fin 16) (Fin 16) ℂ) else (1 / 2 : ℂ) • ((1 + γ 8) * (γ (up p.1) * γ (up p.2)))) e f =
    if a ∈ S ∧ b ∈ S then 8 * ((if e = a then 1 else 0) * (if f = b then 1 else 0) - (if f = a then 1 else 0) * (if e = b then 1 else 0)) else 0

section Matrices
variable {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ}

theorem isReal_mul {A B : Matrix (Fin 16) (Fin 16) ℂ} (h : IsReal A) (k : IsReal B) : IsReal (A * B) := fun a b => by
  rw [Matrix.mul_apply, map_sum]; exact sum_congr rfl fun c _ => by rw [map_mul, h, k]

variable (cl : ∀ i j, γ i * γ j + γ j * γ i = (if i = j then (2 : ℂ) else 0) • 1)
include cl

theorem anti {i j : Fin 9} (h : i ≠ j) : γ i * γ j = -(γ j * γ i) := by
  have := cl i j
  rw [ite_eq_right h, zero_smul] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `[γ^iγ^j, γ^k] = 2δ_jk γ^i − 2δ_ik γ^j`. -/
theorem rotate (i j k : Fin 9) : γ i * γ j * γ k - γ k * (γ i * γ j) = (if k = j then (2 : ℂ) • γ i else 0) - (if k = i then (2 : ℂ) • γ j else 0) := by
  have h1 : γ j * γ k = (if k = j then (2 : ℂ) else 0) • 1 - γ k * γ j := by rw [eq_sub_iff_add_eq, cl]; simp only [eq_comm]
  have h2 : γ i * γ k = (if k = i then (2 : ℂ) else 0) • 1 - γ k * γ i := by rw [eq_sub_iff_add_eq, cl]; simp only [eq_comm]
  rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.sub_mul]
  have s1 : ∀ (P : Prop) [Decidable P], γ i * ((if P then (2 : ℂ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℂ)) = if P then (2 : ℂ) • γ i else 0 := fun P _ => by
    rw [mul_smul_comm, Matrix.mul_one, ite_smul, zero_smul]
  have s2 : ∀ (P : Prop) [Decidable P], ((if P then (2 : ℂ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℂ)) * γ j = if P then (2 : ℂ) • γ j else 0 := fun P _ => by
    rw [smul_mul_assoc, Matrix.one_mul, ite_smul, zero_smul]
  rw [s1, s2, Matrix.mul_assoc (γ k)]
  abel

/-- For different axes `Alt` is the ordered product. -/
theorem alt3_distinct {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : alt3 (γ i) (γ j) (γ k) = γ i * (γ j * γ k) := by
  have a1 := anti cl hij
  have a2 := anti cl hik
  have a3 := anti cl hjk
  have e1 : γ j * γ k * γ i = γ i * (γ j * γ k) := by
    rw [Matrix.mul_assoc, ← neg_neg (γ k * γ i), ← a2, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.neg_mul, ← neg_neg (γ j * γ i), ← a1, neg_neg, Matrix.mul_assoc]
  have e2 : γ k * γ i * γ j = γ i * (γ j * γ k) := by
    rw [← neg_neg (γ k * γ i), ← a2, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_neg, ← a3]
  have e3 : γ j * γ i * γ k = -(γ i * (γ j * γ k)) := by rw [← neg_neg (γ j * γ i), ← a1, Matrix.neg_mul, Matrix.mul_assoc]
  have e4 : γ i * γ k * γ j = -(γ i * (γ j * γ k)) := by rw [Matrix.mul_assoc, ← Matrix.mul_neg, a3, neg_neg]
  have e5 : γ k * γ j * γ i = -(γ i * (γ j * γ k)) := by rw [← e1, a3, Matrix.neg_mul, neg_neg]
  unfold alt3
  rw [e1, e2, e3, e4, e5, Matrix.mul_assoc]; module
omit cl in
theorem alt3_second (a x y c : Matrix (Fin 16) (Fin 16) ℂ) (P Q : Prop) [Decidable P] [Decidable Q] :
    alt3 a ((if P then (2 : ℂ) • x else 0) - if Q then (2 : ℂ) • y else 0) c = (if P then (2 : ℂ) else 0) • alt3 a x c - (if Q then (2 : ℂ) else 0) • alt3 a y c := by
  have e : ∀ r t : ℂ, alt3 a (r • x - t • y) c = r • alt3 a x c - t • alt3 a y c := fun r t => by
    unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_sub, Matrix.sub_mul]; module
  rw [← e]; congr 1; split_ifs <;> simp

omit cl in
theorem alt3_third (a x y c : Matrix (Fin 16) (Fin 16) ℂ) (P Q : Prop) [Decidable P] [Decidable Q] :
    alt3 a c ((if P then (2 : ℂ) • x else 0) - if Q then (2 : ℂ) • y else 0) = (if P then (2 : ℂ) else 0) • alt3 a c x - (if Q then (2 : ℂ) else 0) • alt3 a c y := by
  have e : ∀ r t : ℂ, alt3 a c (r • x - t • y) = r • alt3 a c x - t • alt3 a c y := fun r t => by
    unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_sub, Matrix.sub_mul]; module
  rw [← e]; congr 1; split_ifs <;> simp

/-- `[γ^iγ^j, Alt(γ⁸,γ^k,γ^l)]` for transverse axes: the index pair `(k,l)` is rotated. -/
theorem bracket_triple (i j k l : Fin 8) : γ (up i) * γ (up j) * alt3 (γ 8) (γ (up k)) (γ (up l)) - alt3 (γ 8) (γ (up k)) (γ (up l)) * (γ (up i) * γ (up j)) =
    ((if k = j then (2 : ℂ) else 0) • alt3 (γ 8) (γ (up i)) (γ (up l)) - (if k = i then (2 : ℂ) else 0) • alt3 (γ 8) (γ (up j)) (γ (up l))) +
      ((if l = j then (2 : ℂ) else 0) • alt3 (γ 8) (γ (up k)) (γ (up i)) - (if l = i then (2 : ℂ) else 0) • alt3 (γ 8) (γ (up k)) (γ (up j))) := by
  have z1 : ∀ b c : Matrix (Fin 16) (Fin 16) ℂ, alt3 (0 - 0) b c = 0 := fun b c => by unfold alt3; simp
  rw [der_alt3, rotate cl, rotate cl, rotate cl, ite_eq_right (up_ne j).symm, ite_eq_right (up_ne i).symm, z1, zero_add]
  simp only [up_inj]
  rw [alt3_second, alt3_third]
end Matrices

variable {θ : Fin 16 → Fin 3 → H →L[ℂ] H} {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ} {ε : Fin 16 → ℝ} {S : Finset (Fin 16)}

namespace Anchor
variable (h : Anchor θ γ ε S)
include h

theorem prod_skew {i j : Fin 9} (hij : i ≠ j) : (γ i * γ j)ᵀ = -(γ i * γ j) := by
  rw [transpose_mul, h.sym, h.sym]; exact anti h.cliff hij.symm

/-! ### The annihilation conditions. -/

/-- `[γ^iγ⁸, γ^jγ⁸] = −2γ^iγ^j`: the eight planes generate the transverse ones. -/
theorem seed_transverse {s : H} (hs : ∀ i : Fin 8, total θ (γ (up i) * γ 8) s = 0) {i j : Fin 8} (hij : i ≠ j) : total θ (γ (up i) * γ (up j)) s = 0 := by
  have c := congrArg (fun T : H →L[ℂ] H => T s) (total_total h.car (h.prod_skew (up_ne i)) (γ (up j) * γ 8))
  have m : γ (up i) * γ 8 * (γ (up j) * γ 8) - γ (up j) * γ 8 * (γ (up i) * γ 8) = (-2 : ℂ) • (γ (up i) * γ (up j)) := by
    have h8 : γ 8 * γ 8 = 1 := by
      have := h.cliff 8 8
      rw [ite_eq_left rfl, ← two_smul ℂ] at this
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
    have e : ∀ a b : Fin 8, γ (up a) * γ 8 * (γ (up b) * γ 8) = -(γ (up a) * γ (up b)) := fun a b => by
      calc _ = γ (up a) * (γ 8 * γ (up b)) * γ 8 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [anti h.cliff (up_ne b).symm, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (γ 8), h8, Matrix.mul_one]
    rw [e, e, anti h.cliff (fun k => hij (up_inj.mp k).symm : up j ≠ up i)]; module
  have hz : ∀ (r : ℂ) A, total θ (r • A) = r • total θ A := fun r A => by simp only [total, quad_smul, smul_sum]
  rw [m, hz] at c
  simp only [mul_apply_eq_comp, _root_.add_apply, _root_.smul_apply, hs, map_zero, zero_add, smul_smul] at c
  exact (smul_eq_zero.mp c.symm).resolve_left (by norm_num)

/-- The anchor field: `Σ_s i√2 ε_s θ¹_s θ²_s`. -/
theorem field_quad (v : H) : ∑ s, (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ)) • θ s 1 (θ s 2 v) = (I * (Real.sqrt 2 : ℂ)) • quad2 (fun s => θ s 1) (fun s => θ s 2) (γ 8) v := by
  rw [h.diag]
  simp only [quad2, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp, smul_sum, Matrix.diagonal_apply, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, smul_smul]

/-- A transverse generator commutes with the anchor field, `Y v = i√2 Σ_s ε_s θ¹_s θ²_s v`. -/
theorem field_commutes {Y : H → H} (hY : ∀ v, Y v = ∑ s, (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ)) • θ s 1 (θ s 2 v)) {i j : Fin 8} (hij : i ≠ j) (v : H) :
    total θ (γ (up i) * γ (up j)) (Y v) = Y (total θ (γ (up i) * γ (up j)) v) := by
  have hA := h.prod_skew (fun k => hij (up_inj.mp k) : up i ≠ up j)
  have c8 : γ (up i) * γ (up j) * γ 8 - γ 8 * (γ (up i) * γ (up j)) = 0 := by
    rw [rotate h.cliff, ite_eq_right (up_ne j).symm, ite_eq_right (up_ne i).symm, sub_zero]
  have e := congrArg (fun T : H →L[ℂ] H => T v) (total_quad2 h.car hA 1 2 (γ 8))
  rw [c8] at e
  have z : quad2 (fun s => θ s 1) (fun s => θ s 2) (0 : Matrix (Fin 16) (Fin 16) ℂ) = 0 := by simp [quad2]
  simp only [mul_apply_eq_comp, z, smul_zero, add_zero] at e
  rw [hY, hY, h.field_quad, h.field_quad, map_smul, e]

/-- **On a lowest vector the generator of the remaining colour alone gives zero.** -/
theorem single_colour {Z : H} (hv : ∑ s, (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ)) • θ s 1 (θ s 2 Z) = ((-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) : ℂ) • Z) {i j : Fin 8} (hij : i ≠ j) (ht : total θ (γ (up i) * γ (up j)) Z = 0) :
    quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z = 0 := by
  have half : ∀ s a, θ s a * θ s a = (1 / 2 : ℂ) • 1 := fun s a => by
    have := h.car s s a a
    rw [ite_eq_left rfl, ← two_smul ℂ] at this
    rw [← this, smul_smul]; norm_num
  have cr : ∀ s t, θ s 2 * θ t 1 = -(θ t 1 * θ s 2) := fun s t => eq_neg_of_add_eq_zero_left (h.car.cross (by decide) s t)
  have hv' : ∑ s, (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ)) • θ s 1 (θ s 2 Z) = (-((Fintype.card (Fin 16) : ℝ) * (1 / Real.sqrt 2)) : ℝ) • Z := by
    rw [hv, Fintype.card_fin, Complex.coe_smul]; norm_num
  have vac := vacuum (p := fun s => θ s 1) (q := fun s => θ s 2) (fun s => half s 1) (fun s => half s 2) (fun s => cr s s) (fun s => h.adj s 1) (fun s => h.adj s 2) h.sq hv'
  have hne : up i ≠ up j := fun k => hij (up_inj.mp k)
  have hc : ∀ s t, (ε s : ℂ) * (γ (up i) * γ (up j)) s t * (ε t : ℂ) = (γ (up i) * γ (up j)) s t := fun s t => by
    have c8 : γ (up i) * γ (up j) * γ 8 - γ 8 * (γ (up i) * γ (up j)) = 0 := by
      rw [rotate h.cliff, ite_eq_right (up_ne j).symm, ite_eq_right (up_ne i).symm, sub_zero]
    have e := congrFun (congrFun (sub_eq_zero.mp c8) s) t
    rw [h.diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    have he : (ε t : ℂ) * (ε t : ℂ) = 1 := by rw [← ofReal_mul, h.sq, ofReal_one]
    linear_combination (-(ε t : ℂ)) * e + (γ (up i) * γ (up j)) s t * he
  have pair := vacuum_pair (p := fun s => θ s 1) (q := fun s => θ s 2) cr h.sq vac (h.prod_skew hne) hc
  have e : total θ (γ (up i) * γ (up j)) Z = quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z + (quad (fun s => θ s 1) (γ (up i) * γ (up j)) Z + quad (fun s => θ s 2) (γ (up i) * γ (up j)) Z) := by
    unfold total; rw [_root_.sum_apply, Fin.sum_univ_three, add_assoc]
  rw [e, pair, add_zero] at ht
  exact ht
end Anchor

/-- The 28 vectors, as an antisymmetric family. -/
def vec (θ : Fin 16 → Fin 3 → H →L[ℂ] H) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (Z : H) (i j : Fin 8) : H := quad (fun s => θ s 0) (alt3 (γ 8) (γ (up i)) (γ (up j))) Z

namespace Anchor
variable (h : Anchor θ γ ε S) {Z : H} (hz : ∀ i j : Fin 8, i ≠ j → quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z = 0)
include h

theorem vec_anti (i j : Fin 8) : vec θ γ Z i j = -vec θ γ Z j i := by
  have e : alt3 (γ 8) (γ (up i)) (γ (up j)) = (-1 : ℂ) • alt3 (γ 8) (γ (up j)) (γ (up i)) := by unfold alt3; module
  unfold vec; rw [e, quad_smul, _root_.smul_apply, neg_one_smul]

omit h in
/-- Commuting a generator that annihilates `Z` past a quadratic expression. -/
theorem push {c : Fin 16 → H →L[ℂ] H} (hc : Car1 c) {A : Matrix (Fin 16) (Fin 16) ℂ} (hA : Aᵀ = -A) {x : H} (hx : quad c A x = 0) (B : Matrix (Fin 16) (Fin 16) ℂ) : quad c A (quad c B x) = (2 : ℂ) • quad c (A * B - B * A) x := by
  have e := congrArg (fun T : H →L[ℂ] H => T x) (quad_quad hc hA B)
  simp only [mul_apply_eq_comp, _root_.add_apply, _root_.smul_apply, hx, map_zero, zero_add] at e
  exact e

omit h in
theorem combine {c : Fin 16 → H →L[ℂ] H} {A1 A2 A3 A4 : Matrix (Fin 16) (Fin 16) ℂ} (P1 P2 P3 P4 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4] (x : H) :
    (2 : ℂ) • quad c (((if P1 then (2 : ℂ) else 0) • A1 - (if P2 then (2 : ℂ) else 0) • A2) + ((if P3 then (2 : ℂ) else 0) • A3 - (if P4 then (2 : ℂ) else 0) • A4)) x =
      (4 : ℂ) • ((if P1 then quad c A1 x else 0) - (if P2 then quad c A2 x else 0) + (if P3 then quad c A3 x else 0) - (if P4 then quad c A4 x else 0)) := by
  have s : ∀ A B, quad c (A - B) = quad c A - quad c B := fun A B => by rw [sub_eq_add_neg, ← neg_one_smul ℂ B, quad_add, quad_smul, neg_one_smul, sub_eq_add_neg]
  have one : ∀ (P : Prop) [Decidable P] (x : H), (2 : ℂ) • (if P then (2 : ℂ) else 0) • x = (4 : ℂ) • (if P then x else 0) := fun P _ x => by
    split_ifs
    · rw [smul_smul]; norm_num
    · rw [zero_smul, smul_zero, smul_zero]
  rw [quad_add, s, s, quad_smul, quad_smul, quad_smul, quad_smul]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_add, smul_sub, one]
  abel

include hz

theorem vec_act (i j : Fin 8) (hij : i ≠ j) (k l : Fin 8) : quad (fun s => θ s 0) (γ (up i) * γ (up j)) (vec θ γ Z k l) =
    (4 : ℂ) • ((if k = j then vec θ γ Z i l else 0) - (if k = i then vec θ γ Z j l else 0) + (if l = j then vec θ γ Z k i else 0) - (if l = i then vec θ γ Z k j else 0)) := by
  have hne : up i ≠ up j := fun k => hij (up_inj.mp k)
  unfold vec
  rw [push (h.car.one 0) (h.prod_skew hne) (hz i j hij), bracket_triple h.cliff]
  exact combine _ _ _ _ Z

/-- `Σ_ij ‖v_ij‖² = 896 ‖Z‖²`: this is where the completeness certificate enters. -/
theorem vec_sum : ∑ i, ∑ j, ⟪vec θ γ Z i j, vec θ γ Z i j⟫ = 896 * ⟪Z, Z⟫ := by
  let B : Fin 8 × Fin 8 → Matrix (Fin 16) (Fin 16) ℂ := fun p => if p.1 = p.2 then 0 else (1 / 2 : ℂ) • ((1 + γ 8) * (γ (up p.1) * γ (up p.2)))
  have hB : ∀ p, quad (fun s => θ s 0) (B p) Z = (1 / 2 : ℂ) • vec θ γ Z p.1 p.2 := fun p => by
    by_cases e : p.1 = p.2
    · simp only [B, ite_eq_left e, quad_zero, _root_.zero_apply]
      rw [vec, e, alt3_same, quad_zero, _root_.zero_apply, smul_zero]
    · have hne : up p.1 ≠ up p.2 := fun k => e (up_inj.mp k)
      simp only [B, ite_eq_right e]
      rw [quad_smul, Matrix.add_mul, Matrix.one_mul, quad_add, _root_.smul_apply, _root_.add_apply, hz _ _ e, zero_add, vec, alt3_distinct h.cliff (up_ne _).symm (up_ne _).symm hne]
  have skew : ∀ p, (B p)ᵀ = -B p := fun p => by
    by_cases e : p.1 = p.2
    · simp only [B, ite_eq_left e, transpose_zero, neg_zero]
    · have hne : up p.1 ≠ up p.2 := fun k => e (up_inj.mp k)
      have c8 : γ (up p.1) * γ (up p.2) * γ 8 - γ 8 * (γ (up p.1) * γ (up p.2)) = 0 := by
        rw [rotate h.cliff, ite_eq_right (up_ne _).symm, ite_eq_right (up_ne _).symm, sub_zero]
      simp only [B, ite_eq_right e]
      rw [transpose_smul, transpose_mul, h.prod_skew hne, transpose_add, transpose_one, h.sym, Matrix.neg_mul, Matrix.mul_add, sub_eq_zero.mp c8, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, smul_neg]
  have real : ∀ p, IsReal (B p) := fun p a b => by
    by_cases e : p.1 = p.2
    · simp only [B, ite_eq_left e, Matrix.zero_apply, map_zero]
    · have r1 : IsReal (1 + γ 8) := fun a b => by
        rw [Matrix.add_apply, map_add, h.real, Matrix.one_apply]; split_ifs <;> simp
      have r2 := isReal_mul r1 (isReal_mul (h.real (up p.1)) (h.real (up p.2))) a b
      simp only [B, ite_eq_right e]
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, r2, map_div₀, map_one, map_ofNat]
  have hsq := frame_sum (h.car.one 0) (B := B) (S := S) (k := 8) h.frame
  have hsum : ∑ p, ⟪quad (fun s => θ s 0) (B p) Z, quad (fun s => θ s 0) (B p) Z⟫ = 224 * ⟪Z, Z⟫ := by
    have e : ∀ p, ⟪quad (fun s => θ s 0) (B p) Z, quad (fun s => θ s 0) (B p) Z⟫ = -⟪Z, (quad (fun s => θ s 0) (B p) * quad (fun s => θ s 0) (B p)) Z⟫ := fun p =>
      quad_skewAdjoint (fun s => h.adj s 0) (skew p) (real p) _ _
    rw [sum_congr rfl fun p _ => e p, sum_neg_distrib, ← inner_sum, ← _root_.sum_apply, hsq, h.card, _root_.smul_apply, inner_smul_right, one_apply_eq_self]
    push_cast; ring
  simp only [hB, inner_smul_left, inner_smul_right, Fintype.sum_prod_type] at hsum
  have c2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  simp only [c2, ← mul_sum] at hsum
  linear_combination (4 : ℂ) * hsum

/-- **The transverse Gram identity.** -/
theorem gram_identity (i j k l : Fin 8) : ⟪vec θ γ Z i j, vec θ γ Z k l⟫ = ((16 * ‖Z‖ ^ 2 : ℝ) : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have hr : ∀ i j : Fin 8, i ≠ j → ∀ x y, ⟪quad (fun s => θ s 0) (γ (up i) * γ (up j)) x, y⟫ = -⟪x, quad (fun s => θ s 0) (γ (up i) * γ (up j)) y⟫ := fun i j hij =>
    quad_skewAdjoint (fun s => h.adj s 0) (h.prod_skew fun k => hij (up_inj.mp k)) (isReal_mul (h.real _) (h.real _))
  have g := FCP.GramHilbert.gram (h.vec_anti (Z := Z)) hr (h.vec_act hz)
  have t := gram_trace g
  rw [h.vec_sum hz] at t
  have c : ⟪vec θ γ Z 0 1, vec θ γ Z 0 1⟫ = ((16 * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_mul, nsq, ofReal_ofNat]; linear_combination (-(1 / 56 : ℂ)) * t
  rw [g, c]

/-- **Contraction with arbitrary complex polarizations.** -/
theorem gram_contraction (a b : Fin 8 → ℂ) : ‖∑ i, ∑ j, (a i * b j) • vec θ γ Z i j‖ ^ 2 = 16 * ‖Z‖ ^ 2 * ((∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (a i) * b i‖ ^ 2) :=
  contraction (h.gram_identity hz) a b
end Anchor

#print axioms polynomial_kernel
#print axioms Anchor.field_commutes
#print axioms Anchor.single_colour
#print axioms Anchor.gram_identity
#print axioms Anchor.gram_contraction
end
end FCP.GramAnchor
