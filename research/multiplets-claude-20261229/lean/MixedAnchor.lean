import GammaFrame
import GramPolar
import MixedTypeCore
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD24PairedFermionGeneratorGaugeCommutation

/-! LOCAL CANDIDATE, not qualified. The transverse Gram identity on the original fermion space `Fermion 2` at `anchorRay = e₈ ⊗ e₀`, and the norm of the literal
multiplier `Φx` of `MixedTypeCore` there. No module of the Fixed52 archive is used: the facts about the seed and the field appear as the explicit hypotheses of `Lowest`.
`MixedAnchorSeed` discharges them for the original vector. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

namespace FCP.MixedAnchor
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.GramAlgebra FCP.GramHilbert FCP.GramAnchor FCP.MixedType FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G FCP.GammaFrame Finset
local notation "M" => pairedAlgebraData

/-- The original Majoranas. -/
def th (s : Fin 16) (a : Fin 3) : Fermion 2 →L[ℂ] Fermion 2 := (M).theta s a

theorem th_car : Car th := fun s t a b => by
  refine ((M).theta_CAR s t a b).trans ?_
  by_cases h : s = t ∧ a = b
  · rw [ite_eq_left h, ite_eq_left (Prod.ext h.1 h.2)]; exact one_smul ℕ _
  · rw [ite_eq_right h, ite_eq_right fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩]; exact zero_smul ℕ (1 : Fermion 2 →L[ℂ] Fermion 2)

theorem g_cliff (i j : Fin 9) : g M i * g M j + g M j * g M i = (if i = j then (2 : ℂ) else 0) • 1 := by
  have e := congrArg cpx ((M).gamma_clifford i j)
  rw [map_add, map_mul, map_mul] at e
  refine e.trans ?_
  split_ifs
  · rw [two_smul, map_add, map_one, two_smul]
  · rw [zero_smul, map_zero, zero_smul]

/-- **The original data satisfy the hypotheses of the generic theorem.** -/
theorem anchor : Anchor (H := Fermion 2) th (g M) ε S where
  car := th_car
  adj s a x y := ((M).theta_selfAdjoint s a).isSymmetric x y
  sym i := by
    ext a b
    change (((M).gamma i b a : ℝ) : ℂ) = (((M).gamma i a b : ℝ) : ℂ)
    rw [show (M).gamma i b a = (M).gamma i a b from congrFun (congrFun ((M).gamma_symmetric i) a) b]
  real i a b := Complex.conj_ofReal _
  cliff := g_cliff
  sq := ε_sq
  diag := g_eight
  card := S_card
  frame := GammaFrame.frame

/-! ### The original plane generators. -/

theorem total_eq {n κ E : Type*} [Fintype n] [Fintype κ] [Ring E] [Algebra ℂ E] (θ : n → κ → E) {A : Matrix n n ℂ} {J : n → n → ℂ} (h : ∀ a b, A a b = 4 * J a b) :
    total θ A = (4 : ℂ) • ∑ a, ∑ b, J a b • ∑ C, θ a C * θ b C := by
  simp only [total, quad, h, smul_sum, smul_smul]
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm

theorem spin_entry (i : Fin 8) (a b : Fin 16) : (g M (up i) * g M 8) a b = 4 * (((M).sourceSpinPlaneGenerator (up i) 8 a b / 2 : ℝ) : ℂ) := by
  have e : g M (up i) * g M 8 = cpx ((M).gamma (up i) * (M).gamma 8) := (map_mul cpx _ _).symm
  have k : (M).gamma 8 * (M).gamma (up i) = -((M).gamma (up i) * (M).gamma 8) := OAI.BFSSGamma.gamma_anti (M).gamma (M).gamma_clifford (up_ne i).symm
  rw [e, cpx_apply]
  unfold AlgebraData.sourceSpinPlaneGenerator AlgebraData.gammaTwo
  rw [k, Matrix.smul_apply, Matrix.smul_apply, sub_neg_eq_add, Matrix.add_apply, smul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem colorQuadratic_eq (J : Matrix SpinIndex SpinIndex ℝ) : FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant.originalColorQuadratic J = ∑ a, ∑ b, ((J a b : ℝ) : ℂ) • ∑ C, th a C * th b C := by
  unfold FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant.originalColorQuadratic th
  simp only [pairedAlgebraData_theta]; rfl

attribute [local irreducible] planeK in
/-- The quadratic expression of `γ^iγ⁸` in all three colours is four times the original plane generator. -/
theorem planeK_total (i : Fin 8) : total th (g M (up i) * g M 8) = (4 : ℂ) • planeK M (up i) := by
  have h := FCP.BFSSP3AuxHardyG18HBD24.pairedPlaneK_eq_colorQuadratic (up i)
  rw [colorQuadratic_eq] at h
  exact (total_eq th (spin_entry i)).trans (congrArg (fun T : Fermion 2 →L[ℂ] Fermion 2 => (4 : ℂ) • T) h.symm)

/-! ### The principal symbol at the anchor. -/

theorem anchor_coord (k : Fin 9) (A : Fin 3) : ((anchorRay (k, A) : ℝ) : ℂ) = if k = 8 ∧ A = 0 then 1 else 0 := by
  have e : anchorRay (k, A) = if (k, A) = ((8 : Fin 9), (0 : Fin 3)) then (1 : ℝ) else 0 := by
    unfold anchorRay; exact PiLp.single_apply ..
  rw [e]; simp only [Prod.mk.injEq]; split_ifs <;> simp

theorem collapse {V : Type*} [AddCommGroup V] [Module ℂ V] {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ} (h8 : γ 8 = Matrix.diagonal fun s => (ε s : ℂ)) (t : Fin 16 → Fin 3 → V) (b : Fin 16) :
    ∑ i, ∑ A, ∑ c, (γ i b c * if i = 8 ∧ A = 0 then 1 else 0) • t c A = (ε b : ℂ) • t b 0 := by
  rw [sum_eq_single (8 : Fin 9) (fun i _ hi => sum_eq_zero fun A _ => sum_eq_zero fun c _ => by rw [ite_eq_right fun k => hi k.1, mul_zero, zero_smul]) (fun h => absurd (mem_univ _) h),
    sum_eq_single (0 : Fin 3) (fun A _ hA => sum_eq_zero fun c _ => by rw [ite_eq_right fun k => hA k.2, mul_zero, zero_smul]) (fun h => absurd (mem_univ _) h)]
  simp only [h8, Matrix.diagonal_apply, and_self, ite_true, mul_one, ite_smul, zero_smul, sum_ite_eq, mem_univ]

theorem symbol_anchor (b : Fin 16) (v : Fermion 2) : (M).principalSymbol (Pi.single b 1) anchorRay v = (ε b : ℂ) • th b 0 v := by
  rw [(M).principalSymbol_basis_apply]
  have e : ∀ (i : Fin 9) (A : Fin 3) (c : Fin 16), (((M).gamma i b c * anchorRay (i, A) : ℝ) : ℂ) • (M).theta c A v = (g M i b c * if i = 8 ∧ A = 0 then 1 else 0) • th c A v := fun i A c => by
    rw [Complex.ofReal_mul, anchor_coord]; rfl
  exact (sum_congr rfl fun i _ => sum_congr rfl fun A _ => sum_congr rfl fun c _ => e i A c).trans (collapse (V := Fermion 2) g_eight (fun c A => th c A v) b)

/-! ### The annihilation conditions and the Gram matrix. -/

theorem total_of_plane {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T K : H →L[ℂ] H} (h : T = (4 : ℂ) • K) {s : H} (hs : K s = 0) : T s = 0 := by
  rw [h, _root_.smul_apply, hs, smul_zero]

/-- `Y = i√2 Σ_s e_s θ¹_s θ²_s`, for a general Hilbert space, so that the scalar action is the one of the generic theorems. -/
def IsField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : Fin 16 → ℝ) (θ : Fin 16 → Fin 3 → H →L[ℂ] H) (Y : H → H) : Prop :=
  ∀ v, Y v = ∑ s, (Complex.I * (Real.sqrt 2 : ℂ) * (e s : ℂ)) • θ s 1 (θ s 2 v)

/-- `R_b = e_b θ⁰_b`. -/
def IsSymbol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : Fin 16 → ℝ) (θ : Fin 16 → Fin 3 → H →L[ℂ] H) (R : Fin 16 → Module.End ℂ H) : Prop := ∀ b v, R b v = (e b : ℂ) • θ b 0 v

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {θ : Fin 16 → Fin 3 → H →L[ℂ] H} {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ} {e : Fin 16 → ℝ} {S' : Finset (Fin 16)} (h : Anchor θ γ e S')
include h
theorem commutes_generic {Y : H → H} (hY : IsField e θ Y) {i j : Fin 8} (hij : i ≠ j) (v : H) : total θ (γ (up i) * γ (up j)) (Y v) = Y (total θ (γ (up i) * γ (up j)) v) := h.field_commutes hY hij v

theorem colour_generic {Y : H → H} (hY : IsField e θ Y) {Z : H} (hl : Y Z = ((-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) : ℂ) • Z) {i j : Fin 8} (hij : i ≠ j) (ht : total θ (γ (up i) * γ (up j)) Z = 0) :
    quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z = 0 := h.single_colour ((hY Z).symm.trans hl) hij ht

theorem norm_generic {R : Fin 16 → Module.End ℂ H} (hR : IsSymbol e θ R) {c : Fin 9 → Fin 3 → ℂ} (hc : ∀ k A, c k A = if k = 8 ∧ A = 0 then 1 else 0) {Z : H}
    (hz : ∀ i j : Fin 8, i ≠ j → quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z = 0) (m : ℕ) (z w : Fin 9 → ℂ) {T : Module.End ℂ H} (hT : T = mixedP γ c R m z w) :
    ‖T Z‖ ^ 2 = 16 * ‖Z‖ ^ 2 * (‖z 8‖ ^ 2) ^ (2 * m + 1) * ((∑ i, ‖z (up i)‖ ^ 2) * (∑ i, ‖w (up i)‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (z (up i)) * w (up i)‖ ^ 2) := by
  rw [hT]; exact h.anchor_norm hR hc hz m z w
end Generic

/-- The value of the anchor field, `Y = i√2 Σ_s ε_s θ¹_s θ²_s`: hypothesis on an operator `Y` of `Fermion 2`. -/
def IsAnchorField (Y : Fermion 2 →L[ℝ] Fermion 2) : Prop := IsField ε th Y

/-! From here on the data are opaque: otherwise Lean unfolds the matrices and the dimension `2²⁴` while it compares instances. -/
attribute [local irreducible] g th ε S

theorem symbol : IsSymbol ε th fun b => ((M).principalSymbol (Pi.single b 1) anchorRay).toLinearMap := symbol_anchor

section Vector
variable {Y : Fermion 2 →L[ℝ] Fermion 2} (hY : IsAnchorField Y) {s : Fermion 2} (hs : ∀ i : SpaceIndex, i ≠ 8 → planeK M i s = 0) (q : Polynomial ℝ)
  (hl : Y (Polynomial.aeval Y q s) = (-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) • Polynomial.aeval Y q s)
include hY hs

/-- The generators of the transverse planes, all three colours, annihilate every polynomial of the anchor field on `s`. -/
theorem total_transverse (i j : Fin 8) (hij : i ≠ j) : total th (g M (up i) * g M (up j)) (Polynomial.aeval Y q s) = 0 := by
  have h1 : ∀ i : Fin 8, total th (g M (up i) * g M 8) s = 0 := fun i => total_of_plane (H := Fermion 2) (planeK_total i) (hs _ (up_ne i))
  have h2 : total th (g M (up i) * g M (up j)) s = 0 := anchor.seed_transverse h1 hij
  have h3 := @commutes_generic (Fermion 2) _ _ th (g M) ε S anchor (⇑Y) hY i j hij
  generalize total th (g M (up i) * g M (up j)) = T at h2 h3 ⊢
  exact polynomial_kernel (V := Fermion 2) T Y h3 h2 q

include hl
/-- **Transverse annihilation** by the first colour alone. -/
theorem transverse (i j : Fin 8) (hij : i ≠ j) : quad (fun a => th a 0) (g M (up i) * g M (up j)) (Polynomial.aeval Y q s) = 0 := by
  have h1 := total_transverse hY hs q i j hij
  exact @colour_generic (Fermion 2) _ _ th (g M) ε S anchor (⇑Y) hY (Polynomial.aeval Y q s) (hl.trans (algebraMap_smul ℂ _ _).symm) i j hij h1

/-- **The Gram identity on `Fermion 2`.** -/
theorem gram (i j k l : Fin 8) : inner ℂ (vec th (g M) (Polynomial.aeval Y q s) i j) (vec th (g M) (Polynomial.aeval Y q s) k l) =
    ((16 * ‖Polynomial.aeval Y q s‖ ^ 2 : ℝ) : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)) :=
by
  have h := transverse hY hs q hl
  exact anchor.gram_identity (Z := Polynomial.aeval Y q s) h i j k l
end Vector

/-- **The norm of the literal multiplier `Φx` at `anchorRay`, for arbitrary complex polarizations.** -/
theorem multiplier_norm {Y : Fermion 2 →L[ℝ] Fermion 2} (hY : IsAnchorField Y) {s : Fermion 2} (hs : ∀ i : SpaceIndex, i ≠ 8 → planeK M i s = 0) (q : Polynomial ℝ)
    (hl : Y (Polynomial.aeval Y q s) = (-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) • Polynomial.aeval Y q s) (m : ℕ) (z w : Fin 9 → ℂ) :
    ‖Φx M m z w anchorRay (Polynomial.aeval Y q s)‖ ^ 2 = 16 * ‖Polynomial.aeval Y q s‖ ^ 2 * (‖z 8‖ ^ 2) ^ (2 * m + 1) *
      ((∑ i, ‖z (up i)‖ ^ 2) * (∑ i, ‖w (up i)‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (z (up i)) * w (up i)‖ ^ 2) :=
by
  have h := transverse hY hs q hl
  exact @norm_generic (Fermion 2) _ _ th (g M) ε S anchor _ symbol _ anchor_coord _ h m z w _ rfl

/-- The transverse factor for the original polarizations is `2`. -/
theorem zv_wv : (∑ i : Fin 8, ‖zv (up i)‖ ^ 2) * (∑ i : Fin 8, ‖wv (up i)‖ ^ 2) - ‖∑ i : Fin 8, (starRingEnd ℂ) (zv (up i)) * wv (up i)‖ ^ 2 = 2 ∧ zv 8 = 1 := by
  have a : ∀ i : Fin 8, zv (up i) = if i = 7 then Complex.I else 0 := fun i => by fin_cases i <;> rfl
  have b : ∀ i : Fin 8, wv (up i) = if i = 6 then 1 else if i = 5 then Complex.I else 0 := fun i => by fin_cases i <;> rfl
  refine ⟨?_, rfl⟩
  simp only [a, b, Fin.sum_univ_eight]
  simp [Fin.ext_iff]; norm_num

#print axioms anchor
#print axioms planeK_total
#print axioms total_transverse
#print axioms transverse
#print axioms FCP.MixedAnchor.gram
#print axioms multiplier_norm
#print axioms zv_wv
end
end FCP.MixedAnchor
