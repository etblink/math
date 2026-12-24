import SliceBound
import GeneratorRelations
import TypeBound

/-! LOCAL CANDIDATE, not qualified. The frozen bound for a whole rotation type at one slice of the original SU(2) smooth core.

Let `X` be a set of core functions that are highest-weight vectors for a chain of planes beginning with `(o, i)`, generating a
finite-dimensional module `W` under the rotation generators, with `(J_ab + J_a'b') v = N v` for two further planes and every `v` in `X`. Then on the slice `x_{·c} = r e_o` every
`f` in `W` has frozen energy at least `√2 r (N - 2) ‖f‖²`. One slice direction and one frozen basis colour; no cells, no statement about
the full Hamiltonian or its spectrum. -/
set_option autoImplicit false

namespace FCP.SliceTypeBound
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.FrozenInequality FCP.FrozenForm FCP.FrozenSource FCP.SliceBound FCP.GeneratorRelations FCP.RotationAlgebra
open FCP.CoreRotation (coord momentum majorana core_relations)

section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A] {G : Fin 9 → Matrix SpinIndex SpinIndex ℝ} {x p : Fin 9 → Fin 3 → A} {t : SpinIndex → Fin 3 → A}

theorem comm_p (h : Relations G x p t) (S : Finset (Fin 9)) {a b : Fin 9} (ha : a ∈ S) (hb : b ∈ S) (d : Fin 3) :
    Commute (J G x p t a b) (∑ k ∈ S, p k d * p k d) := sub_eq_zero.mp (square_commute (p_vector h a b d) S ha hb)
theorem comm_x (h : Relations G x p t) (S : Finset (Fin 9)) {a b : Fin 9} (ha : a ∈ S) (hb : b ∈ S) (d : Fin 3) :
    Commute (J G x p t a b) (∑ k ∈ S, x k d * x k d) := sub_eq_zero.mp (square_commute (x_vector h a b d) S ha hb)
theorem comm_t (h : Relations G x p t) {o a b : Fin 9} (hab : a ≠ b) (ha : o ≠ a) (hb : o ≠ b) (A' B : Fin 3) :
    Commute (J G x p t a b) (bilin t A' B (G o)) := sub_eq_zero.mp (fermion_commute h hab ha hb A' B)
end Ring

section Abstract
variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)
  (M : AlgebraData 2) (x p : Fin 9 → Fin 3 → Module.End ℂ D) (t : SpinIndex → Fin 3 → Module.End ℂ D)

/-- The generators satisfy the rotation relations. -/
theorem gen_rotations (h : Relations (A := Module.End ℂ D) (C := Fin 3) M.gamma x p t) : Rotations (gen M.gamma x p t) where
  anti a b := gen_anti a b
  comm a b c d := by
    by_cases hab : a = b
    · subst hab
      have h0 : gen M.gamma x p t a a = 0 := by
        have h1 := gen_anti (G := M.gamma) (x := x) (p := p) (t := t) a a
        have h2 : (2 : ℂ) • gen M.gamma x p t a a = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, zero_mul, mul_zero, sub_self, sub_self, zero_sub, neg_add_cancel, smul_zero]
    · rw [gen_eq h hab]
      exact gen_commutator_ne h hab c d

/-- The fermion term `Σ β_rs θ_r θ_s`. -/
def fermionOp (o : Fin 9) (n : Fin 3 → ℝ) : Module.End ℂ D :=
  ∑ A : Fin 3, ∑ B : Fin 3, (Complex.I * eps n A B) • bilin t A B (M.gamma o)

/-- The frozen energy operator. -/
def frozenH (ω : ℝ) (o : Fin 9) (c : Fin 3) : Module.End ℂ D :=
  ((1 / 2 : ℝ) : ℂ) • ∑ m : Fin 2, (∑ k ∈ Finset.univ.erase o, p k (c.succAbove m) * p k (c.succAbove m) +
      ((ω ^ 2 : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase o, x k (c.succAbove m) * x k (c.succAbove m)) +
    ((1 / 2 * ω : ℝ) : ℂ) • fermionOp M t o (Pi.single c 1)

variable {e x p t}

theorem fermionOp_pairing (ht : ∀ β a, Sym e (t β a)) (o : Fin 9) (n : Fin 3 → ℝ) (f g : D) :
    inner ℂ (e f) (e (fermionOp M t o n g)) = ∑ q : SpinIndex × Fin 3, ∑ s : SpinIndex × Fin 3,
      beta M o n q s * inner ℂ (e (t q.1 q.2 f)) (e (t s.1 s.2 g)) := by
  have h1 : fermionOp M t o n g = ∑ A : Fin 3, ∑ B : Fin 3, ∑ β, ∑ β', (Complex.I * eps n A B * ((M.gamma o β β' : ℝ) : ℂ)) • t β A (t β' B g) := by
    simp only [fermionOp, bilin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
      Finset.smul_sum, smul_smul]
  have h2 : ∀ (β β' : SpinIndex) (A B : Fin 3), beta M o n (β, A) (β', B) = Complex.I * eps n A B * ((M.gamma o β β' : ℝ) : ℂ) := fun β β' A B => by
    change Complex.I * ((M.gamma o β β' : ℝ) : ℂ) * eps n A B = _
    ring
  rw [h1]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, Fintype.sum_prod_type, h2, ← ht _ _ f]
  rw [move (F := fun A B β => ∑ β', _), ]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]

theorem beta_conj {o : Fin 9} {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) {a b a' b' : Fin 9} (h : Axes o a b a' b')
    (q s : SpinIndex × Fin 3) : (starRingEnd ℂ) (beta M o n q s) = beta M o n s q := (oneBody M hn h).hβ.apply s q

theorem sym_fermionOp (ht : ∀ β a, Sym e (t β a)) {o : Fin 9} {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) {a b a' b' : Fin 9}
    (h : Axes o a b a' b') : Sym e (fermionOp M t o n) := fun f g => by
  rw [← inner_conj_symm, fermionOp_pairing M ht, fermionOp_pairing M ht, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, inner_conj_symm, beta_conj M hn h]

theorem Sym.add {S T : D →ₗ[ℂ] D} (hS : Sym e S) (hT : Sym e T) : Sym e (S + T) := fun f g => by
  simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hS f g, hT f g]
theorem Sym.smul {T : D →ₗ[ℂ] D} (c : ℝ) (hT : Sym e T) : Sym e ((c : ℂ) • T) := fun f g => by
  simp only [LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT f g]
theorem Sym.sum {κ : Type*} (S : Finset κ) {T : κ → D →ₗ[ℂ] D} (hT : ∀ k ∈ S, Sym e (T k)) : Sym e (∑ k ∈ S, T k) := fun f g => by
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun k hk => hT k hk f g
theorem Sym.sq {T : Module.End ℂ D} (hT : Sym e T) : Sym e (T * T) := fun f g => (hT (T f) g).trans (hT f (T g))

theorem sym_frozenH {c : Fin 3} (hx : ∀ k (m : Fin 2), Sym e (x k (c.succAbove m))) (hp : ∀ k (m : Fin 2), Sym e (p k (c.succAbove m)))
    (ht : ∀ β a, Sym e (t β a)) (ω : ℝ) {o a b a' b' : Fin 9} (h : Axes o a b a' b') :
    Sym e (frozenH M x p t ω o c) := by
  have hn : ∑ k, (Pi.single c (1 : ℝ) : Fin 3 → ℝ) k ^ 2 = 1 := by simp [Pi.single_apply]
  unfold frozenH
  refine Sym.add (Sym.smul _ (Sym.sum _ fun m _ => Sym.add (Sym.sum _ fun k _ => Sym.sq (hp k m))
    (Sym.smul _ (Sym.sum _ fun k _ => Sym.sq (hx k m))))) (Sym.smul _ (sym_fermionOp M ht hn h))

/-- A generator whose two axes vanish in the frozen colour is symmetric on the slice. -/
theorem sym_generator (h : Relations (A := Module.End ℂ D) (C := Fin 3) M.gamma x p t) {c : Fin 3}
    (hx : ∀ k (m : Fin 2), Sym e (x k (c.succAbove m))) (hp : ∀ k (m : Fin 2), Sym e (p k (c.succAbove m))) (ht : ∀ β a, Sym e (t β a))
    {a b : Fin 9} (hab : a ≠ b) (ha : ∀ g, e (x a c g) = 0) (hb : ∀ g, e (x b c g) = 0) : Sym e (J M.gamma x p t a b) := by
  have two : ∀ {i j : Fin 9} (m : Fin 2), i ≠ j → Sym e (x i (c.succAbove m) * p j (c.succAbove m)) := fun {i j} m hij f g => by
    have e1 : p j (c.succAbove m) (x i (c.succAbove m) g) = x i (c.succAbove m) (p j (c.succAbove m) g) := by
      have h1 := h.px j (c.succAbove m) i (c.succAbove m)
      rw [ite_eq_right (fun q => hij q.1.symm)] at h1
      exact LinearMap.congr_fun (sub_eq_zero.mp h1) g
    rw [Module.End.mul_apply, Module.End.mul_apply, hx i m, hp j m, e1]
  have s1 : Sym e (∑ k : Fin 3, (x a k * p b k - x b k * p a k)) := by
    refine Sym.sum _ fun k _ => ?_
    rcases Fin.eq_self_or_eq_succAbove c k with rfl | ⟨m, rfl⟩
    · intro f g
      simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, ha, hb, sub_zero, inner_zero_left, inner_zero_right]
    · have k1 := Sym.add (two m hab) (Sym.smul (-1) (two m hab.symm))
      rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg] at k1
  have anti : ∀ β β' : SpinIndex, (M.gamma a * M.gamma b) β' β = -(M.gamma a * M.gamma b) β β' := fun β β' => by
    have h1 := h.cliff a b
    rw [ite_eq_right hab, zero_smul] at h1
    have h2 : (M.gamma a * M.gamma b).transpose = M.gamma b * M.gamma a := by rw [Matrix.transpose_mul, (h.sym a).eq, (h.sym b).eq]
    rw [← Matrix.transpose_apply (M.gamma a * M.gamma b), h2, eq_neg_of_add_eq_zero_right h1, Matrix.neg_apply]
  have s2 : Sym e ((Complex.I / 4) • ∑ β, ∑ β', ∑ k, (((M.gamma a * M.gamma b) β β' : ℝ) : ℂ) • (t β k * t β' k)) := fun f g => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner,
      inner_sum, Complex.conj_ofReal, map_div₀, Complex.conj_I]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [anti β β', Complex.ofReal_neg, map_ofNat, ht β' k, ht β k]
    ring
  have k2 := Sym.add s1 (Sym.smul (-1) s2)
  rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg] at k2

/-- The frozen energy commutes with the rotations that fix `o`. -/
theorem frozenH_commute (h : Relations (A := Module.End ℂ D) (C := Fin 3) M.gamma x p t) (ω : ℝ) {o : Fin 9} (c : Fin 3) {a b : Fin 9}
    (hab : a ≠ b) (ha : a ≠ o) (hb : b ≠ o) :
    J M.gamma x p t a b * frozenH M x p t ω o c = frozenH M x p t ω o c * J M.gamma x p t a b := by
  have ia : a ∈ Finset.univ.erase o := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
  have ib : b ∈ Finset.univ.erase o := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
  have c1 : ∀ m : Fin 2, Commute (J M.gamma x p t a b) (∑ k ∈ Finset.univ.erase o, p k (c.succAbove m) * p k (c.succAbove m)) := fun m =>
    comm_p h _ ia ib _
  have c2 : ∀ m : Fin 2, Commute (J M.gamma x p t a b) (∑ k ∈ Finset.univ.erase o, x k (c.succAbove m) * x k (c.succAbove m)) := fun m =>
    comm_x h _ ia ib _
  have c3 : ∀ A B : Fin 3, Commute (J M.gamma x p t a b) (bilin t A B (M.gamma o)) := fun A B =>
    comm_t h hab (Ne.symm ha) (Ne.symm hb) A B
  unfold frozenH fermionOp
  exact ((Commute.sum_right _ _ _ fun m _ => (c1 m).add_right ((c2 m).smul_right _)).smul_right _).add_right
    ((Commute.sum_right _ _ _ fun A _ => Commute.sum_right _ _ _ fun B _ => (c3 A B).smul_right _).smul_right _)

theorem frozenH_commute_gen (h : Relations (A := Module.End ℂ D) (C := Fin 3) M.gamma x p t) (ω : ℝ) {o : Fin 9} (c : Fin 3) (a b : Fin 9)
    (ha : a ≠ o) (hb : b ≠ o) (g : D) :
    frozenH M x p t ω o c (gen M.gamma x p t a b g) = gen M.gamma x p t a b (frozenH M x p t ω o c g) := by
  by_cases hab : a = b
  · have hR := gen_rotations M x p t h
    have h1 := hR.anti a a
    have h2 : (2 : ℂ) • gen M.gamma x p t a a = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rw [← hab, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · have e1 := frozenH_commute M h ω c hab ha hb
    rw [← gen_eq h hab] at e1
    generalize frozenH M x p t ω o c = H at e1 ⊢
    generalize gen M.gamma x p t a b = K at e1 ⊢
    exact (LinearMap.congr_fun e1 g).symm

/-- The energy form of `frozenH`. -/
theorem frozenH_energy {c : Fin 3} (hx : ∀ k (m : Fin 2), Sym e (x k (c.succAbove m))) (hp : ∀ k (m : Fin 2), Sym e (p k (c.succAbove m)))
    (ht : ∀ β a, Sym e (t β a)) (ω : ℝ) {o a b a' b' : Fin 9} (h : Axes o a b a' b') (f : D) :
    (inner ℂ (e (frozenH M x p t ω o c f)) (e f)).re =
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖e (p k (c.succAbove m) f)‖ ^ 2 + ω ^ 2 * ‖e (x k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * ω * (quad e (fun s : SpinIndex × Fin 3 => t s.1 s.2) f (beta M o (Pi.single c 1))).re := by
  have sq : ∀ {T : Module.End ℂ D}, Sym e T → (inner ℂ (e f) (e (T (T f)))).re = ‖e (T f)‖ ^ 2 := fun hT => by
    rw [← hT]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h0 : frozenH M x p t ω o c f = ((1 / 2 : ℝ) : ℂ) • ∑ m : Fin 2, (∑ k ∈ Finset.univ.erase o, p k (c.succAbove m) (p k (c.succAbove m) f) +
      ((ω ^ 2 : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase o, x k (c.succAbove m) (x k (c.succAbove m) f)) +
      ((1 / 2 * ω : ℝ) : ℂ) • fermionOp M t o (Pi.single c 1) f := by
    simp only [frozenH, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
  rw [sym_frozenH M hx hp ht ω h f f, h0, map_add, inner_add_right, Complex.add_re, map_smul, inner_smul_right, Complex.re_ofReal_mul,
    map_smul, inner_smul_right, Complex.re_ofReal_mul, fermionOp_pairing M ht]
  congr 1
  congr 1
  rw [map_sum, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_add, inner_add_right, Complex.add_re, map_smul, inner_smul_right, Complex.re_ofReal_mul, map_sum, map_sum, inner_sum, inner_sum,
    Complex.re_sum, Complex.re_sum, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => sq (hp k m)
  · exact Finset.sum_congr rfl fun k _ => by rw [sq (hx k m)]

/-- **The frozen bound for a rotation type**, abstract carrier. -/
theorem assembled_type_bound (h : Relations (A := Module.End ℂ D) (C := Fin 3) M.gamma x p t) (ω : ℝ) (hω : 0 ≤ ω) (o : Fin 9) (c : Fin 3)
    (hx : ∀ k (m : Fin 2), Sym e (x k (c.succAbove m))) (hp : ∀ k (m : Fin 2), Sym e (p k (c.succAbove m)))
    (ht : ∀ β a, Sym e (t β a)) (hfr : ∀ k, k ≠ o → ∀ g, e (x k c g) = 0)
    (sJ : ∀ a b, a ≠ o → b ≠ o → Sym e (gen M.gamma x p t a b))
    (cc : ∀ k a f, p k a (x k a f) - x k a (p k a f) = (-Complex.I) • f) (cp : ∀ k l a f, p k a (p l a f) = p l a (p k a f))
    (cx : ∀ k l a f, x k a (x l a f) = x l a (x k a f))
    (car : ∀ (q s : SpinIndex × Fin 3) f, t q.1 q.2 (t s.1 s.2 f) + t s.1 s.2 (t q.1 q.2 f) = if q = s then f else 0)
    {i : Fin 9} (hi : i ≠ o) {X : Set D} (hc : ∀ v ∈ X, ∃ r : ℂ, gen M.gamma x p t o i v = r • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ i → gen M.gamma x p t o a v = (-Complex.I) • gen M.gamma x p t i a v)
    (hW : FiniteDimensional ℂ (generated (gen M.gamma x p t) (fun _ => True) X))
    {a b a' b' : Fin 9} (hax : Axes o a b a' b') {N : ℝ} (hN : ∀ v ∈ X, gen M.gamma x p t a b v + gen M.gamma x p t a' b' v = (N : ℂ) • v)
    (f : D) (hf : f ∈ generated (gen M.gamma x p t) (fun _ => True) X) :
    ω * (N - 2) * ‖e f‖ ^ 2 ≤
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖e (p k (c.succAbove m) f)‖ ^ 2 + ω ^ 2 * ‖e (x k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * ω * (quad e (fun s : SpinIndex × Fin 3 => t s.1 s.2) f (beta M o (Pi.single c 1))).re := by
  have hq := hax.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  have na : a ≠ o := Ne.symm hq.1.1
  have nb : b ≠ o := Ne.symm hq.1.2.1
  have na' : a' ≠ o := Ne.symm hq.1.2.2.1
  have nb' : b' ≠ o := Ne.symm hq.1.2.2.2
  have ab : a ≠ b := hq.2.1.1
  have ab' : a' ≠ b' := hq.2.2.2.1
  have hR := gen_rotations M x p t h
  rw [← frozenH_energy M hx hp ht ω hax f]
  refine FCP.TypeBound.type_bound hR hi hc hraise hW sJ (frozenH M x p t ω o c) (sym_frozenH M hx hp ht ω hax) (fun k l hk hl g => ?_)
    na nb na' nb' hN ω (fun g => ?_) f hf
  · exact frozenH_commute_gen M h ω c k l hk hl g
  · rw [frozenH_energy M hx hp ht ω hax g, gen_eq h ab, gen_eq h ab']
    exact assembled_bound e M x p t ω hω o c hx hp ht hfr cc cp cx car hax g

#print axioms gen_rotations
#print axioms frozenH_commute
#print axioms frozenH_energy
#print axioms assembled_type_bound
end Abstract

section Original
variable {o : Fin 9} {r : ℝ} {c : Fin 3}

/-- The rotation generator of the original smooth core, zero on the diagonal. -/
def rot (M : AlgebraData 2) (a b : Fin 9) : Module.End ℂ (SmoothCore 2) :=
  gen M.gamma (coord (N := 2)) (momentum (N := 2)) (majorana M) a b

theorem rot_eq (M : AlgebraData 2) {a b : Fin 9} (hab : a ≠ b) : rot M a b = FCP.CoreRotation.rotation M a b :=
  gen_eq (A := Module.End ℂ (SmoothCore 2)) (core_relations M) hab

theorem sym_rot (M : AlgebraData 2) (a b : Fin 9) (ha : a ≠ o) (hb : b ≠ o) : Sym (slice o r c) (rot M a b) := by
  by_cases hab : a = b
  · have hR := gen_rotations (D := SmoothCore 2) M (coord (N := 2)) (momentum (N := 2)) (majorana M) (core_relations M)
    have h1 := hR.anti a a
    have h2 : (2 : ℂ) • rot M a a = 0 := by rw [two_smul]; unfold rot; nth_rewrite 1 [h1]; exact neg_add_cancel _
    intro f g
    rw [← hab, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, inner_zero_left, inner_zero_right]
  · rw [rot_eq M hab]
    exact sym_generator (D := SmoothCore 2) (e := slice o r c) M (core_relations M) (sym_coord_unfrozen o r c) (sym_momentum o r c)
      (sym_majorana o r c M) hab (slice_coord_frozen o r c a ha) (slice_coord_frozen o r c b hb)

attribute [local irreducible] coord momentum majorana slice quad beta rot in
set_option maxHeartbeats 1600000 in
/-- **The frozen bound for a whole rotation type at one slice.** `X` consists of highest-weight vectors of the original core for a chain beginning
with the plane `(o, i)`: eigenvectors of that generator, killed by its raising operators. If `X` generates a finite-dimensional module and
`(J_ab + J_a'b') v = N v` on `X` for planes avoiding `o`, every element of the module has frozen energy at least `√2 r (N - 2)` on the slice
`x_{·c} = r e_o`. -/
theorem slice_type_bound (M : AlgebraData 2) (hr : 0 ≤ r) {i : Fin 9} (hi : i ≠ o) {X : Set (SmoothCore 2)}
    (hc : ∀ v ∈ X, ∃ w : ℂ, rot M o i v = w • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ i → rot M o a v = (-Complex.I) • rot M i a v)
    (hW : FiniteDimensional ℂ (generated (rot M) (fun _ => True) X))
    {a b a' b' : Fin 9} (h : Axes o a b a' b') {N : ℝ} (hN : ∀ v ∈ X, rot M a b v + rot M a' b' v = (N : ℂ) • v)
    (f : SmoothCore 2) (hf : f ∈ generated (rot M) (fun _ => True) X) :
    Real.sqrt 2 * r * (N - 2) * ‖slice o r c f‖ ^ 2 ≤
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖slice o r c (momentum k (c.succAbove m) f)‖ ^ 2 +
        (Real.sqrt 2 * r) ^ 2 * ‖slice o r c (coord k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * (Real.sqrt 2 * r) *
        (quad (slice o r c) (fun s : SpinIndex × Fin 3 => majorana M s.1 s.2) f (beta M o (Pi.single c 1))).re := by
  have hω : 0 ≤ Real.sqrt 2 * r := mul_nonneg (Real.sqrt_nonneg _) hr
  have e1 : rot M = gen M.gamma (coord (N := 2)) (momentum (N := 2)) (majorana M) := by unfold rot; rfl
  have sR : ∀ a b, a ≠ o → b ≠ o → Sym (slice o r c) (rot M a b) := sym_rot M
  rw [e1] at hc hraise hW hN hf sR
  exact assembled_type_bound (D := SmoothCore 2) (e := slice o r c) M (core_relations M) _ hω o c
    (sym_coord_unfrozen o r c) (sym_momentum o r c) (sym_majorana o r c M) (slice_coord_frozen o r c) sR core_ccr core_pp core_xx (core_car M)
    hi hc hraise hW h hN f hf

#print axioms slice_type_bound
end Original
end
end FCP.SliceTypeBound
