import HeavyRaise
import HeavySpectrum

/-! LOCAL CANDIDATE, not qualified. The heavy space is not zero, for every choice of axes. So the statements in `HeavySpace` and `HeavySpectrum` are not empty.

Start with `φ(|x|) ω`, `ω` in the fermion space. These functions form a finite-dimensional stable space, so it contains a highest-weight vector, with some
weight `N₀`. Multiplication by the minor of `HeavyRaise` raises `N` by one. After finitely many steps `N ≥ 3`. The result is not zero, because it is a
polynomial times `φ(|x|) ω`. No weight of the fermion space is computed. -/
set_option autoImplicit false

namespace FCP.HeavyNonzero
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.FrozenForm FCP.TypeStates FCP.HeavySpace FCP.HeavyRaise FCP.WeakRotation FCP.CoreRotation

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

/-- `φ ω`, with `φ` a radial bump function. -/
def bump : Fermion 2 →ₗ[ℂ] SmoothCore 2 where
  toFun ω := {
    toFun := fun x => (radialCutoff 2 1 x : ℂ) • ω
    contDiff' := (Complex.ofRealCLM.contDiff.comp (radialCutoff_smooth 1)).smul contDiff_const
    hasCompactSupport' := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Boson 2) (Real.sqrt (2 / 1))) fun x hx => ?_
      have h : radialCutoff 2 1 x = 0 := by
        by_contra h0
        exact hx (mem_closedBall_zero_iff.mpr (radialCutoff_radius one_pos x h0))
      change (radialCutoff 2 1 x : ℂ) • ω = 0
      rw [h, Complex.ofReal_zero, zero_smul]
    tsupport_subset' := by intro x hx; trivial }
  map_add' ω η := by
    apply DFunLike.ext; intro x
    exact smul_add (radialCutoff 2 1 x : ℂ) ω η
  map_smul' c ω := by
    apply DFunLike.ext; intro x
    exact smul_comm (radialCutoff 2 1 x : ℂ) c ω

theorem bump_apply (ω : Fermion 2) (x : Boson 2) : bump ω x = (radialCutoff 2 1 x : ℂ) • ω := rfl

theorem bump_derivative (ω : Fermion 2) (k : Fin 9) (a : ColorIndex 2) (x : Boson 2) :
    coordinateDerivative k a (bump ω) x = (cutoffGradient (radialCutoff 2 1) x (k, a) : ℂ) • ω := by
  have h1 : HasFDerivAt (fun y => (radialCutoff 2 1 y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (radialCutoff 2 1) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((radialCutoff_smooth 1).differentiable (by simp) x).hasFDerivAt
  have h2 := (h1.smul_const ω).fderiv
  change fderiv ℝ (fun y => (radialCutoff 2 1 y : ℂ) • ω) x (EuclideanSpace.single (k, a) 1) = _
  rw [h2]; rfl

/-- Rotations act on `φ ω` through `ω`. -/
theorem rotation_bump {i j : Fin 9} (hij : i ≠ j) (ω : Fermion 2) :
    rot M i j (bump ω) = bump ((-(Complex.I / 4)) • FCP.CoreEstimate.fiberQuadratic M i j ω) := by
  rw [rot_eq _ hij]
  apply DFunLike.ext
  intro x
  obtain ⟨c, hc⟩ := radialCutoff_radial (N := 2) 1
  rw [FCP.CoreEstimate.rotation_apply, bump_apply, bump_apply]
  have h : ∀ a, (x (i, a) : ℂ) • coordinateDerivative j a (bump ω) x - (x (j, a) : ℂ) • coordinateDerivative i a (bump ω) x = 0 := fun a => by
    have e : ∀ k, cutoffGradient (radialCutoff 2 1) x (k, a) = c x * x (k, a) := fun k => by rw [hc]; rfl
    rw [bump_derivative, bump_derivative, e, e, smul_smul, smul_smul, ← sub_smul]
    rw [show (x (i, a) : ℂ) * ((c x * x (j, a) : ℝ) : ℂ) - (x (j, a) : ℂ) * ((c x * x (i, a) : ℝ) : ℂ) = 0 by push_cast; ring, zero_smul]
  rw [Finset.sum_eq_zero fun a _ => h a, smul_zero, zero_sub, map_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1; ring

theorem range_stable : Stable (rot M) (fun _ => True) (LinearMap.range bump) := by
  rintro i j - - _ ⟨ω, rfl⟩
  by_cases hij : i = j
  · have h1 := (FCP.FrameField.rot_rotations M).anti i i
    have h2 : (2 : ℂ) • rot M i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rw [← hij, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · rw [rotation_bump hij]; exact ⟨_, rfl⟩

/-- A vector commutator, applied to a function. -/
theorem eval_vector {V : Type*} [AddCommGroup V] [Module ℂ V] {T x y z : Module.End ℂ V} {p q : Prop} [Decidable p] [Decidable q]
    (h : T * x - x * T = (if p then Complex.I • y else 0) - (if q then Complex.I • z else 0)) (v : V) :
    T (x v) = x (T v) + ((if p then Complex.I • y v else 0) - (if q then Complex.I • z v else 0)) := by
  have h2 := congrArg (fun S : Module.End ℂ V => S v) h
  change T (x v) - x (T v) = _ at h2
  rw [sub_eq_iff_eq_add'.mp h2]
  split_ifs <;> rfl

private theorem rotation_eq (D : AlgebraData 2) (i j : Fin 9) :
    FCP.RotationAlgebra.J (A := FCP.BFSSSU2PhysicalDomainL6G3.SourceEnd 2) (C := ColorIndex 2) D.gamma coord momentum (majorana D) i j =
      FCP.CoreRotation.rotation D i j := rfl

private theorem eval_core (T : FCP.BFSSSU2PhysicalDomainL6G3.SourceEnd 2) (Y : Fin 9 → FCP.BFSSSU2PhysicalDomainL6G3.SourceEnd 2) (i j k : Fin 9) (v : SmoothCore 2)
    (h : T * Y k - Y k * T = (if k = i then Complex.I • Y j else 0) - (if k = j then Complex.I • Y i else 0)) :
    T (Y k v) = Y k (T v) + ((if k = i then Complex.I • Y j v else 0) - (if k = j then Complex.I • Y i v else 0)) :=
  eval_vector (V := SmoothCore 2) h v

attribute [local irreducible] FCP.CoreRotation.rotation in
theorem coord_rotation (D : AlgebraData 2) (i j k : Fin 9) (b : ColorIndex 2) (v : SmoothCore 2) :
    FCP.CoreRotation.rotation D i j (coord k b v) = coord k b (FCP.CoreRotation.rotation D i j v) +
      ((if k = i then Complex.I • coord j b v else 0) - (if k = j then Complex.I • coord i b v else 0)) := by
  have h := @FCP.RotationAlgebra.x_vector (FCP.BFSSSU2PhysicalDomainL6G3.SourceEnd 2) (ColorIndex 2) _ _ _ _ D.gamma coord momentum (majorana D)
    (core_relations D) i j b
  rw [rotation_eq] at h
  exact eval_core (FCP.CoreRotation.rotation D i j) (fun k => coord k b) i j k v (h k)

theorem rot_coord (D : AlgebraData 2) (i j k : Fin 9) (b : ColorIndex 2) (v : SmoothCore 2) :
    rot D i j (coord k b v) = coord k b (rot D i j v) +
      ((if k = i then Complex.I • coord j b v else 0) - (if k = j then Complex.I • coord i b v else 0)) := by
  by_cases hij : i = j
  · have h1 := (FCP.FrameField.rot_rotations D).anti i i
    have h2 : (2 : ℂ) • rot D i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rw [← hij, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_self, add_zero]
  · have h := coord_rotation D i j k b v
    rw [rot_eq _ hij]; exact h

/-- Multiplication by coordinates: a vector of commuting operators. -/
theorem exists_coord (D : AlgebraData 2) : ∃ X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2), FCP.HeavyRaise.Vector (rot D) X ∧
    (∀ k b l d v, X k b (X l d v) = X l d (X k b v)) ∧ ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x := by
  have h1 := rot_coord D
  obtain ⟨X, hX⟩ : ∃ X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2), ∀ k b v, coord k b v = X k b v := ⟨fun k b => coord k b, fun _ _ _ => rfl⟩
  have hx : ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x := fun k c u x => by rw [← hX]; rfl
  refine ⟨X, fun i j k b v => ?_, fun k b l d v => ?_, hx⟩
  · have h := h1 i j k b v
    simp only [hX] at h; exact h
  · apply DFunLike.ext; intro x
    rw [hx, hx, hx, hx]; exact smul_comm _ _ _

/-- The scalar function of the minor. -/
def poly (o i a b : Fin 9) (x : Boson 2) : ℂ :=
  ((x (o, (0 : Fin 3)) : ℂ) + Complex.I * x (i, (0 : Fin 3))) * ((x (a, (1 : Fin 3)) : ℂ) + Complex.I * x (b, (1 : Fin 3))) -
    ((x (o, (1 : Fin 3)) : ℂ) + Complex.I * x (i, (1 : Fin 3))) * ((x (a, (0 : Fin 3)) : ℂ) + Complex.I * x (b, (0 : Fin 3)))

theorem minor_apply {X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)} (hx : ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x)
    (o i a b : Fin 9) (v : SmoothCore 2) (x : Boson 2) : minor X o i a b (0 : Fin 3) (1 : Fin 3) v x = poly o i a b x • v x := by
  have hZ : ∀ (p q : Fin 9) (c : Fin 3) (u : SmoothCore 2), (X p c + Complex.I • X q c) u x = ((x (p, c) : ℂ) + Complex.I * x (q, c)) • u x := fun p q c u => by
    have h : (X p c + Complex.I • X q c) u x = X p c u x + Complex.I • X q c u x := rfl
    rw [h, hx, hx, add_smul, mul_smul]
  have hs : ∀ f g : SmoothCore 2, (f - g) x = f x - g x := fun _ _ => rfl
  unfold minor poly
  rw [hs, hZ, hZ, hZ, hZ, smul_smul, smul_smul, ← sub_smul]

/-- **The heavy space is not zero.** -/
theorem heavy_ne_bot {o i a b a' b' : Fin 9} (hn : [o, i, a, b, a', b'].Nodup) : heavy o i a b a' b' ≠ ⊥ := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn'
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, ⟨ia, ib, ia', ib'⟩, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn'
  -- a point where the bump function is one and the polynomial is not zero
  let p : Boson 2 := WithLp.toLp 2 fun q => if q = (o, (0 : Fin 3)) ∨ q = (a, (1 : Fin 3)) then 1 / 2 else 0
  have hpv : ∀ (k : Fin 9) (c : Fin 3), p (k, c) = if (k = o ∧ c = 0) ∨ (k = a ∧ c = 1) then 1 / 2 else 0 := fun k c => by
    change (if (k, c) = (o, (0 : Fin 3)) ∨ (k, c) = (a, (1 : Fin 3)) then (1 / 2 : ℝ) else 0) = _
    simp only [Prod.mk.injEq]
  have hpoly : poly o i a b p ≠ 0 := by
    unfold poly
    simp only [hpv]
    simp [oa, ia, Ne.symm oi, Ne.symm oa, Ne.symm ob, Ne.symm ab]
  have hpn : ‖p‖ ^ 2 ≤ 1 := by
    rw [FCP.ColourNet.norm_rows]
    have h1 : ∀ k : Fin 9, ∑ c : Fin 3, p (k, c) ^ 2 = (if k = o then 1 / 4 else 0) + (if k = a then 1 / 4 else 0) := fun k => by
      simp only [hpv, Fin.sum_univ_three]
      by_cases h2 : k = o <;> by_cases h3 : k = a
      · exact absurd (h2.symm.trans h3) oa
      all_goals simp [h2, h3, oa, Ne.symm oa]; try norm_num
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  -- a highest-weight vector among the functions `φ ω`
  have hF0 : LinearMap.range bump ≠ ⊥ := fun h => by
    let ω : Fermion 2 := EuclideanSpace.single ⟨0, by positivity⟩ 1
    have h1 : bump ω = 0 := (Submodule.mem_bot ℂ).mp (h ▸ LinearMap.mem_range_self bump ω)
    have h2 : bump ω p = 0 := by rw [h1]; rfl
    rw [bump_apply, radialCutoff_one (by rw [one_mul]; exact hpn), Complex.ofReal_one, one_smul] at h2
    have h3 : ‖ω‖ = 1 := by rw [show ‖ω‖ = ‖(1 : ℂ)‖ from PiLp.norm_single 2 (fun _ => ℂ) _ _, norm_one]
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨v₀, ⟨ω, rfl⟩, h0, ⟨w, hw⟩, hr, N₀, hN⟩ := exists_highest_core (Ne.symm oi) ⟨Ne.symm oa, Ne.symm ia⟩ ⟨Ne.symm ob, Ne.symm ib⟩ ⟨Ne.symm oa', Ne.symm ia'⟩
    ⟨Ne.symm ob', Ne.symm ib'⟩ (LinearMap.range bump) range_stable hF0
  have hp0 : bump ω p ≠ 0 := fun h => h0 (by
    rw [bump_apply, radialCutoff_one (by rw [one_mul]; exact hpn), Complex.ofReal_one, one_smul] at h
    rw [h, map_zero])
  -- raise `N` step by step
  obtain ⟨X, hXv, hXc, hXx⟩ := exists_coord M
  have step : ∀ n : ℕ, ∃ (v : SmoothCore 2) (F : Submodule ℂ (SmoothCore 2)), FiniteDimensional ℂ F ∧ Stable (rot M) (fun _ => True) F ∧ v ∈ F ∧ v p ≠ 0 ∧
      ∃ w' : ℂ, Eqs (rot M) o i a b a' b' w' ((N₀ + n : ℝ) : ℂ) v := fun n => by
    induction n with
    | zero => exact ⟨bump ω, _, inferInstance, range_stable, ⟨ω, rfl⟩, hp0, w, hw, hr, by rw [Nat.cast_zero, add_zero]; exact hN⟩
    | succ n ih =>
      obtain ⟨v, F, f1, f2, f3, f4, w', f5⟩ := ih
      obtain ⟨F', g1, g2, g3⟩ := enlarge_minor hXv f1 f2 o i a b (0 : Fin 3) (1 : Fin 3) f3
      refine ⟨_, F', g1, g2, g3, ?_, w' + 1, ?_⟩
      · rw [minor_apply hXx]; exact smul_ne_zero hpoly f4
      · have h := raise_minor hXv hXc hn (0 : Fin 3) (1 : Fin 3) f5
        have e : ((N₀ + (n + 1 : ℕ) : ℝ) : ℂ) = ((N₀ + n : ℝ) : ℂ) + 1 := by push_cast; ring
        rw [e]; exact h
  obtain ⟨n, hn3⟩ := exists_nat_ge (3 - N₀)
  obtain ⟨v, F, f1, f2, f3, f4, w', f5⟩ := step n
  have hle : generated (rot M) (fun _ => True) {v} ≤ F := generated_le (Set.singleton_subset_iff.mpr f3) f2
  have hfin : FiniteDimensional ℂ (generated (rot M) (fun _ => True) {v}) := Submodule.finiteDimensional_of_le hle
  refine fun h => f4 ?_
  have hv : v ∈ heavy o i a b a' b' := ⟨_, ⟨hfin, generated_stable _ _ _, fun U hU hs h1 => by
    obtain ⟨u, hu, hu0, k1, k2, k3⟩ := cyclic_meets coreToL2 coreToL2_injective rot_symmetric f5 hfin U hU hs h1
    exact ⟨u, hu, hu0, w', N₀ + n, by linarith, k1, k2, k3⟩⟩, mem_generated _ _ _ rfl⟩
  rw [h, Submodule.mem_bot] at hv
  rw [hv]; rfl

#print axioms heavy_ne_bot
end
end FCP.HeavyNonzero
