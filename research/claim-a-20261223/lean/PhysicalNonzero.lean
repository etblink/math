import HeavySplit
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG0AOriginalBosonGram

/-! LOCAL CANDIDATE, not qualified. There are nonzero gauge-invariant heavy core functions, for every choice of axes.

Start with `φ(|x|) ω`, `ω` the gauge-invariant Fock vacuum, and pass to a highest-weight vector in the stable space of gauge-invariant functions `φ(|x|) ω'`. Then
multiply by `(Z·Z)(Y·Y) - (Z·Y)²`, `Z = x_o + i x_i`, `Y = x_a + i x_b`, products over colour. It is gauge invariant, is the sum of the squares of the three minors of
`HeavyRaise`, and so raises `N` by two. -/
set_option autoImplicit false

namespace FCP.PhysicalNonzero
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.TypeStates FCP.HeavySpace FCP.HeavyRaise FCP.HeavyNonzero FCP.HeavySplit FCP.WeakRotation

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Algebra
variable {ι κ V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V] {J : ι → ι → Module.End ℂ V}

omit [DecidableEq ι] in
theorem eqs_add {o i a b a' b' : ι} {w N : ℂ} {u v : V} (hu : Eqs J o i a b a' b' w N u) (hv : Eqs J o i a b a' b' w N v) : Eqs J o i a b a' b' w N (u + v) := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨k1, k2, k3⟩ := hv
  refine ⟨by rw [map_add, h1, k1, smul_add], fun k ko ki => by rw [map_add, map_add, h2 k ko ki, k2 k ko ki, smul_add], ?_⟩
  rw [map_add, map_add, smul_add, ← h3, ← k3]; abel

/-- The sum of the squares of the three minors. -/
def gramOp (X : ι → Fin 3 → Module.End ℂ V) (o i a b : ι) (v : V) : V :=
  minor X o i a b 0 1 (minor X o i a b 0 1 v) + minor X o i a b 0 2 (minor X o i a b 0 2 v) + minor X o i a b 1 2 (minor X o i a b 1 2 v)

theorem raise_gram {X : ι → Fin 3 → Module.End ℂ V} (hX : Vector J X) (hc : ∀ k b l d v, X k b (X l d v) = X l d (X k b v)) {o i a b a' b' : ι}
    (hn : [o, i, a, b, a', b'].Nodup) {w N : ℂ} {v : V} (hv : Eqs J o i a b a' b' w N v) : Eqs J o i a b a' b' (w + 1 + 1) (N + 1 + 1) (gramOp X o i a b v) :=
  have h : ∀ c d : Fin 3, Eqs J o i a b a' b' (w + 1 + 1) (N + 1 + 1) (minor X o i a b c d (minor X o i a b c d v)) := fun c d =>
    raise_minor hX hc hn c d (raise_minor hX hc hn c d hv)
  eqs_add (eqs_add (h 0 1) (h 0 2)) (h 1 2)

theorem enlarge_gram [Finite ι] {X : ι → Fin 3 → Module.End ℂ V} (hX : Vector J X) {F : Submodule ℂ V} (hf : FiniteDimensional ℂ F)
    (hs : Stable J (fun _ => True) F) (o i a b : ι) {v : V} (hv : v ∈ F) :
    ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ gramOp X o i a b v ∈ F' := by
  have h : ∀ c d : Fin 3, ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ minor X o i a b c d (minor X o i a b c d v) ∈ F' := fun c d => by
    obtain ⟨F₁, f1, s1, m1⟩ := enlarge_minor hX hf hs o i a b c d hv
    exact enlarge_minor hX f1 s1 o i a b c d m1
  obtain ⟨F₁, f1, s1, m1⟩ := h 0 1
  obtain ⟨F₂, f2, s2, m2⟩ := h 0 2
  obtain ⟨F₃, f3, s3, m3⟩ := h 1 2
  refine ⟨F₁ ⊔ F₂ ⊔ F₃, inferInstance, ?_, Submodule.add_mem_sup (Submodule.add_mem_sup m1 m2) m3⟩
  have sup : ∀ {A B : Submodule ℂ V}, Stable J (fun _ => True) A → Stable J (fun _ => True) B → Stable J (fun _ => True) (A ⊔ B) := fun h1 h2 c d _ _ w hw => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]; exact Submodule.add_mem_sup (h1 c d trivial trivial x hx) (h2 c d trivial trivial y hy)
  exact sup (sup s1 s2) s3

/-- Infinitely many different eigenvalues make the space infinite dimensional. -/
theorem infinite_of_weights {V : Type*} [AddCommGroup V] [Module ℂ V] (D : Submodule ℂ V) (T : Module.End ℂ V) (N : ℝ)
    (h : ∀ n : ℕ, ∃ v ∈ D, v ≠ 0 ∧ T v = ((N + 2 * n : ℝ) : ℂ) • v) : ¬ FiniteDimensional ℂ D := fun hf => by
  choose v hv hv0 hvN using h
  have h1 : LinearIndependent ℂ v := Module.End.eigenvectors_linearIndependent' T (fun n : ℕ => ((N + 2 * n : ℝ) : ℂ))
    (fun n m h => by
      have h2 : N + 2 * (n : ℝ) = N + 2 * (m : ℝ) := Complex.ofReal_injective h
      exact Nat.cast_injective (R := ℝ) (by linarith)) v fun n => ⟨Module.End.mem_eigenspace_iff.mpr (hvN n), hv0 n⟩
  let v' : ℕ → D := fun n => ⟨v n, hv n⟩
  have h2 : LinearIndependent ℂ v' := LinearIndependent.of_comp D.subtype h1
  have := h2.finite
  exact not_finite ℕ
end Algebra

section Scalar

/-- Colour inner product of two rows. -/
def row (x : Boson 2) (j k : Fin 9) : ℝ := x (j, (0 : Fin 3)) * x (k, (0 : Fin 3)) + x (j, (1 : Fin 3)) * x (k, (1 : Fin 3)) + x (j, (2 : Fin 3)) * x (k, (2 : Fin 3))

theorem row_gauge (g : GaugeGroup 2) (x : Boson 2) (j k : Fin 9) : row ((G).boson g x) j k = row x j k := by
  have e : ∀ y : Boson 2, row y j k = FCP.BFSSIBIG0AOriginalBosonGram.originalGram y j k := fun y => by
    unfold FCP.BFSSIBIG0AOriginalBosonGram.originalGram
    rw [PiLp.inner_apply]
    refine Eq.trans ?_ (Fin.sum_univ_three _).symm
    unfold row
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  rw [e, e]; exact FCP.BFSSIBIG0AOriginalBosonGram.originalGram_gauge g x j k

/-- The minor as a scalar function. -/
def poly (o i a b : Fin 9) (c d : Fin 3) (x : Boson 2) : ℂ :=
  ((x (o, c) : ℂ) + Complex.I * x (i, c)) * ((x (a, d) : ℂ) + Complex.I * x (b, d)) - ((x (o, d) : ℂ) + Complex.I * x (i, d)) * ((x (a, c) : ℂ) + Complex.I * x (b, c))

theorem minor_apply {X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)} (hx : ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x)
    (o i a b : Fin 9) (c d : Fin 3) (v : SmoothCore 2) (x : Boson 2) : minor X o i a b c d v x = poly o i a b c d x • v x := by
  have hZ : ∀ (p q : Fin 9) (c : Fin 3) (u : SmoothCore 2), (X p c + Complex.I • X q c) u x = ((x (p, c) : ℂ) + Complex.I * x (q, c)) • u x := fun p q c u => by
    have h : (X p c + Complex.I • X q c) u x = X p c u x + Complex.I • X q c u x := rfl
    rw [h, hx, hx, add_smul, mul_smul]
  have hs : ∀ f g : SmoothCore 2, (f - g) x = f x - g x := fun _ _ => rfl
  unfold minor poly
  rw [hs, hZ, hZ, hZ, hZ, smul_smul, smul_smul, ← sub_smul]

/-- `(Z·Z)(Y·Y) - (Z·Y)²` through colour inner products. -/
def gramPoly (o i a b : Fin 9) (x : Boson 2) : ℂ :=
  ((row x o o : ℂ) - row x i i + 2 * Complex.I * row x o i) * ((row x a a : ℂ) - row x b b + 2 * Complex.I * row x a b) -
    ((row x o a : ℂ) - row x i b + Complex.I * (row x o b + row x i a)) ^ 2

theorem gramPoly_eq (o i a b : Fin 9) (x : Boson 2) :
    poly o i a b 0 1 x * poly o i a b 0 1 x + poly o i a b 0 2 x * poly o i a b 0 2 x + poly o i a b 1 2 x * poly o i a b 1 2 x = gramPoly o i a b x := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  unfold poly gramPoly row
  push_cast
  ring_nf
  simp only [h2, h3, h4]
  ring

theorem gramOp_apply {X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)} (hx : ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x)
    (o i a b : Fin 9) (v : SmoothCore 2) (x : Boson 2) : gramOp X o i a b v x = gramPoly o i a b x • v x := by
  have hs : ∀ f g : SmoothCore 2, (f + g) x = f x + g x := fun _ _ => rfl
  unfold gramOp
  rw [hs, hs, minor_apply hx, minor_apply hx, minor_apply hx, minor_apply hx, minor_apply hx, minor_apply hx, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul,
    gramPoly_eq]

theorem gramOp_invariant {X : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)} (hx : ∀ k (c : Fin 3) (u : SmoothCore 2) (x : Boson 2), X k c u x = (x (k, c) : ℂ) • u x)
    (o i a b : Fin 9) {v : SmoothCore 2} (hv : v ∈ (G).invariantCore) : gramOp X o i a b v ∈ (G).invariantCore :=
  FCP.Approximation.mem_invariantCore _ fun g x => by
    rw [gramOp_apply hx, gramOp_apply hx, map_smul]
    have h1 : gramPoly o i a b ((G).boson g x) = gramPoly o i a b x := by unfold gramPoly; simp only [row_gauge]
    rw [h1]
    exact congrArg _ ((G).invariantCore_equivariant ⟨v, hv⟩ g x)
end Scalar

/-- A nonzero gauge-invariant fermion vector: the Fock vacuum. -/
theorem exists_vacuum : ∃ ω : Fermion 2, ω ≠ 0 ∧ ∀ g : GaugeGroup 2, (G).fermion g ω = ω := by
  refine ⟨FCP.BFSSSU2GaugeG4B.fermionVacuum, fun hz => ?_, fun g => FCP.BFSSSU2GaugeG4B.fermionGaugeLinearEquiv_vacuum g⟩
  have hz' : FCP.BFSSSU2GaugeG4B.fockAlgebraToBFSS (1 : OAI.Laughlin.Fock.Space 23) = 0 := hz
  have h1 : (1 : OAI.Laughlin.Fock.Space 23) = 0 := FCP.BFSSSU2GaugeG4B.fockAlgebraToBFSS.injective (by rw [hz', map_zero])
  exact one_ne_zero h1

theorem bump_invariant {ω : Fermion 2} (hω : ∀ g : GaugeGroup 2, (G).fermion g ω = ω) : bump ω ∈ (G).invariantCore :=
  FCP.Approximation.mem_invariantCore _ fun g x => by
    have h2 : radialCutoff 2 1 ((G).boson g x) = radialCutoff 2 1 x := by unfold radialCutoff; rw [LinearIsometryEquiv.norm_map]
    rw [bump_apply, bump_apply, h2, map_smul, hω]

/-- **Gauge-invariant heavy core functions exist**, with infinitely many weights. -/
theorem exists_physical {o i a b a' b' : Fin 9} (hn : [o, i, a, b, a', b'].Nodup) : ∃ N : ℝ, ∀ n : ℕ, ∃ v ∈ physical o i a b a' b', v ≠ 0 ∧
    (rot M a b + rot M a' b') v = ((N + 2 * n : ℝ) : ℂ) • v := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn'
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, ⟨ia, ib, ia', ib'⟩, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn'
  -- a point where the bump function is one and the polynomial is not zero
  let p : Boson 2 := WithLp.toLp 2 fun q => if q = (o, (0 : Fin 3)) ∨ q = (a, (1 : Fin 3)) then 1 / 2 else 0
  have hpv : ∀ (k : Fin 9) (c : Fin 3), p (k, c) = if (k = o ∧ c = 0) ∨ (k = a ∧ c = 1) then 1 / 2 else 0 := fun k c => by
    change (if (k, c) = (o, (0 : Fin 3)) ∨ (k, c) = (a, (1 : Fin 3)) then (1 / 2 : ℝ) else 0) = _
    simp only [Prod.mk.injEq]
  have hpoly : gramPoly o i a b p ≠ 0 := by
    unfold gramPoly row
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
  have hbp : ∀ ω, bump ω p = ω := fun ω => by rw [bump_apply, radialCutoff_one (by rw [one_mul]; exact hpn), Complex.ofReal_one, one_smul]
  -- a highest-weight vector among the gauge-invariant functions `φ ω`
  let U : Submodule ℂ (SmoothCore 2) := LinearMap.range bump ⊓ (G).invariantCore
  have hUf : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le inf_le_left
  have hUs : Stable (rot M) (fun _ => True) U := fun c d _ _ w hw => ⟨range_stable c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩
  obtain ⟨ω₀, hω0, hω⟩ := exists_vacuum
  have hU0 : U ≠ ⊥ := fun h => hω0 (by
    have h1 : bump ω₀ ∈ U := ⟨⟨ω₀, rfl⟩, bump_invariant hω⟩
    rw [h, Submodule.mem_bot] at h1
    rw [← hbp ω₀, h1]; rfl)
  obtain ⟨v₀, hv₀, h0, ⟨w, hw⟩, hr, N₀, hN⟩ := exists_highest_core (Ne.symm oi) ⟨Ne.symm oa, Ne.symm ia⟩ ⟨Ne.symm ob, Ne.symm ib⟩ ⟨Ne.symm oa', Ne.symm ia'⟩
    ⟨Ne.symm ob', Ne.symm ib'⟩ U hUs hU0
  have hp0 : v₀ p ≠ 0 := by
    obtain ⟨⟨ω, rfl⟩, -⟩ := hv₀
    rw [hbp]; exact fun h => h0 (by rw [h, map_zero])
  -- raise `N` step by step
  obtain ⟨X, hXv, hXc, hXx⟩ := exists_coord M
  have step : ∀ n : ℕ, ∃ (v : SmoothCore 2) (F : Submodule ℂ (SmoothCore 2)), FiniteDimensional ℂ F ∧ Stable (rot M) (fun _ => True) F ∧ v ∈ F ∧ v p ≠ 0 ∧
      v ∈ (G).invariantCore ∧ ∃ w' : ℂ, Eqs (rot M) o i a b a' b' w' ((N₀ + 2 * n : ℝ) : ℂ) v := fun n => by
    induction n with
    | zero => exact ⟨v₀, U, hUf, hUs, hv₀, hp0, hv₀.2, w, hw, hr, by rw [Nat.cast_zero, mul_zero, add_zero]; exact hN⟩
    | succ n ih =>
      obtain ⟨v, F, f1, f2, f3, f4, f6, w', f5⟩ := ih
      obtain ⟨F', g1, g2, g3⟩ := enlarge_gram hXv f1 f2 o i a b f3
      refine ⟨_, F', g1, g2, g3, ?_, gramOp_invariant hXx o i a b f6, w' + 1 + 1, ?_⟩
      · rw [gramOp_apply hXx]; exact smul_ne_zero hpoly f4
      · have h := raise_gram hXv hXc hn f5
        have e : ((N₀ + 2 * (n + 1 : ℕ) : ℝ) : ℂ) = ((N₀ + 2 * n : ℝ) : ℂ) + 1 + 1 := by push_cast; ring
        rw [e]; exact h
  obtain ⟨m, hm⟩ := exists_nat_ge (3 - N₀)
  refine ⟨N₀ + 2 * m, fun n => ?_⟩
  obtain ⟨v, F, f1, f2, f3, f4, f6, w', f5⟩ := step (m + n)
  have hle : generated (rot M) (fun _ => True) {v} ≤ F := generated_le (Set.singleton_subset_iff.mpr f3) f2
  have hfin : FiniteDimensional ℂ (generated (rot M) (fun _ => True) {v}) := Submodule.finiteDimensional_of_le hle
  refine ⟨v, ⟨⟨_, ⟨hfin, generated_stable _ _ _, fun U hU hs h1 => ?_⟩, mem_generated _ _ _ rfl⟩, f6⟩, fun h => f4 (by rw [h]; rfl), ?_⟩
  · obtain ⟨u, hu, hu0, k1, k2, k3⟩ := cyclic_meets coreToL2 coreToL2_injective rot_symmetric f5 hfin U hU hs h1
    refine ⟨u, hu, hu0, w', N₀ + 2 * (m + n : ℕ), ?_, k1, k2, k3⟩
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  · rw [LinearMap.add_apply, f5.2.2]
    congr 2; push_cast; ring

theorem physical_ne_bot {o i a b a' b' : Fin 9} (hn : [o, i, a, b, a', b'].Nodup) : physical o i a b a' b' ≠ ⊥ := fun h => by
  obtain ⟨N, hN⟩ := exists_physical hn
  obtain ⟨v, hv, hv0, -⟩ := hN 0
  rw [h, Submodule.mem_bot] at hv
  exact hv0 hv

/-- The space of gauge-invariant heavy core functions is infinite dimensional. -/
theorem physical_infinite {o i a b a' b' : Fin 9} (hn : [o, i, a, b, a', b'].Nodup) : ¬ FiniteDimensional ℂ (physical o i a b a' b') := by
  obtain ⟨N, hN⟩ := exists_physical hn
  exact infinite_of_weights _ _ N hN

#print axioms physical_ne_bot
#print axioms physical_infinite
end
end FCP.PhysicalNonzero
