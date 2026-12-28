import PartSpectrum
import AngularGrowth
import SectorStatements

/-! LOCAL CANDIDATE, not qualified. The statements about the discrete part with the odd sectors, with their definitions written out, for reading.

`P₀`: the original gauge-invariant `L²` states. `H₀`: the original relative SU(2) Hamiltonian on them. `Q α`: its sixteen closed charges. `J a b`: the generator of the original rotation in the plane `(a, b)` on core functions (smooth, compactly supported). `toL2`: a core function as a state. `K n`: the rotation sector `(n,0,0,0)` of SEC1.
`o, i, a, b, a', b'` are six different axes; the planes `(o,i)`, `(a,b)`, `(a',b')` carry the first three rotation labels. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.PartStatements
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.ReducedSpectrum FCP.ClosedMultiplet FCP.ChargeClosure FCP.PartSpectrum FCP.DiscretePart FCP.ExtendedPart
open FCP.BFSSNAG0 FCP.BFSSNAG1 FCP.BFSSNAG2 FCP.BFSSCSQF0 FCP.BFSSCSQF1 FCP.BFSSCSQF2 FCP.BFSSICDA0 FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.Sector (K)

local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
local notation "Q" => individualPhysicalOperator FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "J" => FCP.SliceTypeBound.rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "toL2" => coreToL2 (N := 2)

/-! ### Definitions. -/
section Unfold
variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `W` is stable under the operators `A a`. -/
theorem stable_iff (A : κ → E →ₗ.[ℂ] E) (W : Submodule ℂ E) : Stable A W ↔ ∀ a, ∀ u : (A a).domain, (u : E) ∈ W → A a u ∈ W := Iff.rfl

/-- The smallest closed subspace that contains `S` and is stable. -/
theorem mem_generated (A : κ → E →ₗ.[ℂ] E) (S : Set E) (u : E) : u ∈ Generated A S ↔ ∀ W : Submodule ℂ E, IsClosed (W : Set E) → S ⊆ W → Stable A W → u ∈ W := by
  rw [Generated, Submodule.mem_sInf]
  exact ⟨fun h W h1 h2 h3 => h W ⟨h1, h2, h3⟩, fun h W hW => h W hW.1 hW.2.1 hW.2.2⟩

/-- `W` reduces `T`: the orthogonal projection onto `W` keeps the domain of `T` and commutes with `T`. -/
theorem reduces_iff (T : E →ₗ.[ℂ] E) (W : Submodule ℂ E) : Reduces T W ↔ ∀ u : T.domain, ∃ u' : T.domain, (u' : E) ∈ W ∧ (u : E) - u' ∈ Wᗮ ∧ T u' ∈ W ∧ T u - T u' ∈ Wᗮ := Iff.rfl

theorem isProj_iff (P : E →L[ℂ] E) (W : Submodule ℂ E) : IsProj P W ↔ (∀ u, P u = u ↔ u ∈ W) ∧ (∀ u, P (P u) = P u) ∧ ∀ u v, inner ℂ (P u) v = inner ℂ u (P v) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- `eigenspace H l`: the vectors `u` in the domain of `H` with `H u = l u`. -/
theorem eigen_iff (H : E →ₗ.[ℂ] E) (l : ℂ) (u : E) : u ∈ eigenspace H l ↔ ∃ h : u ∈ H.domain, H ⟨u, h⟩ = l • u := mem_eigenspace

/-- `l ∈ Levels H W`: `l` is an eigenvalue of `H` with an eigenvector in `W`. -/
theorem mem_levels (H : E →ₗ.[ℂ] E) (W : Submodule ℂ E) (l : ℝ) : l ∈ Levels H W ↔ ∃ u ∈ W, u ≠ 0 ∧ u ∈ eigenspace H (l : ℂ) := Iff.rfl

theorem meets_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Fin 9 → Fin 9 → Module.End ℂ V) (W : Submodule ℂ V) : FCP.HeavySplit.Meets T (FCP.OddSpace.equations T) W ↔
    ∀ U ≤ W, (∀ c d, ∀ w ∈ U, T c d w ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ ℓ : ℤ, Odd ℓ ∧ FCP.OddLevel.HW T (ℓ : ℂ) v := by
  constructor
  · intro h U hU hs h0
    obtain ⟨v, hv, v0, h7⟩ := h U hU (fun c d _ _ => hs c d) h0
    exact ⟨v, hv, v0, (FCP.OddSpace.equations_iff T v).mp h7⟩
  · intro h U hU hs h0
    obtain ⟨v, hv, v0, h7⟩ := h U hU (fun c d => hs c d trivial trivial) h0
    exact ⟨v, hv, v0, (FCP.OddSpace.equations_iff T v).mpr h7⟩
end Unfold

/-- Six different axes. -/
def Six (o i a b a' b' : Fin 9) : Prop := [o, i, a, b, a', b'].Nodup

/-- `u` is a **heavy core function**: it comes from a gauge-invariant core function in a finite-dimensional rotation-stable space, every nonzero stable subspace of which contains a nonzero `v` killed by the raising operators of the first plane and with `(J_ab + J_a'b') v = N v` for some real `N ≥ 3`. -/
theorem heavy_iff (o i a b a' b' : Fin 9) (u : P₀) : u ∈ heavyCore o i a b a' b' ↔ ∃ f ∈ (G).invariantCore, toL2 f = u ∧ ∃ W : Submodule ℂ (SmoothCore 2), f ∈ W ∧ FiniteDimensional ℂ W ∧ (∀ c d, ∀ w ∈ W, J c d w ∈ W) ∧
    ∀ U ≤ W, (∀ c d, ∀ w ∈ U, J c d w ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ (w : ℂ) (N : ℝ), 3 ≤ N ∧ J o i v = w • v ∧ (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = (N : ℂ) • v := by
  constructor
  · rintro ⟨f, ⟨⟨W, ⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨f, h5, h6, W, h4, h1, fun c d => h2 c d trivial trivial, fun U hU hs => h3 U hU fun c d _ _ => hs c d⟩
  · rintro ⟨f, h5, h6, W, h4, h1, h2, h3⟩
    exact ⟨f, ⟨⟨W, ⟨h1, fun c d _ _ => h2 c d, fun U hU hs => h3 U hU fun c d => hs c d trivial trivial⟩, h4⟩, h5⟩, h6⟩

/-- `u` is a **core function of odd type**: the same with highest-weight vectors of type `(ℓ,0,0,0)`, `ℓ` odd. -/
theorem odd_iff (u : P₀) : u ∈ oddCore ↔ ∃ f ∈ (G).invariantCore, toL2 f = u ∧ ∃ W : Submodule ℂ (SmoothCore 2), f ∈ W ∧ FiniteDimensional ℂ W ∧ (∀ c d, ∀ w ∈ W, J c d w ∈ W) ∧
    ∀ U ≤ W, (∀ c d, ∀ w ∈ U, J c d w ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ ℓ : ℤ, Odd ℓ ∧ FCP.OddLevel.HW J (ℓ : ℂ) v := by
  constructor
  · rintro ⟨f, ⟨⟨W, h1, h2, h3, h4⟩, h5⟩, h6⟩
    exact ⟨f, h5, h6, W, h4, h1, fun c d => h2 c d trivial trivial, (meets_iff _ W).mp h3⟩
  · rintro ⟨f, h5, h6, W, h4, h1, h2, h3⟩
    exact ⟨f, ⟨⟨W, h1, fun c d _ _ => h2 c d, (meets_iff _ W).mpr h3, h4⟩, h5⟩, h6⟩

variable {o i a b a' b' : Fin 9}

/-- **`K⁺`.** The smallest closed subspace of `P₀` that contains the heavy core functions and the core functions of odd type and is stable under the sixteen charges. -/
def Kplus (o i a b a' b' : Fin 9) : Submodule ℂ P₀ := Generated Q (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ P₀)
/-- **`K` of CLA7.** The same without the odd functions. -/
def Kheavy (o i a b a' b' : Fin 9) : Submodule ℂ P₀ := Generated Q (heavyCore o i a b a' b' : Submodule ℂ P₀)

theorem Six.axes (h : Six o i a b a' b') : FCP.FrozenForm.Axes o a b a' b' :=
  ⟨List.Nodup.sublist (by simp) (show [o, i, a, b, a', b'].Nodup from h)⟩
theorem Six.ne (h : Six o i a b a' b') : i ≠ o := fun e => by
  have h1 := (List.nodup_cons.mp (show [o, i, a, b, a', b'].Nodup from h)).1
  exact h1 (by rw [e]; exact List.mem_cons_self)

theorem plus_part (h : Six o i a b a' b') : FCP.ChargeClosure.DiscretePart Q H₀ (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ P₀) (Kplus o i a b a' b') := by
  have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
  obtain ⟨K', h'⟩ := FCP.ExtendedPart.main_theorem h.axes h.ne
  unfold Kplus; rw [generated_eq h']; exact h'
theorem heavy_part (h : Six o i a b a' b') : FCP.ChargeClosure.DiscretePart Q H₀ (heavyCore o i a b a' b' : Submodule ℂ P₀) (Kheavy o i a b a' b') := by
  have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
  obtain ⟨K', h'⟩ := FCP.DiscretePart.main_theorem h.axes h.ne
  unfold Kheavy; rw [generated_eq h']; exact h'

theorem selfAdjoint : have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
    IsSelfAdjoint H₀ := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint _ _
theorem nonneg (u : (H₀).domain) : 0 ≤ (inner ℂ (H₀ u) (u : P₀)).re := FCP.SpectrumIff.smul_nonneg_form (originalMinimalPhysicalHilbertChargeAdjointSquare_nonneg _ _) rfl u

/-- Every sector `(n,0,0,0)` with `n` odd has infinitely many eigenvalues. -/
theorem odd_levels {n : ℕ} (hn : Odd n) : (Levels H₀ (K n)).Infinite := by
  obtain ⟨Λ, h4, -, h5, -⟩ := FCP.SectorStatements.S7c hn
  refine h5.mono fun l hl => ?_
  obtain ⟨u, h6, h7, x, h8, h9⟩ := (h4 l).mp hl
  have h10 : (x : P₀) = u := Subtype.ext h8
  refine ⟨u, h6, h7, ?_⟩
  rw [← h10]; exact mem_eigenspace.mpr ⟨x.2, h9⟩

/-! ### The statements. -/

/-- **D1.** `K⁺` reduces every charge and `H₀`. -/
theorem D1 (h : Six o i a b a' b') : (∀ α, Reduces (Q α) (Kplus o i a b a' b')) ∧ Reduces H₀ (Kplus o i a b a' b') := ⟨(plus_part h).charges, (plus_part h).hamiltonian⟩

/-- **D2. `K⁺`: purely discrete and positive.** The part of `H₀` in `K⁺` is self-adjoint. Its spectrum, as a set of complex numbers, is the set of the eigenvalues of `H₀` with an eigenvector in `K⁺`. This set is infinite, has finitely many elements below any bound and is bounded below by some `ε > 0`. -/
theorem D2 (h : Six o i a b a' b') : ∃ P : P₀ →L[ℂ] P₀, IsProj P (Kplus o i a b a' b') ∧ ∃ hc : Commutes H₀ P,
    (have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
     have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe
     IsSelfAdjoint (part H₀ P hc)) ∧
    spectrumSet (part H₀ P hc) = {z : ℂ | ∃ l ∈ Levels H₀ (Kplus o i a b a' b'), z = (l : ℝ)} ∧ (Levels H₀ (Kplus o i a b a' b')).Infinite ∧ (∀ L, {l ∈ Levels H₀ (Kplus o i a b a' b') | l ≤ L}.Finite) ∧
    ∃ ε > 0, ∀ l ∈ Levels H₀ (Kplus o i a b a' b'), ε ≤ l := by
  have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
  exact inside_all (plus_part h) selfAdjoint (contains_sector (plus_part h) odd_one) (odd_levels odd_one)

/-- **D3.** Finite multiplicities in `K⁺`, and the eigenvectors in `K⁺` span a dense subspace of `K⁺`. -/
theorem D3 (h : Six o i a b a' b') : (∀ l : ℝ, FiniteDimensional ℂ ↥(eigenspace H₀ (l : ℂ) ⊓ Kplus o i a b a' b')) ∧ (⨆ l : ℝ, eigenspace H₀ (l : ℂ) ⊓ Kplus o i a b a' b').topologicalClosure = Kplus o i a b a' b' :=
  ⟨(plus_part h).finite, (plus_part h).complete⟩

/-- **D4. The complement.** The part of `H₀` in the orthogonal complement of `K⁺` is self-adjoint, and its spectrum, as a set of complex numbers, is `[0, ∞)`. -/
theorem D4 (h : Six o i a b a' b') : ∃ P : P₀ →L[ℂ] P₀, IsProj P (Kplus o i a b a' b')ᗮ ∧ ∃ hc : Commutes H₀ P,
    (have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
     have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe
     IsSelfAdjoint (part H₀ P hc)) ∧ spectrumSet (part H₀ P hc) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  have : CompleteSpace P₀ := (G).physicalSpace_closed.isComplete.completeSpace_coe
  exact outside (plus_part h) selfAdjoint nonneg

/-- **D5.** `K⁺` contains the space of CLA7 and every sector `(n,0,0,0)` with `n` odd. -/
theorem D5 (h : Six o i a b a' b') : Kheavy o i a b a' b' ≤ Kplus o i a b a' b' ∧ ∀ n : ℕ, Odd n → K n ≤ Kplus o i a b a' b' :=
  ⟨contains_heavy (heavy_part h) (plus_part h), fun _ hn => contains_sector (plus_part h) hn⟩

/-- **D6.** Every zero-energy state is orthogonal to `K⁺`. -/
theorem D6 (h : Six o i a b a' b') (u : (H₀).domain) (hu : H₀ u = 0) : (u : P₀) ∈ (Kplus o i a b a' b')ᗮ := (plus_part h).zero_mode u hu

/-- **D7. All odd sectors together.** One `ε > 0` is a lower bound for the eigenvalues in all sectors `(n,0,0,0)`, `n` odd. Below any bound only finitely many of these sectors have an eigenvalue. -/
theorem D7 : (∃ ε > 0, ∀ n : ℕ, Odd n → ∀ l ∈ Levels H₀ (K n), ε ≤ l) ∧ ∀ L : ℝ, {n : ℕ | Odd n ∧ ∃ l ∈ Levels H₀ (K n), l ≤ L}.Finite := by
  obtain ⟨⟨ε, h1, h2⟩, h3⟩ := odd_uniform (o := 8) (i := 7) (a := 0) (b := 1) (a' := 2) (b' := 3) ⟨by decide⟩ (by decide)
  exact ⟨⟨ε, h1, fun n hn l hl => h2 n hn l ((levels_iff _ _ l).mp hl)⟩, fun L => (h3 L).subset fun n ⟨hn, l, hl, h4⟩ => ⟨hn, l, h4, (levels_iff _ _ l).mp hl⟩⟩

/-- **D8. Growth.** There are `a > 0` and `C, s ≥ 0`, the same for all odd `n`, with `a max(n - s, 0)² ≤ (l + C)³` for every eigenvalue `l` in the sector `(n,0,0,0)`. -/
theorem D8 : ∃ a C s : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 ≤ s ∧ ∀ n : ℕ, Odd n → ∀ l ∈ Levels H₀ (K n), a * max (n - s) 0 ^ 2 ≤ (l + C) ^ 3 := by
  obtain ⟨a, C, s, h1, h2, h3, h4⟩ := FCP.AngularGrowth.growth
  exact ⟨a, C, s, h1, h2, h3, fun n hn l hl => (h4 n hn l ((levels_iff _ _ l).mp hl)).2⟩

/-- D7 and D8 are not empty: every sector with `n` odd has infinitely many eigenvalues. -/
theorem D9 {n : ℕ} (hn : Odd n) : (Levels H₀ (K n)).Infinite := odd_levels hn

#print axioms stable_iff
#print axioms mem_generated
#print axioms reduces_iff
#print axioms isProj_iff
#print axioms eigen_iff
#print axioms mem_levels
#print axioms heavy_iff
#print axioms odd_iff
#print axioms D1
#print axioms D2
#print axioms D3
#print axioms D4
#print axioms D5
#print axioms D6
#print axioms D7
#print axioms D8
#print axioms D9
end
end FCP.PartStatements
