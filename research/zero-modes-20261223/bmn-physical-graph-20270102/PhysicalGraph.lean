import LiteralFullBinding
namespace FCP.BMNMassCov
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators
variable {N : ℕ}
def restrictedNativeCoreGraph (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N)) :
    Submodule ℂ (MassGraphCarrier N) :=
  LinearMap.range ((coreToL2.comp (P.comap coreToL2).subtype).prod
    ((nativeChargeVector M m).comp (P.comap coreToL2).subtype))

def restrictedNativeClosedGraph (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N)) :
    Submodule ℂ (MassGraphCarrier N) :=
  (restrictedNativeCoreGraph M m P).topologicalClosure

theorem restricted_native_subset (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N)) :
    restrictedNativeClosedGraph M m P ≤ nativeClosedGraph M m := by
  apply Submodule.topologicalClosure_mono
  rintro p ⟨f, rfl⟩
  exact ⟨f.val, rfl⟩

theorem restricted_native_input (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N))
    (hclosed : IsClosed (P : Set (FullL2 N))) {p : MassGraphCarrier N}
    (hp : p ∈ restrictedNativeClosedGraph M m P) : p.1 ∈ P := by
  have hC : IsClosed ((fun p : MassGraphCarrier N => p.1) ⁻¹' (P : Set (FullL2 N))) :=
    hclosed.preimage continuous_fst
  have hsub : (restrictedNativeCoreGraph M m P : Set (MassGraphCarrier N)) ⊆
      (fun p : MassGraphCarrier N => p.1) ⁻¹' (P : Set (FullL2 N)) := by
    rintro p ⟨f, rfl⟩
    exact f.property
  exact closure_minimal hsub hC hp

def nativeAverageGraph (A : FullL2 N →L[ℂ] FullL2 N) (p : MassGraphCarrier N) :
    MassGraphCarrier N := (A p.1, fun a => A (p.2 a))

theorem nativeAverageGraph_continuous (A : FullL2 N →L[ℂ] FullL2 N) :
    Continuous (nativeAverageGraph A) :=
  (A.continuous.comp continuous_fst).prodMk
    (continuous_pi fun a => A.continuous.comp ((continuous_apply a).comp continuous_snd))

theorem average_maps_restricted (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N))
    (A : FullL2 N →L[ℂ] FullL2 N) (B : SmoothCore N → SmoothCore N)
    (hB : ∀ f, coreToL2 (B f) ∈ P)
    (hA : ∀ f, A (coreToL2 f) = coreToL2 (B f))
    (hQ : ∀ a f, B (nativeCharge M m a f) = nativeCharge M m a (B f))
    {p : MassGraphCarrier N} (hp : p ∈ nativeClosedGraph M m) :
    nativeAverageGraph A p ∈ restrictedNativeClosedGraph M m P := by
  have hclosed : IsClosed (nativeAverageGraph A ⁻¹'
      (restrictedNativeClosedGraph M m P : Set (MassGraphCarrier N))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (nativeAverageGraph_continuous A)
  have hcore : (nativeCoreGraph M m : Set (MassGraphCarrier N)) ⊆
      nativeAverageGraph A ⁻¹' (restrictedNativeClosedGraph M m P : Set (MassGraphCarrier N)) := by
    rintro p ⟨f, rfl⟩
    apply Submodule.le_topologicalClosure
    refine ⟨⟨B f,hB f⟩, ?_⟩
    apply Prod.ext
    · exact (hA f).symm
    · funext a
      change coreToL2 (nativeCharge M m a (B f)) = A (coreToL2 (nativeCharge M m a f))
      rw [hA, hQ]
  exact closure_minimal hcore hclosed hp

theorem restricted_native_iff (M : AlgebraData N) (m : ℝ) (P : Submodule ℂ (FullL2 N))
    (hclosed : IsClosed (P : Set (FullL2 N)))
    (A : FullL2 N →L[ℂ] FullL2 N) (B : SmoothCore N → SmoothCore N)
    (hfix : ∀ x ∈ P, A x = x)
    (hB : ∀ f, coreToL2 (B f) ∈ P)
    (hA : ∀ f, A (coreToL2 f) = coreToL2 (B f))
    (hQ : ∀ a f, B (nativeCharge M m a f) = nativeCharge M m a (B f))
    (p : MassGraphCarrier N) :
    p ∈ restrictedNativeClosedGraph M m P ↔ p ∈ nativeClosedGraph M m ∧ p.1 ∈ P := by
  constructor
  · intro hp
    exact ⟨restricted_native_subset M m P hp, restricted_native_input M m P hclosed hp⟩
  · rintro ⟨hp,hpP⟩
    have hav := average_maps_restricted M m P A B hB hA hQ hp
    have heq : (nativeAverageGraph A p).1 = p.1 := hfix _ hpP
    have havfull := restricted_native_subset M m P hav
    have heq2 : (nativeAverageGraph A p).2 = p.2 := by
      apply nativeClosedGraph_unique M m (x := p.1)
      · simpa only [← heq] using havfull
      · exact hp
    rwa [Prod.ext heq heq2] at hav

#print axioms restricted_native_subset
#print axioms restricted_native_input
#print axioms nativeAverageGraph_continuous
#print axioms average_maps_restricted
#print axioms restricted_native_iff
end
end FCP.BMNMassCov
