import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD29PairedHamiltonianTransport
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite plane words and compact averages on the original Hamiltonian graph. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD30
noncomputable section
open OAI.BFSSQuantum MeasureTheory Set
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD29

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def graphPoint (P : Submodule ℂ E) (H : P →ₗ.[ℂ] P) (u : H.domain) : E × E :=
  (((u : P) : E), ((H u : P) : E))

private def ambientGraph (P : Submodule ℂ E) (H : P →ₗ.[ℂ] P) : Submodule ℂ (E × E) :=
  H.graph.map (P.subtype.prodMap P.subtype)

private theorem ambientGraph_eq_range (P : Submodule ℂ E) (H : P →ₗ.[ℂ] P) :
    (ambientGraph P H : Set (E × E)) = Set.range (graphPoint P H) := by
  ext p
  constructor
  · intro hp
    change p ∈ H.graph.map (P.subtype.prodMap P.subtype) at hp
    obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.mp hp
    obtain ⟨u, hu, hHu⟩ := (LinearPMap.mem_graph_iff H).mp hq
    have he : ((u : P), H u) = q := Prod.ext hu hHu
    have he' := congrArg (fun z : P × P => ((z.1 : E), (z.2 : E))) he
    exact ⟨u, he'.trans hqp⟩
  · rintro ⟨u, rfl⟩
    change graphPoint P H u ∈ H.graph.map (P.subtype.prodMap P.subtype)
    exact Submodule.mem_map.mpr ⟨((u : P), H u), H.mem_graph u, rfl⟩

private theorem ambientGraph_closed (P : Submodule ℂ E) (H : P →ₗ.[ℂ] P)
    (hP : IsClosed (P : Set E)) (hH : H.IsClosed) :
    IsClosed (ambientGraph P H : Set (E × E)) := by
  let j : P × P → E × E := Prod.map Subtype.val Subtype.val
  have hj : Topology.IsClosedEmbedding j :=
    hP.isClosedEmbedding_subtypeVal.prodMap hP.isClosedEmbedding_subtypeVal
  change IsClosed (j '' (H.graph : Set (P × P)))
  exact hj.isClosedMap _ hH

private theorem fold_word_pair {J D X : Type*}
    (point : D → X × X) (act : J → X → X)
    (step : ∀ s u, ∃ v, point v = (act s (point u).1, act s (point u).2))
    (w : List J) (u : D) :
    ∃ v, point v =
      (w.foldr act (point u).1, w.foldr act (point u).2) := by
  induction w with
  | nil => exact ⟨u, rfl⟩
  | cons s w ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨z, hz⟩ := step s v
    have he := congrArg (fun q : X × X => (act s q.1, act s q.2)) hv
    exact ⟨z, hz.trans he⟩

variable [CompleteSpace E]

/-- The graph average is assembled inside the closed ambient graph. -/
private theorem average_from_graph_limits {K J : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (P : Submodule ℂ E) (H : P →ₗ.[ℂ] P)
    (hP : IsClosed (P : Set E)) (hH : H.IsClosed)
    (μ : Measure K) [IsProbabilityMeasure μ] (x y : K → E) (words : J → E × E)
    (hx : Continuous x) (hy : Continuous y)
    (hword : ∀ w, ∃ v, graphPoint P H v = words w)
    (hlim : ∀ g, (x g, y g) ∈ closure (Set.range words)) :
    ∃ v, graphPoint P H v = ((∫ g, x g ∂μ), (∫ g, y g ∂μ)) := by
  let S := ambientGraph P H
  have hS : IsClosed (S : Set (E × E)) := ambientGraph_closed P H hP hH
  have hrange : (S : Set (E × E)) = Set.range (graphPoint P H) := ambientGraph_eq_range P H
  have hsub : Set.range words ⊆ (S : Set (E × E)) := by
    rintro _ ⟨w, rfl⟩
    rw [hrange]
    exact hword w
  let f (g : K) : E × E := (x g, y g)
  have hcont : Continuous f := hx.prodMk hy
  have hfi : Integrable f μ := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : Convex ℝ (S : Set (E × E)) := (S.restrictScalars ℝ).convex
  have hmem : (∫ g, f g ∂μ) ∈ (S : Set (E × E)) :=
    hv.integral_mem hS (Filter.Eventually.of_forall fun g =>
      (closure_minimal hsub hS) (hlim g)) hfi
  have hcoords : (∫ g, f g ∂μ) = ((∫ g, x g ∂μ), (∫ g, y g ∂μ)) :=
    Prod.ext (fst_integral hfi) (snd_integral hfi)
  rw [hcoords, hrange] at hmem
  exact hmem

end Abstract

/-- A source plane with its real angle and a flag selecting the inverse. -/
abbrev PairedPlaneStep := {i : SpaceIndex // i ≠ 8} × ℝ × Bool

def pairedPlaneStepAction (s : PairedPlaneStep) : FullL2 2 → FullL2 2 :=
  if s.2.2 then (pairedPlaneL2Action s.1.val s.2.1).symm
  else pairedPlaneL2Action s.1.val s.2.1

def pairedPlaneWordAction (w : List PairedPlaneStep) (v : FullL2 2) : FullL2 2 :=
  w.foldr pairedPlaneStepAction v

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

set_option maxRecDepth 4096 in
private theorem pairedPlaneStep_nativeHamiltonian (s : PairedPlaneStep) (u : (H₀).domain) :
    ∃ v : (H₀).domain, graphPoint P₀ H₀ v =
      (pairedPlaneStepAction s (graphPoint P₀ H₀ u).1,
        pairedPlaneStepAction s (graphPoint P₀ H₀ u).2) := by
  rcases s with ⟨⟨i, hi⟩, t, inverse⟩
  cases inverse
  · exact pairedPlanePushforward_nativeHamiltonian i hi t u
  · exact pairedPlanePullback_nativeHamiltonian i hi t u

set_option maxRecDepth 4096 in
theorem pairedPlaneWord_nativeHamiltonian (w : List PairedPlaneStep) (u : (H₀).domain) :
    ∃ v : (H₀).domain,
      (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
        (pairedPlaneWordAction w ((u : P₀) : FullL2 2),
          pairedPlaneWordAction w ((H₀ u : P₀) : FullL2 2)) :=
  fold_word_pair (graphPoint P₀ H₀) pairedPlaneStepAction pairedPlaneStep_nativeHamiltonian w u

set_option maxRecDepth 4096 in
theorem pairedHamiltonian_average_of_word_limits {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] (W : K → FullL2 2 → FullL2 2)
    (u : (H₀).domain)
    (hx : Continuous (fun g => W g ((u : P₀) : FullL2 2)))
    (hy : Continuous (fun g => W g ((H₀ u : P₀) : FullL2 2)))
    (hlim : ∀ g, (W g ((u : P₀) : FullL2 2), W g ((H₀ u : P₀) : FullL2 2)) ∈
      closure (Set.range fun w : List PairedPlaneStep =>
        (pairedPlaneWordAction w ((u : P₀) : FullL2 2),
          pairedPlaneWordAction w ((H₀ u : P₀) : FullL2 2)))) :
    ∃ v : (H₀).domain,
      (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
        ((∫ g, W g ((u : P₀) : FullL2 2) ∂μ), (∫ g, W g ((H₀ u : P₀) : FullL2 2) ∂μ)) :=
  average_from_graph_limits P₀ H₀ pairedGaugeData.physicalSpace_closed
    (originalMinimalPhysicalNormalizedHamiltonian_closed pairedAlgebraData pairedGaugeData)
    μ (fun g => W g ((u : P₀) : FullL2 2)) (fun g => W g ((H₀ u : P₀) : FullL2 2))
    (fun w : List PairedPlaneStep =>
      (pairedPlaneWordAction w ((u : P₀) : FullL2 2),
        pairedPlaneWordAction w ((H₀ u : P₀) : FullL2 2)))
    hx hy (fun w => pairedPlaneWord_nativeHamiltonian w u) hlim

#print axioms pairedPlaneWord_nativeHamiltonian
#print axioms pairedHamiltonian_average_of_word_limits
end
end FCP.BFSSP3AuxHardyG18HBD30
