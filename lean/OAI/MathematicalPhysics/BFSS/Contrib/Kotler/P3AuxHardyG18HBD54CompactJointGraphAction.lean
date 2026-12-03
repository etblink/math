import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD27PairedPhysicalClosedGraphTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn

/-! Compact paired rotations of the original physical closed joint graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD54
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AP FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD21
open FCP.BFSSP3AuxHardyG18HBD22 FCP.BFSSP3AuxHardyG18HBD27
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD34
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup

/-- Rotate the input and transform the row of charge outputs by the original spin matrix. -/
def pairedRotationGraphAction (g : RotationAmbient) (p : PairedGraphCarrier) :
    PairedGraphCarrier :=
  (pairedRotationL2 g p.1,
    fun b => ∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) •
      pairedRotationL2 g (p.2 c))

theorem pairedRotationGraphAction_continuous (p : PairedGraphCarrier) :
    Continuous (fun g : RotationAmbient => pairedRotationGraphAction g p) := by
  have hspin : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  refine (pairedRotationL2_strongContinuous p.1).prodMk (continuous_pi fun b => ?_)
  change Continuous (fun g : RotationAmbient =>
    ∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) • pairedRotationL2 g (p.2 c))
  refine continuous_finsetSum Finset.univ fun c _ => ?_
  have hentry : Continuous (fun g : RotationAmbient => pairedRotationSpinMatrix g b c) :=
    (continuous_apply c).comp ((continuous_apply b).comp hspin)
  exact (Complex.continuous_ofReal.comp hentry).smul (pairedRotationL2_strongContinuous (p.2 c))

private theorem spin_one : pairedRotationSpinMatrix 1 = 1 := rfl

private theorem spin_mul (g h : RotationAmbient) :
    pairedRotationSpinMatrix (g * h) = pairedRotationSpinMatrix g * pairedRotationSpinMatrix h :=
  rfl

private theorem spin_inv (g : RotationAmbient) (b c : SpinIndex) :
    pairedRotationSpinMatrix g⁻¹ b c = pairedRotationSpinMatrix g c b := by
  change (star (pairedRotationSpinMatrix g)) b c = pairedRotationSpinMatrix g c b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_apply]

private theorem graphAction_one (p : PairedGraphCarrier) : pairedRotationGraphAction 1 p = p := by
  apply Prod.ext
  · exact pairedRotationL2_one p.1
  · funext b
    change (∑ c : SpinIndex, (↑(pairedRotationSpinMatrix 1 b c) : ℂ) •
      pairedRotationL2 1 (p.2 c)) = p.2 b
    simp only [spin_one, pairedRotationL2_one]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb
      rw [Matrix.one_apply_ne (Ne.symm hcb), Complex.ofReal_zero, zero_smul]
    · simp

theorem pairedRotationGraphAction_mul (g h : RotationAmbient) (p : PairedGraphCarrier) :
    pairedRotationGraphAction (g * h) p =
      pairedRotationGraphAction g (pairedRotationGraphAction h p) := by
  apply Prod.ext
  · exact pairedRotationL2_mul g h p.1
  · funext b
    simp only [pairedRotationGraphAction, spin_mul, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_smul, pairedRotationL2_mul, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm

private theorem graphAction_generator (i : RotationIndex) (t : ℝ) (p : PairedGraphCarrier) :
    pairedRotationGraphAction (pairedRotationGenerator (i, t)) p =
      pairedPlaneGraphPushforward i.val t p := by
  simp only [pairedRotationGraphAction, pairedPlaneGraphPushforward, pairedRotationL2_generator]
  rfl

private theorem rotationL2_inv_generator (i : RotationIndex) (t : ℝ) (v : FullL2 2) :
    pairedRotationL2 (pairedRotationGenerator (i, t))⁻¹ v =
      (pairedPlaneL2Action i.val t).symm v := by
  have h := pairedRotationL2_word [(i, t, true)] v
  change pairedRotationL2 ((pairedRotationGenerator (i, t))⁻¹ * 1) v =
    (pairedPlaneL2Action i.val t).symm v at h
  simpa only [mul_one] using h

private theorem graphAction_inv_generator (i : RotationIndex) (t : ℝ) (p : PairedGraphCarrier) :
    pairedRotationGraphAction (pairedRotationGenerator (i, t))⁻¹ p =
      pairedPlaneGraphPullback i.val t p := by
  simp only [pairedRotationGraphAction, pairedPlaneGraphPullback, rotationL2_inv_generator, spin_inv]
  rfl

local notation "G₀" => originalMinimalClosedGraph pairedAlgebraData pairedGaugeData

private theorem graphAction_word_mem {p : PairedGraphCarrier} (hp : p ∈ G₀)
    (w : List PairedPlaneStep) : pairedRotationGraphAction (pairedRotationWord w) p ∈ G₀ := by
  induction w with
  | nil =>
    change pairedRotationGraphAction 1 p ∈ G₀
    rw [graphAction_one]
    exact hp
  | cons s w ih =>
    obtain ⟨i, t, inverse⟩ := s
    cases inverse
    · change pairedRotationGraphAction (pairedRotationGenerator (i, t) * pairedRotationWord w)
        p ∈ G₀
      rw [pairedRotationGraphAction_mul, graphAction_generator]
      exact pairedPlaneGraphPushforward_mem_physicalClosedGraph i.val i.property t ih
    · change pairedRotationGraphAction ((pairedRotationGenerator (i, t))⁻¹ * pairedRotationWord w)
        p ∈ G₀
      rw [pairedRotationGraphAction_mul, graphAction_inv_generator]
      exact pairedPlaneGraphPullback_mem_physicalClosedGraph i.val i.property t ih

private theorem originalGraph_isClosed {N : ℕ} (M : AlgebraData N) (G : M.GaugeData) :
    IsClosed (originalMinimalClosedGraph M G : Set (FullL2 N × (SpinIndex → FullL2 N))) := by
  rw [originalMinimalClosedGraph_set_eq M G]
  exact isClosed_closure

/-- A single approximating word controls the input and every output coordinate. -/
theorem pairedRotationGraphAction_mem_physicalClosedGraph (g : pairedCompactRotationGroup)
    {p : PairedGraphCarrier} (hp : p ∈ G₀) :
    pairedRotationGraphAction (g : RotationAmbient) p ∈ G₀ := by
  have horbit := pairedCompactRotation_eval_mem_wordClosure
    (fun h => pairedRotationGraphAction h p) (pairedRotationGraphAction_continuous p) g
  have hword : Set.range (fun w => pairedRotationGraphAction (pairedRotationWord w) p) ⊆
      (G₀ : Set PairedGraphCarrier) := by
    rintro _ ⟨w, rfl⟩
    exact graphAction_word_mem hp w
  exact (closure_minimal hword (originalGraph_isClosed pairedAlgebraData pairedGaugeData)) horbit

#print axioms pairedRotationGraphAction_continuous
#print axioms pairedRotationGraphAction_mul
#print axioms pairedRotationGraphAction_mem_physicalClosedGraph
end
end FCP.BFSSP3AuxHardyG18HBD54
