import GaugeDefs
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData Matrix
variable {M : AlgebraData 2} (G : M.GaugeData) (g : GaugeGroup 2)

def adj (M : AlgebraData 2) (u : GaugeGroup 2) : Matrix (ColorIndex 2) (ColorIndex 2) ℝ :=
  fun b a => M.adjointCoefficient u a b

theorem row_law (x : Boson 2) (k : SpaceIndex) :
    row (G.boson g x) k = (adj M g).mulVecLin (row x k) := by
  funext b
  have e := M.colorCombination_coeff (row (G.boson g x) k) b
  change (Matrix.trace (M.color b * M.matrixCoordinate (G.boson g x) k)).re = _ at e
  rw [G.boson_adjoint] at e
  rw [← e]
  simp only [matrixCoordinate,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,row,adj,adjointCoefficient]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

def axis (a : ColorIndex 2) : Boson 2 :=
  WithLp.toLp 2 fun p => if a = p.2 then 1 else 0

theorem axis_image (a : ColorIndex 2) (k : SpaceIndex) (b : ColorIndex 2) :
    G.boson g (axis a) (k,b) = adj M g b a := by
  have e := congrFun (row_law G g (axis a) k) b
  simpa [row,axis,Matrix.mulVec,dotProduct] using e

include G
theorem columns (a b : ColorIndex 2) :
    ∑ c, adj M g c a * adj M g c b = if a = b then 1 else 0 := by
  have e := (G.boson g).inner_map_map (axis a) (axis b)
  simp only [PiLp.inner_apply, Finset.univ_product_univ.symm,Finset.sum_product,
    Real.inner_apply, axis_image] at e
  simp [axis,mul_ite] at e
  apply mul_left_cancel₀ (by norm_num : (9 : ℝ) ≠ 0)
  rw [e]
  split <;> simp [SpaceIndex]

theorem rows (b e : ColorIndex 2) :
    ∑ a, (adj M g b a : ℂ) * (adj M g e a : ℂ) = if b = e then 1 else 0 := by
  have hc : (adj M g)ᵀ * adj M g = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact columns G g a c
  have hr := congrArg (fun X : Matrix (ColorIndex 2) (ColorIndex 2) ℝ => X b e) (mul_eq_one_comm.mp hc)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at hr
  by_cases h : b = e <;> simpa [h] using congrArg (fun z : ℝ => (z : ℂ)) hr
omit G in
theorem physical_iff (H : M.GaugeData) (f : SmoothCore 2) :
    f ∈ H.invariantCore ↔ ∀ u, constraint (H.boson u) (H.fermion u) (coreToL2 f) = 0 := by
  change coreToL2 f ∈ H.physicalSpace ↔ _
  rw [GaugeData.physicalSpace,Submodule.mem_iInf]
  rfl

theorem invariant_rotation (i j : Fin 9) (h : i < j) (t : ℝ)
    (f : SmoothCore 2) (hf : f ∈ G.invariantCore) :
    combined i j M h t f ∈ G.invariantCore := by
  apply (physical_iff G _).mpr
  intro u
  exact preserve (G.boson u) (G.fermion u) M i j h t (adj M u).mulVecLin
    (row_law G u) (fun b a => (adj M u b a : ℂ)) (rows G u)
    (fun a p v => G.fermion_adjoint u p a v) f ((physical_iff G f).mp hf u)
def physicalRotation (i j : Fin 9) (h : i < j) (t : ℝ) :
    G.invariantCore ≃ₗ[ℂ] G.invariantCore where
  toFun f := ⟨combined i j M h t f.val,invariant_rotation G i j h t f.val f.prop⟩
  invFun f := ⟨combined i j M h (-t) f.val,invariant_rotation G i j h (-t) f.val f.prop⟩
  left_inv f := by
    apply Subtype.ext
    change combined i j M h (-t) (combined i j M h t f.val) = f.val
    rw [← combined_add,neg_add_cancel,combined_zero]
  right_inv f := by
    apply Subtype.ext
    change combined i j M h t (combined i j M h (-t) f.val) = f.val
    rw [← combined_add,add_neg_cancel,combined_zero]
  map_add' f k := Subtype.ext (map_add (combined i j M h t) f.val k.val)
  map_smul' z f := Subtype.ext (map_smul (combined i j M h t) z f.val)

theorem physical_odd (i j : Fin 9) (h : i < j) (t : ℝ)
    (ht : M.theta = FCP.BFSSSU2GaugeG1A.pairedTheta)
    (f : G.invariantCore) (hf : ∀ x, parity24 (f.val x) = -f.val x) :
    physicalRotation G i j h (t+2*Real.pi) f = -physicalRotation G i j h t f :=
  Subtype.ext (combined_odd i j M h ht f.val hf t)
#print axioms physicalRotation
#print axioms physical_odd
#print axioms row_law
#print axioms columns
#print axioms rows
#print axioms physical_iff
#print axioms invariant_rotation
end
end FCP.BMNFinite
