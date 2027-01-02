import Endpoints
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNMassCore
abbrev E := Module.End ℂ (SmoothCore 2)
def post : Op →ₗ[ℝ] E where
  toFun T := (TestFunction.postcompCLM T).toLinearMap
  map_add' T U := by
    apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro x
    rfl
  map_smul' a T := by
    apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro x
    rfl

theorem post_mul (T U : Op) : post (T*U) = post T * post U := by
  apply LinearMap.ext
  intro f
  apply DFunLike.ext
  intro x
  rfl

variable (M : AlgebraData 2)
theorem anti_core (c : ColorIndex 2) (p q : Fin 16) (h : p ≠ q) :
    majorana M p c * majorana M q c = -(majorana M q c * majorana M p c) := by
  have e := M.theta_CAR p q c c
  simp [h] at e
  have a := congrArg post (eq_neg_of_add_eq_zero_left e)
  rw [post_mul,map_neg,post_mul] at a
  exact a

theorem pair_post (c : Fin 3) (L : List (Fin 16 × Fin 16 × Bool)) :
    post ((L.map fun p => bivector (sourceMajorana M) ((c,p.1),(c,p.2.1),p.2.2)).sum) =
      (L.map (term (fun p => majorana M p c))).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons,List.sum_cons,map_add,ih,List.map_cons,List.sum_cons]
    congr 1
    unfold bivector signed term
    cases p.2.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,
      post_mul,sourceMajorana,normal,map_smul] <;> rfl

theorem spin_post (i j : SpaceIndex) :
    post (spinFactors (sourceMajorana M) i j).sum = compressed (majorana M) i j := by
  unfold spinFactors allPairs colorPairs compressed
  simp only [List.map_append,List.sum_append,map_add,List.map_map,Function.comp_def]
  rw [pair_post M 0,pair_post M 1,pair_post M 2]
  change _ = ∑ c : Fin 3, ((pairList i j).map (term (fun p => majorana M p c))).sum
  rw [Fin.sum_univ_three]

theorem paper_core (hg : ∀ k, M.gamma k = FCP.BFSSGamma9.gamma k)
    (i j : SpaceIndex) (h : i < j) :
    paperJ M i j = Complex.I • coreRate i j M := by
  have e := paper_match M.gamma coord (majorana M) (coordinateDerivative (N := 2))
    i j h (by intro p q; rw [hg,hg,gamma_plane]) (anti_core M)
  rw [← spin_post] at e
  have r := post.map_smul (1/4:ℝ) (spinFactors (sourceMajorana M) i j).sum
  rw [← r] at e
  exact e
#print axioms anti_core
#print axioms spin_post
#print axioms paper_core
end
end FCP.BMNFinite
