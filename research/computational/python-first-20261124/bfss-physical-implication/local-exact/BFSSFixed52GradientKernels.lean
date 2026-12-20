import BFSSFixed52ProfileGradient
import BFSSFixed52KindIntegral

/-! FIXED52 kinetic bridge, part 3 (owner option B): products of averaged profiles and their
gradients as orientation integrals of the pair kernel, in the audit's kinds.

Write `Lₙ(x)_{ij} = a x_{ij} − (a − b) nⱼ Σₖ nₖ x_{ik}`, so that `∂_{ij} averaged a b = −∫ eₙ Lₙ`.

* `BA_algebra`: `Σ_{ij} Lₙ^{(a,b)} L_m^{(c,b)} = ac·tr G − (a−b)c·nᵀGn − a(c−b)·mᵀGm
  + (a−b)(c−b)(n·m)·mᵀGn` (the audit's kind `BA`, Gram power 1);
* `A_algebra`: `Σ_{ij} Lₙ_{ij} w_{ij} = a·tr ν − (a−b)·nᵀνn` with `ν_{jk} = Σᵢ x_{ik} w_{ij}`;
* `grad_grad`: `Σ_d ∂_d F_{(a,b)} ∂_d F_{(c,b)} = ∫ BA(z, x) · kernel(z, x) d(law × law)`;
* `grad_val`, `val_grad`: `Σ_d ∂_d F_{(a,b)} · F_{(c,b)} · w_d = −∫ (a tr ν − (a−b) nᵀνn) kernel`,
  and the same with the roles of the two profiles exchanged (kind `B`).

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52GradientKernels

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral FCP.BFSSFixed52HaffIdentity FCP.BFSSFixed52GramRecursion
open FCP.BFSSFixed52ProfileGradient FCP.BFSSFixed52KindIntegral

/-- The profile gradient's linear part. -/
def Lv (a b : ℝ) (n : Axis) (x : Boson) (i : Fin 9) (j : Color) : ℝ :=
  a * x (i, j) - (a - b) * n.val j * ∑ k : Color, n.val k * x (i, k)

/-- The Gram matrix at `x`. -/
def G (x : Boson) (j k : Color) : ℝ := ∑ i : Fin 9, x (i, j) * x (i, k)

theorem eval_Gm (x : Boson) (j k : Color) : eval x.ofLp ((Gm ^ 1) j k) = G x j k := by
  simp [Gm, gram, G]

theorem conMP_one (κ : Kind) (z : Pair) (x : Boson) :
    conMP κ z 1 x = ∑ i : Color, ∑ j : Color, phi κ z i j * G x i j := by
  simp only [conMP, eval_Gm]

/-- The kind-`BA` combination at Gram power 1. -/
def BAfun (a b c : ℝ) (z : Pair) (x : Boson) : ℝ :=
  a * c * conMP .trace z 1 x - (a - b) * c * conMP .uu z 1 x -
    a * (c - b) * conMP .vv z 1 x + (a - b) * (c - b) * conMP .uvt z 1 x

theorem conMP_one_sum (κ : Kind) (z : Pair) (x : Boson) :
    conMP κ z 1 x = ∑ i : Fin 9, ∑ j : Color, ∑ k : Color, phi κ z j k * (x (i, j) * x (i, k)) := by
  rw [conMP_one]
  simp only [G, Finset.mul_sum]
  have h (j : Color) : (∑ k : Color, ∑ i : Fin 9, phi κ z j k * (x (i, j) * x (i, k))) =
      ∑ i : Fin 9, ∑ k : Color, phi κ z j k * (x (i, j) * x (i, k)) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

theorem BA_algebra (a b c : ℝ) (z : Pair) (x : Boson) :
    (∑ i : Fin 9, ∑ j : Color, Lv a b z.1 x i j * Lv c b z.2 x i j) = BAfun a b c z x := by
  rw [BAfun, conMP_one_sum, conMP_one_sum, conMP_one_sum, conMP_one_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [phi, Lv, Fin.sum_univ_three, dotProduct]
  norm_num
  ring

/-- The kind-`A` contraction of a matrix field. -/
def nuOf (x : Boson) (w : Fin 9 → Color → ℝ) (j k : Color) : ℝ := ∑ i : Fin 9, x (i, k) * w i j

theorem A_algebra (a b : ℝ) (n : Axis) (x : Boson) (w : Fin 9 → Color → ℝ) :
    (∑ i : Fin 9, ∑ j : Color, Lv a b n x i j * w i j) =
      a * (∑ j : Color, nuOf x w j j) -
        (a - b) * ∑ j : Color, ∑ k : Color, n.val j * n.val k * nuOf x w j k := by
  simp only [nuOf, Lv, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Lv_continuous (a b : ℝ) (x : Boson) (i : Fin 9) (j : Color) :
    Continuous fun n : Axis => Lv a b n x i j := by
  unfold Lv
  fun_prop

theorem integrand_continuous_n (a b : ℝ) (x : Boson) : Continuous fun n : Axis => integrand a b x n := by
  unfold integrand profile
  fun_prop

theorem averaged_eq (a b : ℝ) (x : Boson) : averaged a b x = ∫ n, integrand a b x n ∂law := rfl

theorem integrand_mul (a b c : ℝ) (z : Pair) (x : Boson) :
    integrand a b x z.1 * integrand c b x z.2 = kernel a b c z x := by
  simp only [integrand, kernel, ← Real.exp_add]
  congr 1
  ring

theorem integrable_pair {f : Pair → ℝ} (hf : Continuous f) : Integrable f (law.prod law) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem averagedD_Lv (a b : ℝ) (x : Boson) (i : Fin 9) (j : Color) :
    averagedD a b x (EuclideanSpace.single (i, j) 1) = ∫ n, -(integrand a b x n * Lv a b n x i j) ∂law := by
  rw [averagedD_single]
  rfl

/-- Gradient times gradient: the kind `BA` at Gram power 1. -/
theorem grad_grad (a b c : ℝ) (x : Boson) :
    (∑ i : Fin 9, ∑ j : Color, averagedD a b x (EuclideanSpace.single (i, j) 1) *
        averagedD c b x (EuclideanSpace.single (i, j) 1)) =
      ∫ z, BAfun a b c z x * kernel a b c z x ∂law.prod law := by
  have hprod (i : Fin 9) (j : Color) :
      averagedD a b x (EuclideanSpace.single (i, j) 1) * averagedD c b x (EuclideanSpace.single (i, j) 1) =
        ∫ z, kernel a b c z x * (Lv a b z.1 x i j * Lv c b z.2 x i j) ∂law.prod law := by
    rw [averagedD_Lv, averagedD_Lv, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← integrand_mul]
    ring
  have hc (i : Fin 9) (j : Color) :
      Continuous fun z : Pair => kernel a b c z x * (Lv a b z.1 x i j * Lv c b z.2 x i j) := by
    have hk : Continuous fun z : Pair => kernel a b c z x := by
      unfold kernel profile
      fun_prop
    exact hk.mul (((Lv_continuous a b x i j).comp continuous_fst).mul
      ((Lv_continuous c b x i j).comp continuous_snd))
  have hin (i : Fin 9) : (∑ j : Color, ∫ z, kernel a b c z x * (Lv a b z.1 x i j * Lv c b z.2 x i j)
      ∂law.prod law) = ∫ z, ∑ j : Color, kernel a b c z x * (Lv a b z.1 x i j * Lv c b z.2 x i j)
      ∂law.prod law := (integral_finsetSum _ fun j _ => integrable_pair (hc i j)).symm
  simp_rw [hprod, hin]
  rw [← integral_finsetSum _ fun i _ => integrable_pair (continuous_finsetSum _ fun j _ => hc i j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← BA_algebra, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Gradient times value: the kind `A`. -/
theorem grad_val (a b c : ℝ) (x : Boson) (w : Fin 9 → Color → ℝ) :
    (∑ i : Fin 9, ∑ j : Color, averagedD a b x (EuclideanSpace.single (i, j) 1) *
        averaged c b x * w i j) =
      -∫ z, (a * (∑ j : Color, nuOf x w j j) -
        (a - b) * ∑ j : Color, ∑ k : Color, z.1.val j * z.1.val k * nuOf x w j k) *
          kernel a b c z x ∂law.prod law := by
  have hprod (i : Fin 9) (j : Color) :
      averagedD a b x (EuclideanSpace.single (i, j) 1) * averaged c b x * w i j =
        ∫ z, -(kernel a b c z x * (Lv a b z.1 x i j * w i j)) ∂law.prod law := by
    rw [averagedD_Lv, averaged_eq, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← integrand_mul]
    ring
  have hk : Continuous fun z : Pair => kernel a b c z x := by
    unfold kernel profile
    fun_prop
  have hc (i : Fin 9) (j : Color) :
      Continuous fun z : Pair => -(kernel a b c z x * (Lv a b z.1 x i j * w i j)) :=
    (hk.mul (((Lv_continuous a b x i j).comp continuous_fst).mul continuous_const)).neg
  have hin (i : Fin 9) : (∑ j : Color, ∫ z, -(kernel a b c z x * (Lv a b z.1 x i j * w i j))
      ∂law.prod law) = ∫ z, ∑ j : Color, -(kernel a b c z x * (Lv a b z.1 x i j * w i j))
      ∂law.prod law := (integral_finsetSum _ fun j _ => integrable_pair (hc i j)).symm
  simp_rw [hprod, hin]
  rw [← integral_finsetSum _ fun i _ => integrable_pair (continuous_finsetSum _ fun j _ => hc i j),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← A_algebra, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Value times gradient: the kind `B`. -/
theorem val_grad (a b c : ℝ) (x : Boson) (w : Fin 9 → Color → ℝ) :
    (∑ i : Fin 9, ∑ j : Color, averaged a b x * averagedD c b x (EuclideanSpace.single (i, j) 1) *
        w i j) =
      -∫ z, (c * (∑ j : Color, nuOf x w j j) -
        (c - b) * ∑ j : Color, ∑ k : Color, z.2.val j * z.2.val k * nuOf x w j k) *
          kernel a b c z x ∂law.prod law := by
  have hprod (i : Fin 9) (j : Color) :
      averaged a b x * averagedD c b x (EuclideanSpace.single (i, j) 1) * w i j =
        ∫ z, -(kernel a b c z x * (Lv c b z.2 x i j * w i j)) ∂law.prod law := by
    rw [averagedD_Lv, averaged_eq, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← integrand_mul]
    ring
  have hk : Continuous fun z : Pair => kernel a b c z x := by
    unfold kernel profile
    fun_prop
  have hc (i : Fin 9) (j : Color) :
      Continuous fun z : Pair => -(kernel a b c z x * (Lv c b z.2 x i j * w i j)) :=
    (hk.mul (((Lv_continuous c b x i j).comp continuous_snd).mul continuous_const)).neg
  have hin (i : Fin 9) : (∑ j : Color, ∫ z, -(kernel a b c z x * (Lv c b z.2 x i j * w i j))
      ∂law.prod law) = ∫ z, ∑ j : Color, -(kernel a b c z x * (Lv c b z.2 x i j * w i j))
      ∂law.prod law := (integral_finsetSum _ fun j _ => integrable_pair (hc i j)).symm
  simp_rw [hprod, hin]
  rw [← integral_finsetSum _ fun i _ => integrable_pair (continuous_finsetSum _ fun j _ => hc i j),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← A_algebra, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The `A` combination as contractions of the matrix `ν`. -/
theorem A_conM (a b : ℝ) (z : Pair) (M : Mat) :
    a * (∑ j : Color, M j j) - (a - b) * ∑ j : Color, ∑ k : Color, z.1.val j * z.1.val k * M j k =
      a * conM .trace z M - (a - b) * conM .uu z M := by
  rw [conM_eq_sum, conM_eq_sum]
  simp only [phi, Fin.sum_univ_three]
  norm_num

theorem B_conM (c b : ℝ) (z : Pair) (M : Mat) :
    c * (∑ j : Color, M j j) - (c - b) * ∑ j : Color, ∑ k : Color, z.2.val j * z.2.val k * M j k =
      c * conM .trace z M - (c - b) * conM .vv z M := by
  rw [conM_eq_sum, conM_eq_sum]
  simp only [phi, Fin.sum_univ_three]
  norm_num

/-- Contractions of kinds `trace`, `uu`, `vv` see only the symmetric part. -/
theorem conM_symm (κ : Kind) (hκ : κ = .trace ∨ κ = .uu ∨ κ = .vv) (z : Pair) (M : Mat) :
    conM κ z M = conM κ z ((1 / 2 : ℝ) • (M + M.transpose)) := by
  rcases hκ with rfl | rfl | rfl <;>
    simp only [conM_eq_sum, phi, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, Fin.sum_univ_three] <;> norm_num <;> ring

#print axioms BA_algebra
#print axioms grad_grad
#print axioms grad_val
#print axioms val_grad
#print axioms conM_symm

end

end FCP.BFSSFixed52GradientKernels
