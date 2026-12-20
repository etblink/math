import BFSSFixed52MassBridge

/-! FIXED52 kinetic bridge, part 2 (owner option B): request integrals of every kind and Gram
power as iterated `x`-then-orientation integrals of the pair kernel.

* `conM_eq_sum`: every contraction `conM κ z M` is `Σ_{ij} φ_κ(z)_{ij} M_{ij}`, with continuous
  orientation coefficients `phi κ` (`δ₀₀`, `δ`, `nᵢnⱼ`, `mᵢmⱼ`, `(n·m) mᵢ nⱼ`);
* `kind_term`: for valid widths, `x ↦ ∫ conMP κ z p x · Q(x) · kernel(z, x) d(law × law)` is
  integrable, and its integral is `∫ conM κ z (∫ (Gᵖ)_{ij} Q e^{−quad}) d(law × law)`;
* `kind_Jint`: with `Q = keyPoly e` this is `Jint ((a, b, c), p, e, κ)`.

These generalize `term_integral` (scalar kind, Gram power 0) to all request keys. Local Lean
replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52KindIntegral

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52HaffIdentity FCP.BFSSFixed52MassBridge

/-- Orientation coefficients of the contractions. -/
def phi (κ : Kind) (z : Pair) (i j : Color) : ℝ :=
  match κ with
  | .scalar => if i = 0 ∧ j = 0 then 1 else 0
  | .trace => if i = j then 1 else 0
  | .uu => z.1.val i * z.1.val j
  | .vv => z.2.val i * z.2.val j
  | .uvt => (z.1.val.ofLp ⬝ᵥ z.2.val.ofLp) * z.2.val i * z.1.val j

theorem phi_continuous (κ : Kind) (i j : Color) : Continuous fun z : Pair => phi κ z i j := by
  cases κ <;> simp only [phi, dotProduct] <;> fun_prop

theorem conM_eq_sum (κ : Kind) (z : Pair) (M : Mat) :
    conM κ z M = ∑ i : Color, ∑ j : Color, phi κ z i j * M i j := by
  cases κ <;> simp [conM, phi, Matrix.trace, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The contraction of the polynomial Gram power. -/
def conMP (κ : Kind) (z : Pair) (p : ℕ) (x : Boson) : ℝ :=
  ∑ i : Color, ∑ j : Color, phi κ z i j * eval x.ofLp ((Gm ^ p) i j)

/-- One weight `φ(z) · Q(x)`. -/
def wt (f : C(Pair, ℝ)) (Q : Poly) : Weight := C f * MvPolynomial.map (algebraMap ℝ C(Pair, ℝ)) Q

theorem value_wt (f : C(Pair, ℝ)) (Q : Poly) (z : Pair) (x : Boson) :
    value (wt f Q) z x = f z * eval x.ofLp Q := by
  rw [wt, ← const_value Q z x]
  simp only [value, eval₂_mul, eval₂_C]
  rfl

theorem kernel_eq (a b c : ℝ) (z : Pair) (x : Boson) :
    kernel a b c z x = Real.exp (-quad (pairMatrix a b c z) x.ofLp) := by
  simp only [kernel, profile_pair, pairMatrix]

theorem kind_term {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (κ : Kind) (p : ℕ) (Q : Poly) :
    Integrable (fun x : Boson =>
        ∫ z, conMP κ z p x * eval x.ofLp Q * kernel a b c z x ∂law.prod law) ∧
      (∫ x : Boson, ∫ z, conMP κ z p x * eval x.ofLp Q * kernel a b c z x ∂law.prod law) =
        ∫ z, conM κ z (Matrix.of fun i j => ∫ x : Boson, eval x.ofLp ((Gm ^ p) i j * Q) *
          Real.exp (-quad (pairMatrix a b c z) x.ofLp)) ∂law.prod law := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
  let f (ij : Color × Color) : C(Pair, ℝ) := ⟨fun z => phi κ z ij.1 ij.2, phi_continuous κ ij.1 ij.2⟩
  let W (ij : Color × Color) : Weight := wt (f ij) ((Gm ^ p) ij.1 ij.2 * Q)
  have hI (ij : Color × Color) := weighted_integrable (W ij) hb' hba' hbc'
  have hval (ij : Color × Color) (z : Pair) (x : Boson) :
      weighted (W ij) a b c z x =
        phi κ z ij.1 ij.2 * eval x.ofLp ((Gm ^ p) ij.1 ij.2 * Q) * kernel a b c z x := by
    simp only [weighted, W, value_wt]
    rfl
  have hzi (ij : Color × Color) (x : Boson) :
      Integrable (fun z => weighted (W ij) a b c z x) (law.prod law) :=
    (((value_continuous (W ij)).comp (continuous_id.prodMk continuous_const)).mul
      (by unfold kernel profile; fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hfun (x : Boson) : (fun z => conMP κ z p x * eval x.ofLp Q * kernel a b c z x) =
      fun z => ∑ ij : Color × Color, weighted (W ij) a b c z x := by
    funext z
    simp only [conMP, hval, eval_mul, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpt (x : Boson) : (∫ z, conMP κ z p x * eval x.ofLp Q * kernel a b c z x ∂law.prod law) =
      ∑ ij : Color × Color, ∫ z, weighted (W ij) a b c z x ∂law.prod law := by
    rw [hfun x, integral_finsetSum _ fun ij _ => hzi ij x]
  simp_rw [hpt]
  have hx (ij : Color × Color) : Integrable (fun x : Boson => ∫ z, weighted (W ij) a b c z x ∂law.prod law) :=
    (hI ij).integral_prod_right
  refine ⟨integrable_finsetSum _ fun ij _ => hx ij, ?_⟩
  rw [integral_finsetSum _ fun ij _ => hx ij]
  simp_rw [weighted_swap _ hb' hba' hbc']
  have hz (ij : Color × Color) :
      Integrable (fun z => ∫ x : Boson, weighted (W ij) a b c z x) (law.prod law) :=
    (hI ij).integral_prod_left
  rw [← integral_finsetSum _ fun ij _ => hz ij]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [conM_eq_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [hval, Matrix.of_apply, kernel_eq]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- With `Q = keyPoly e`, the iterated integral is the request integral `Jint`. -/
theorem kind_Jint {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (κ : Kind) (p : ℕ)
    (e : ℕ × ℕ × ℕ) :
    Integrable (fun x : Boson =>
        ∫ z, conMP κ z p x * eval x.ofLp (keyPoly ((a, b, c), p, e, κ)) * kernel a b c z x ∂law.prod law) ∧
      (∫ x : Boson, ∫ z, conMP κ z p x * eval x.ofLp (keyPoly ((a, b, c), p, e, κ)) *
        kernel a b c z x ∂law.prod law) = Jint ((a, b, c), p, e, κ) := by
  obtain ⟨hi, he⟩ := kind_term hb hba hbc κ p (keyPoly ((a, b, c), p, e, κ))
  exact ⟨hi, he.trans rfl⟩

end

#print axioms kind_term
#print axioms kind_Jint

end FCP.BFSSFixed52KindIntegral
