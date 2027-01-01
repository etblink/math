import NamedBridge
import AngularSources
import ExactOdd
import FixedSpaceDilation
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1 FCP.BMNMassCore
open FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

theorem named_energy (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i)
    (P : SmoothCore N → Prop)
    (hp : ∀ s hs f, P (dilate s hs f) ↔ P f)
    (hc : ∀ f, P f → ∀ w : SpinIndex → ℝ, (∑ a, w a ^ 2) = 1 →
      ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 = M.coreForm f)
    (h : ℝ) (hh : 0 < h) (f : SmoothCore N) (hf : P f) (k : Fin 3) :
    ‖coreToL2 (masslessH M k h f)‖^2 = scaledSourceForm M h f := by
  rw [masslessH, named_kin M hg, named_potential M hg]
  apply scaled_common_energy M P hp hc h hh f hf (unitV k)
  simpa only [realDot, sq] using unitV_norm k

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def image (M : AlgebraData N) (h m : ℝ) (j : V →ₗ[ℂ] SmoothCore N) (k : Fin 3) :
    V →ₗ[ℂ] FullL2 N := coreToL2.comp ((massiveHM M k h m).comp j)

set_option maxHeartbeats 600000 in
theorem named_excess (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i)
    (h m : ℝ) (hh : 0 < h) (j : V →ₗ[ℂ] SmoothCore N)
    (T : GaugeGroup N → Boson N ≃ₗᵢ[ℝ] Boson N)
    (A : GaugeGroup N → Fermion N ≃ₗᵢ[ℂ] Fermion N)
    (hsq : ∀ w z : SpinIndex → ℝ, (∑ a, w a^2) = (∑ a, z a^2) →
      ∀ g : SmoothCore N, g ∈ (isometryFixedSpace T A).comap coreToL2 → ∀ x : Boson N,
        ((sourceAllSpinorCharge M w * sourceAllSpinorCharge M w) g) x -
        ((sourceAllSpinorCharge M z * sourceAllSpinorCharge M z) g) x = 0)
    (R : ℤ → V →ₗ[ℂ] V)
    (idem : ∀ i g, R i (R i g) = R i g)
    (disj : ∀ i l, i ≠ l → ∀ g, R i (R l g) = 0)
    (symm : ∀ i g z, (inner ℂ (image M h m j 0 (R i g)) (image M h m j 0 z)).re =
      (inner ℂ (image M h m j 0 g) (image M h m j 0 (R i z))).re)
    (f : V) (hin : HasSum (fun i => coreToL2 (j (R i f))) (coreToL2 (j f)))
    (ho : ∀ i l, i ≠ l → (inner ℂ (coreToL2 (j (R i f))) (coreToL2 (j (R l f)))).re = 0)
    (hf : ∀ n, j (R n f) ∈ (isometryFixedSpace T A).comap coreToL2)
    (h01 : ∀ n, paperJ M 0 1 (j (R n f)) = paperJ M 7 8 (j (R n f)))
    (h34 : ∀ n, paperJ M 3 4 (j (R n f)) = paperJ M 7 8 (j (R n f)))
    (h56 : ∀ n, paperJ M 5 6 (j (R n f)) = paperJ M 7 8 (j (R n f)))
    (hw : ∀ n, paperJ M 7 8 (j (R n f)) = (BMNOdd.weight n : ℂ) • j (R n f)) :
    HasSum (fun n => 4*m*(|BMNOdd.weight n| - 1/2)*‖coreToL2 (j (R n f))‖^2 +
        (if 0 ≤ BMNOdd.weight n then ‖image M h m j 1 (R n f)‖^2
        else ‖image M h m j 2 (R n f)‖^2))
      (‖image M h m j 0 f‖^2 - 2*m*‖coreToL2 (j f)‖^2) := by
  let P := fun g : SmoothCore N => g ∈ (isometryFixedSpace T A).comap coreToL2
  have hp : ∀ s hs g, P (dilate s hs g) ↔ P g := dilation_fixedCore_iff T A
  have hc : ∀ g, P g → ∀ w : SpinIndex → ℝ, (∑ a, w a ^ 2) = 1 →
      ‖coreToL2 (sourceAllSpinorCharge M w g)‖ ^ 2 = M.coreForm g := by
    intro g hmem w hw
    exact BMNDirect.direct_coreForm M w hw g (fun z hz x => hsq w z hz g hmem x)
  let q := fun n => scaledSourceForm M h (j (R n f)) + expval (j (R n f)) (commonMass M h m)
  have H (n : ℤ) (k : Fin 3) :
      ‖image M h m j k (R n f)‖^2 =
      q n + m * (![-1,-5,3] k : ℝ) * (BMNOdd.weight n * ‖coreToL2 (j (R n f))‖^2) := by
    have he := three_forms M hg h m (j (R n f)) _
      (named_energy M hg P hp hc h hh _ (hf n)) (h01 n) (h34 n) (h56 n) k
    have hx : expval (j (R n f)) (paperJ M 7 8) =
        BMNOdd.weight n * ‖coreToL2 (j (R n f))‖^2 := by
      unfold expval
      rw [hw, map_smul, inner_smul_right]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [show (inner ℂ (coreToL2 (j (R n f))) (coreToL2 (j (R n f)))).re =
        ‖coreToL2 (j (R n f))‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    rw [hx] at he
    exact he
  refine BMNOdd.exact_odd_excess (coreToL2.comp j) (image M h m j 0)
    (image M h m j 1) (image M h m j 2)
    (fun g => coreToL2 (massiveHM M 0 h m (massiveHM M 0 h m (j g)))) R
    (fun g z => massiveHM_symmetric M hg 0 h m (j g) (massiveHM M 0 h m (j z)))
    idem disj symm f hin ho m q ?_ ?_ ?_
  · intro n
    rw [H n 0, LinearMap.comp_apply]
    norm_num
    ring
  · intro n
    rw [H n 1, LinearMap.comp_apply]
    norm_num
    ring
  · intro n
    rw [H n 2, LinearMap.comp_apply]
    norm_num
    ring
#print axioms named_energy
#print axioms named_excess
end
end FCP.BMNDilation
