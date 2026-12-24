import SliceField
import FrameWeights

/-! LOCAL CANDIDATE, not qualified. The frozen bound for a rotation type on slices in an arbitrary frame of the original smooth core.

`S` is an orthogonal matrix of axes and `R` one of colours. The slice is the set of `x` whose component along the colour vector `R_c` is
`r` times the axis vector `S_o`. The coordinates are those of the frame `(S, R)`; the wave functions and the Fock space are not rotated. -/
set_option autoImplicit false

namespace FCP.FrameSlice
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.FrozenInequality FCP.FrozenForm FCP.FrozenSource FCP.SliceBound FCP.SliceTypeBound FCP.SliceField
open FCP.GeneratorRelations FCP.RotationAlgebra FCP.FrameChange FCP.FrameWeights
open FCP.CoreRotation (coord momentum majorana core_relations)

/-- `X ↦ Sᵀ X R`: from frame coordinates to the original ones. -/
def frameLin (S : Matrix (Fin 9) (Fin 9) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Boson 2 →ₗ[ℝ] Boson 2 where
  toFun X := WithLp.toLp 2 fun p => ∑ k, ∑ a, S k p.1 * R a p.2 * X (k, a)
  map_add' X Y := by
    apply PiLp.ext; intro p
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib, mul_add]
  map_smul' r X := by
    apply PiLp.ext; intro p
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

theorem frameLin_apply (S : Matrix (Fin 9) (Fin 9) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (X : Boson 2) (j : Fin 9) (b : Fin 3) :
    frameLin S R X (j, b) = ∑ k, ∑ a, S k j * R a b * X (k, a) := rfl

theorem double_row {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (hS : S * S.transpose = 1) (hR : R * R.transpose = 1)
    (X : Boson 2) (k : Fin 9) (a : Fin 3) : ∑ j, ∑ b, S k j * R a b * frameLin S R X (j, b) = X (k, a) := by
  simp only [frameLin_apply, Finset.mul_sum]
  calc _ = ∑ l, ∑ d, (∑ j, S k j * S l j) * (∑ b, R a b * R d b) * X (l, d) := by
        calc _ = ∑ j, ∑ l, ∑ b, ∑ d, S k j * R a b * (S l j * R d b * X (l, d)) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l, ∑ j, ∑ b, ∑ d, S k j * R a b * (S l j * R d b * X (l, d)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l _ => by
              rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ l, ∑ d, if k = l then (if a = d then X (l, d) else 0) else 0 :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ => by rw [row hS, row hR]; split_ifs <;> ring
    _ = _ := by
        rw [Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun d _ => ite_eq_right (Ne.symm hl)) (by simp)]
        simp

theorem frameLin_inv {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (hS : S * S.transpose = 1) (hR : R * R.transpose = 1)
    (X : Boson 2) : frameLin S.transpose R.transpose (frameLin S R X) = X := by
  apply PiLp.ext; rintro ⟨k, a⟩
  exact double_row hS hR X k a

variable {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}

def frame (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) : Boson 2 ≃L[ℝ] Boson 2 :=
  (LinearEquiv.ofLinearMap (frameLin S R) (frameLin S.transpose R.transpose)
    (LinearMap.ext fun X => by
      have h := frameLin_inv (S := S.transpose) (R := R.transpose) (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hS)
        (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR) X
      rwa [Matrix.transpose_transpose, Matrix.transpose_transpose] at h)
    (LinearMap.ext fun X => frameLin_inv hS hR X)).toContinuousLinearEquiv

theorem frame_apply (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (X : Boson 2) : frame hS hR X = frameLin S R X := rfl

/-- `f ↦ f ∘ frame`. -/
def pull (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 where
  toFun f := {
    toFun := fun x => f (frame hS hR x)
    contDiff' := f.contDiff.comp (frame hS hR).contDiff
    hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (frame hS hR).toHomeomorph
    tsupport_subset' := by intro x hx; trivial }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (f : SmoothCore 2) (x : Boson 2) :
    pull hS hR f x = f (frame hS hR x) := rfl

/-- Coordinates, momenta and Majoranas of the frame. -/
def fcoord (S : Matrix (Fin 9) (Fin 9) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2) :=
  vecS S (vecR R (coord (N := 2)))
def fmom (S : Matrix (Fin 9) (Fin 9) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2) :=
  vecS S (vecR R (momentum (N := 2)))
def fmaj (M : AlgebraData 2) (R : Matrix (Fin 3) (Fin 3) ℝ) : SpinIndex → Fin 3 → Module.End ℂ (SmoothCore 2) := majR R (majorana M)

theorem frame_value (y : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)) (k : Fin 9) (a : Fin 3) (f : SmoothCore 2) (x : Boson 2) :
    vecS S (vecR R y) k a f x = ∑ j, ∑ b, ((S k j * R a b : ℝ) : ℂ) • y j b f x := by
  change evalAt x (vecS S (vecR R y) k a f) = _
  simp only [vecS, vecR, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  rfl

theorem pull_coord (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (k : Fin 9) (a : Fin 3) (f : SmoothCore 2) :
    pull hS hR (fcoord S R k a f) = coord (N := 2) k a (pull hS hR f) := by
  apply DFunLike.ext; intro x
  rw [pull_apply]
  refine (frame_value _ k a f _).trans ?_
  change ∑ j, ∑ b, ((S k j * R a b : ℝ) : ℂ) • ((frame hS hR x (j, b) : ℝ) : ℂ) • f (frame hS hR x) = ((x (k, a) : ℝ) : ℂ) • f (frame hS hR x)
  simp only [smul_smul, ← Complex.ofReal_mul, ← Finset.sum_smul, ← Complex.ofReal_sum]
  rw [frame_apply, double_row hS hR]

theorem frame_single (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (k : Fin 9) (a : Fin 3) :
    frame hS hR (EuclideanSpace.single (k, a) 1) = ∑ j, ∑ b, (S k j * R a b) • (EuclideanSpace.single (j, b) (1 : ℝ) : Boson 2) := by
  apply PiLp.ext; rintro ⟨j, b⟩
  rw [frame_apply, frameLin_apply, Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun d _ => by simp [hl]) (by simp),
    Finset.sum_eq_single a (fun d _ hd => by simp [hd]) (by simp)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [ite_and]

theorem pull_mom (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (k : Fin 9) (a : Fin 3) (f : SmoothCore 2) :
    pull hS hR (fmom S R k a f) = momentum (N := 2) k a (pull hS hR f) := by
  apply DFunLike.ext; intro x
  rw [pull_apply]
  refine (frame_value _ k a f _).trans ?_
  change ∑ j, ∑ b, ((S k j * R a b : ℝ) : ℂ) • ((-Complex.I) • coordinateDerivative j b f (frame hS hR x)) =
    (-Complex.I) • coordinateDerivative k a (pull hS hR f) x
  have h1 : HasFDerivAt (pull hS hR f : Boson 2 → Fermion 2)
      ((fderiv ℝ (f : Boson 2 → Fermion 2) (frame hS hR x)).comp (frame hS hR).toContinuousLinearMap) x :=
    ((f.contDiff.differentiable (by simp)) _).hasFDerivAt.comp x (frame hS hR).hasFDerivAt
  rw [coordinateDerivative_apply, h1.fderiv]
  change _ = (-Complex.I) • fderiv ℝ (f : Boson 2 → Fermion 2) (frame hS hR x) (frame hS hR (EuclideanSpace.single (k, a) 1))
  rw [frame_single]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coordinateDerivative_apply, smul_comm, Complex.coe_smul]

theorem pull_maj (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (M : AlgebraData 2) (β : SpinIndex) (a : Fin 3) (f : SmoothCore 2) :
    pull hS hR (fmaj M R β a f) = fmaj M R β a (pull hS hR f) := by
  simp only [fmaj, majR, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rfl

/-- Restriction to the slice of the frame. -/
def fslice (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (o : Fin 9) (r : ℝ) (c : Fin 3) :
    SmoothCore 2 →ₗ[ℂ] Lp (Fermion 2) 2 (volume : Measure Y) := (slice o r c).comp (pull hS hR)

section Bound
variable (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (o : Fin 9) (r : ℝ) (c : Fin 3)

theorem fsym_coord (k : Fin 9) (m : Fin 2) : Sym (fslice hS hR o r c) (fcoord S R k (c.succAbove m)) := fun f g => by
  change inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _)) = inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _))
  rw [pull_coord, pull_coord]; exact sym_coord_unfrozen o r c k m _ _
theorem fsym_mom (k : Fin 9) (m : Fin 2) : Sym (fslice hS hR o r c) (fmom S R k (c.succAbove m)) := fun f g => by
  change inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _)) = inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _))
  rw [pull_mom, pull_mom]; exact sym_momentum o r c k m _ _
theorem fsym_maj (M : AlgebraData 2) (β : SpinIndex) (a : Fin 3) : Sym (fslice hS hR o r c) (fmaj M R β a) := fun f g => by
  change inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _)) = inner ℂ (slice o r c (pull hS hR _)) (slice o r c (pull hS hR _))
  rw [pull_maj, pull_maj]
  exact Sym.sum (e := slice o r c) Finset.univ (T := fun b => ((R a b : ℝ) : ℂ) • majorana M β b)
    (fun b _ => Sym.smul _ (sym_majorana o r c M β b)) _ _ |> fun h => by
      simpa only [fmaj, majR] using h
theorem fslice_frozen (k : Fin 9) (hk : k ≠ o) (f : SmoothCore 2) : fslice hS hR o r c (fcoord S R k c f) = 0 := by
  change slice o r c (pull hS hR _) = 0
  rw [pull_coord]; exact slice_coord_frozen o r c k hk _

/-- The algebra data with the gamma matrices of the frame. -/
def fdata (M : AlgebraData 2) (hS : S * S.transpose = 1) : AlgebraData 2 :=
  { M with
    gamma := gammaS S M.gamma
    gamma_symmetric := (relations_space (core_relations M) hS).sym
    gamma_clifford := (relations_space (core_relations M) hS).cliff }

include hR in
theorem frelations (M : AlgebraData 2) : Relations (A := Module.End ℂ (SmoothCore 2)) (C := Fin 3) (fdata M hS).gamma (fcoord S R) (fmom S R) (fmaj M R) :=
  relations_space (relations_colour (core_relations M) hR) hS

include hR in
theorem fgen (M : AlgebraData 2) (k l : Fin 9) :
    gen (A := Module.End ℂ (SmoothCore 2)) (fdata M hS).gamma (fcoord S R) (fmom S R) (fmaj M R) k l = genS S (rot M) k l := by
  refine (gen_space (A := Module.End ℂ (SmoothCore 2)) S k l).trans ?_
  unfold genS rot
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ (gen_colour (A := Module.End ℂ (SmoothCore 2)) hR i j)

theorem relations_eval {x p : Fin 9 → Fin 3 → Module.End ℂ (SmoothCore 2)} {t : SpinIndex → Fin 3 → Module.End ℂ (SmoothCore 2)}
    {G : Fin 9 → Matrix SpinIndex SpinIndex ℝ} (h : Relations (A := Module.End ℂ (SmoothCore 2)) (C := Fin 3) G x p t) :
    (∀ k a f, p k a (x k a f) - x k a (p k a f) = (-Complex.I) • f) ∧ (∀ k l a f, p k a (p l a f) = p l a (p k a f)) ∧
    (∀ k l a f, x k a (x l a f) = x l a (x k a f)) ∧
    ∀ (q s : SpinIndex × Fin 3) f, t q.1 q.2 (t s.1 s.2 f) + t s.1 s.2 (t q.1 q.2 f) = if q = s then f else 0 := by
  refine ⟨fun k a f => ?_, fun k l a f => LinearMap.congr_fun (h.pp k a l a) f, fun k l a f => LinearMap.congr_fun (h.xx k a l a) f, fun q s f => ?_⟩
  · have h1 := h.px k a k a
    rw [ite_eq_left ⟨rfl, rfl⟩] at h1
    exact ccr_eval (D := SmoothCore 2) h1 f
  · have h1 := LinearMap.congr_fun (h.car q.1 q.2 s.1 s.2) f
    simp only [← Prod.ext_iff] at h1
    split_ifs at h1 ⊢ <;> exact h1

attribute [local irreducible] coord momentum majorana slice quad beta rot fslice fcoord fmom fmaj in
set_option maxHeartbeats 1600000 in
/-- The frozen bound for highest-weight vectors of the frame. -/
theorem frame_bound (M : AlgebraData 2) (hr : 0 ≤ r) {i : Fin 9} (hi : i ≠ o) {X : Set (SmoothCore 2)}
    (hc : ∀ v ∈ X, ∃ w : ℂ, genS S (rot M) o i v = w • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ i → genS S (rot M) o a v = (-Complex.I) • genS S (rot M) i a v)
    (hW : FiniteDimensional ℂ (generated (genS S (rot M)) (fun _ => True) X))
    {a b a' b' : Fin 9} (h : Axes o a b a' b') {N : ℝ} (hN : ∀ v ∈ X, genS S (rot M) a b v + genS S (rot M) a' b' v = (N : ℂ) • v)
    (f : SmoothCore 2) (hf : f ∈ generated (genS S (rot M)) (fun _ => True) X) :
    Real.sqrt 2 * r * (N - 2) * ‖fslice hS hR o r c f‖ ^ 2 ≤
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖fslice hS hR o r c (fmom S R k (c.succAbove m) f)‖ ^ 2 +
        (Real.sqrt 2 * r) ^ 2 * ‖fslice hS hR o r c (fcoord S R k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * (Real.sqrt 2 * r) *
        (quad (fslice hS hR o r c) (fun s : SpinIndex × Fin 3 => fmaj M R s.1 s.2) f (beta (fdata M hS) o (Pi.single c 1))).re := by
  have hω : 0 ≤ Real.sqrt 2 * r := mul_nonneg (Real.sqrt_nonneg _) hr
  have hrel := frelations hS hR M
  have hg := fgen hS hR M
  have e1 : gen (A := Module.End ℂ (SmoothCore 2)) (fdata M hS).gamma (fcoord S R) (fmom S R) (fmaj M R) = genS S (rot M) :=
    funext fun k => funext fun l => hg k l
  obtain ⟨cc, cp, cx, car⟩ := relations_eval hrel
  have sx := fsym_coord hS hR o r c
  have sp := fsym_mom hS hR o r c
  have st := fsym_maj hS hR o r c M
  have fr := fslice_frozen hS hR o r c
  rw [← e1] at hc hraise hW hN hf
  refine assembled_type_bound (D := SmoothCore 2) (e := fslice hS hR o r c) (fdata M hS) hrel _ hω o c sx sp st fr (fun a b ha hb => ?_)
    cc cp cx car hi hc hraise hW h hN f hf
  by_cases hab : a = b
  · have hR' := gen_rotations (D := SmoothCore 2) (fdata M hS) (fcoord S R) (fmom S R) (fmaj M R) hrel
    have h1 := hR'.anti a a
    have h2 : (2 : ℂ) • gen (A := Module.End ℂ (SmoothCore 2)) (fdata M hS).gamma (fcoord S R) (fmom S R) (fmaj M R) a a = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    intro f g
    rw [← hab, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, inner_zero_left, inner_zero_right]
  · rw [gen_eq (A := Module.End ℂ (SmoothCore 2)) hrel hab]
    exact sym_generator (D := SmoothCore 2) (e := fslice hS hR o r c) (fdata M hS) hrel sx sp st hab (fr a ha) (fr b hb)

#print axioms frelations
#print axioms fgen
#print axioms frame_bound
end Bound
end
end FCP.FrameSlice
