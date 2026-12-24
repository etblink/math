import SingletWitness
import SingletShells
import diagnostics.BFSSFixed52PackedSeedAudit

/-! LOCAL CANDIDATE, not qualified. The product of five fermion operators of colour `0` does not kill the invariant fermion vector.

Each `D (fermi M) m` is, up to a nonzero factor, a creation or annihilation operator of one of the 24 modes. So one coordinate of the product is a nonzero multiple of one
coordinate of the vector. The seed has coordinate `-39` at the mask `1250881`. No sum over the seed is evaluated. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.SeedWitness
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedMask FCP.BFSSMSYNormalizedToggle FCP.BFSSMSYCoefficientCarrier FCP.BFSSFixed52 FCP.BFSSFixed52Independent
open FCP.FiveCharges FCP.SingletWitness

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

theorem xor_xor (x : Fin (2 ^ 24)) (i : Fin 24) : xorMask (xorMask x i) i = x := Fin.ext (by
  change (x.val ^^^ 2 ^ i.val) ^^^ 2 ^ i.val = x.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

theorem paritySign_ne (k : ℕ) : paritySign k ≠ 0 := by
  unfold paritySign; split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

theorem sign_ne (x : Fin (2 ^ 24)) (j : ℕ) : packedSign x j ≠ 0 := paritySign_ne _

theorem sign_succ (x : Fin (2 ^ 24)) (i : Fin 24) : packedSign x (i.val + 1) = if x.val.testBit i.val = true then -packedSign x i.val else packedSign x i.val := by
  unfold packedSign
  rw [packedCount_succ]
  by_cases h : x.val.testBit i.val = true
  · rw [ite_eq_left ((mem_decodeMask x i).mpr h), ite_eq_left h, paritySign_succ]
  · rw [ite_eq_right (fun h1 => h ((mem_decodeMask x i).mp h1)), ite_eq_right h, Nat.add_zero]

/-- The phase selects creation or annihilation. -/
def Allowed (p : ℂ) (x : Fin (2 ^ 24)) (i : Fin 24) : Prop := (p = Complex.I ∧ x.val.testBit i.val = true) ∨ (p = -Complex.I ∧ x.val.testBit i.val = false)

theorem weight_ne {p : ℂ} {x : Fin (2 ^ 24)} {i : Fin 24} (h : Allowed p x i) : packedEvenWeight i x + p * packedOddWeight i x ≠ 0 := by
  have e : packedEvenWeight i x + p * packedOddWeight i x = 2 * packedSign x i.val := by
    unfold packedEvenWeight packedOddWeight
    rw [sign_succ]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [ite_eq_left h]; linear_combination (-packedSign x i.val) * Complex.I_mul_I
    · rw [h, ite_eq_right (by decide)]; linear_combination (-packedSign x i.val) * Complex.I_mul_I
  rw [e]; exact mul_ne_zero two_ne_zero (sign_ne _ _)

/-- `v` has a nonzero coordinate at `x`. -/
def Hits (v : Fermion 2) (x : Fin (2 ^ 24)) : Prop := ∃ (c : PackedCoordinates) (k : ℂ), k ≠ 0 ∧ packedCarrier c = k • v ∧ c x ≠ 0

theorem Hits.ne_zero {v : Fermion 2} {x : Fin (2 ^ 24)} (h : Hits v x) : v ≠ 0 := by
  obtain ⟨c, k, -, h1, h2⟩ := h
  rintro rfl
  rw [smul_zero] at h1
  refine h2 ?_
  rw [(map_eq_zero_iff packedCarrier packedCarrier.injective).mp h1]; rfl

theorem normalization_ne : majoranaNormalization ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

theorem Hits.step {v : Fermion 2} {x : Fin (2 ^ 24)} (h : Hits v x) (j : Fin 8) (C : ColorIndex 2) {p : ℂ} (hp : Allowed p x (colorModeEquiv (j, C))) :
    Hits (pairedTheta (spinPairEquiv.symm (j, (0 : Fin 2))) C v + p • pairedTheta (spinPairEquiv.symm (j, (1 : Fin 2))) C v) (xorMask x (colorModeEquiv (j, C))) := by
  obtain ⟨c, k, hk, h1, h2⟩ := h
  refine ⟨packedEvenAction (colorModeEquiv (j, C)) c + p • packedOddAction (colorModeEquiv (j, C)) c, majoranaNormalization * k, mul_ne_zero normalization_ne hk, ?_, ?_⟩
  · rw [map_add, map_smul, packedEvenIntertwine, packedOddIntertwine, h1, map_smul, map_smul]
    module
  · generalize colorModeEquiv (j, C) = i at hp ⊢
    change c (xorMask (xorMask x i) i) * packedEvenWeight i (xorMask (xorMask x i) i) + p * (c (xorMask (xorMask x i) i) * packedOddWeight i (xorMask (xorMask x i) i)) ≠ 0
    rw [xor_xor, show c x * packedEvenWeight i x + p * (c x * packedOddWeight i x) = c x * (packedEvenWeight i x + p * packedOddWeight i x) by ring]
    exact mul_ne_zero h2 (weight_ne hp)

theorem spin_val (j : Fin 8) (k : Fin 2) : (spinPairEquiv.symm (j, k)).val = k.val + 2 * j.val := rfl
theorem mode_val (j : Fin 8) (C : Fin 3) : (colorModeEquiv (j, C)).val = C.val + 3 * j.val := rfl

/-- One of the five operators. -/
theorem hits_D {v : Fermion 2} {x : Fin (2 ^ 24)} (h : Hits v x) (m : Fin 5) {j : Fin 8} {i : Fin 24} (h0 : 2 * j.val = (lab m).val) (h1 : 1 + 2 * j.val = (lab' m).val)
    (hi : 3 * j.val = i.val) (hp : Allowed (ph m) x i) {y : Fin (2 ^ 24)} (hy : x.val ^^^ 2 ^ i.val = y.val) : Hits (D (fermi M) m v) y := by
  have h0 : spinPairEquiv.symm (j, (0 : Fin 2)) = lab m := Fin.ext (by rw [spin_val, ← h0]; exact Nat.zero_add _)
  have h1 : spinPairEquiv.symm (j, (1 : Fin 2)) = lab' m := Fin.ext (by rw [spin_val, ← h1]; rfl)
  have hi : colorModeEquiv (j, (0 : Fin 3)) = i := Fin.ext (by rw [mode_val, ← hi]; exact Nat.zero_add _)
  have hy : xorMask x i = y := Fin.ext hy
  subst hi hy
  have h2 := h.step j (0 : Fin 3) hp
  rw [h0, h1] at h2
  rw [D_apply]
  unfold fermi
  change Hits ((M).theta (lab m) (0 : Fin 3) v + ph m • (M).theta (lab' m) (0 : Fin 3) v) _
  rw [pairedAlgebraData_theta, pairedAlgebraData_theta]
  exact h2

theorem seed_coordinate : seedCoefficient 1250881 = -39 := by decide

theorem seed_hits : Hits originalFixed52Seed ⟨1250881, by decide⟩ := by
  refine ⟨literalPackedSeed, ((Real.sqrt 8072064 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (by positivity), ?_, ?_⟩
  · unfold originalFixed52Seed
    rw [Complex.coe_smul, smul_smul, mul_one_div, div_self (by positivity), one_smul]
  · change ((seedCoefficient 1250881 : ℤ) : ℂ) ≠ 0
    rw [seed_coordinate]; norm_num

theorem step_0 {v : Fermion 2} (h : Hits v ⟨1250881, by decide⟩) : Hits (D (fermi M) 4 v) ⟨1250889, by decide⟩ :=
  hits_D h 4 (j := 1) (i := 3) (by decide) (by decide) (by decide) (Or.inr ⟨show ph 4 = -Complex.I from rfl, by decide⟩) (by decide)

theorem step_1 {v : Fermion 2} (h : Hits v ⟨1250889, by decide⟩) : Hits (D (fermi M) 3 v) ⟨1250825, by decide⟩ :=
  hits_D h 3 (j := 2) (i := 6) (by decide) (by decide) (by decide) (Or.inl ⟨show ph 3 = Complex.I from rfl, by decide⟩) (by decide)

theorem step_2 {v : Fermion 2} (h : Hits v ⟨1250825, by decide⟩) : Hits (D (fermi M) 2 v) ⟨1250824, by decide⟩ :=
  hits_D h 2 (j := 0) (i := 0) (by decide) (by decide) (by decide) (Or.inl ⟨show ph 2 = Complex.I from rfl, by decide⟩) (by decide)

theorem step_3 {v : Fermion 2} (h : Hits v ⟨1250824, by decide⟩) : Hits (D (fermi M) 1 v) ⟨1250312, by decide⟩ :=
  hits_D h 1 (j := 3) (i := 9) (by decide) (by decide) (by decide) (Or.inl ⟨show ph 1 = Complex.I from rfl, by decide⟩) (by decide)

theorem step_4 {v : Fermion 2} (h : Hits v ⟨1250312, by decide⟩) : Hits (D (fermi M) 0 v) ⟨1283080, by decide⟩ :=
  hits_D h 0 (j := 5) (i := 15) (by decide) (by decide) (by decide) (Or.inr ⟨show ph 0 = -Complex.I from rfl, by decide⟩) (by decide)

theorem chain {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Fin 16 → Module.End ℂ V} {P₀ P₁ P₂ P₃ P₄ P₅ : V → Prop} (h0 : ∀ v, P₀ v → P₁ (D Q 4 v)) (h1 : ∀ v, P₁ v → P₂ (D Q 3 v))
    (h2 : ∀ v, P₂ v → P₃ (D Q 2 v)) (h3 : ∀ v, P₃ v → P₄ (D Q 1 v)) (h4 : ∀ v, P₄ v → P₅ (D Q 0 v)) {v : V} (h : P₀ v) : P₅ (five Q v) := h4 _ (h3 _ (h2 _ (h1 _ (h0 _ h))))

theorem five_hits {v : Fermion 2} (h : Hits v ⟨1250881, by decide⟩) : Hits (five (fermi M) v) ⟨1283080, by decide⟩ :=
  chain (P₀ := fun v => Hits v _) (P₁ := fun v => Hits v _) (P₂ := fun v => Hits v _) (P₃ := fun v => Hits v _) (P₄ := fun v => Hits v _) (P₅ := fun v => Hits v _)
    (fun _ => step_0) (fun _ => step_1) (fun _ => step_2) (fun _ => step_3) (fun _ => step_4) h

/-- **The product of the five fermion operators does not kill the seed.** -/
theorem seed_five : five (fermi M) originalFixed52Seed ≠ 0 := Hits.ne_zero (five_hits seed_hits)

/-- A vector killed by the eight rotations `J_{j8}` is killed by all rotations. -/
theorem all_planes {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Fin 9 → Fin 9 → Module.End ℂ V} (hJ : FCP.WeightRestriction.Rotations J) {v : V} (h : ∀ j, J j 8 v = 0) (j k : Fin 9) :
    J j k v = 0 := by
  by_cases hk : k = 8
  · rw [hk]; exact h j
  by_cases hj : j = 8
  · rw [hj, hJ.anti k 8, LinearMap.neg_apply, h k, neg_zero]
  have h1 := LinearMap.congr_fun (hJ.comm j 8 8 k) v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hJ.anti k 8, LinearMap.neg_apply, h k, h j, neg_zero, map_zero, map_zero, sub_zero, ite_eq_left rfl,
    ite_eq_right hj, ite_eq_right (Ne.symm hk), sub_zero, sub_zero, LinearMap.smul_apply] at h1
  by_cases hjk : j = k
  · have h2 := LinearMap.congr_fun (hJ.anti j j) v
    rw [LinearMap.neg_apply] at h2
    have h3 : (2 : ℂ) • J j j v = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    rw [← hjk]; exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · rw [ite_eq_right hjk, add_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem bump_zero {h : ℝ} (hh : 0 < h) (w : Fermion 2) : FCP.FiniteCore.bump h hh w 0 = w := by
  rw [FCP.FiniteCore.bump_apply, FCP.WeakRotation.radialCutoff_one (by rw [norm_zero]; norm_num), Complex.ofReal_one, one_smul]

theorem rot_same (i : Fin 9) (f : SmoothCore 2) : FCP.SliceTypeBound.rot M i i f = 0 := FCP.SingletShells.apply_of_eq_zero (rot_zero i) f

/-- The eight star planes suffice. -/
theorem planes_of_star {s : Fermion 2} (h : ∀ i : Fin 9, i ≠ 8 → FCP.CoreEstimate.fiberQuadratic M i 8 s = 0) (j k : Fin 9) (hjk : j ≠ k) : FCP.CoreEstimate.fiberQuadratic M j k s = 0 := by
  have h1 : ∀ i : Fin 9, FCP.SliceTypeBound.rot M i 8 (FCP.FiniteCore.bump 1 one_pos s) = 0 := fun i => by
    by_cases hi : i = 8
    · subst hi; exact rot_same 8 _
    · exact FCP.SingletShells.bump_rot one_pos hi (h i hi)
  have h2 := all_planes (FCP.FrameField.rot_rotations M) h1 j k
  rw [FCP.FiniteCore.rotation_bump one_pos hjk] at h2
  have h3 := congrArg (fun f : SmoothCore 2 => f 0) h2
  change FCP.FiniteCore.bump 1 one_pos _ 0 = 0 at h3
  rw [bump_zero] at h3
  exact (smul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num)))

/-- `Suitable` from the star planes and the gauge action, for the seed. -/
theorem suitable_of (h1 : ∀ i : SpaceIndex, i ≠ 8 → FCP.BFSSP3AuxHardyG18G.planeK M i originalFixed52Seed = 0)
    (h2 : ∀ g : GaugeGroup 2, FCP.BFSSSU2GaugeG4J.pairedGaugeData.fermion g originalFixed52Seed = originalFixed52Seed) : Suitable originalFixed52Seed :=
  ⟨planes_of_star fun i hi => by
    have h3 := h1 i hi
    rw [FCP.ZeroModeInvariance.fiber_eq i hi] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num), h2, seed_five⟩

#print axioms seed_coordinate
#print axioms seed_five
#print axioms planes_of_star
#print axioms suitable_of
end
end FCP.SeedWitness
