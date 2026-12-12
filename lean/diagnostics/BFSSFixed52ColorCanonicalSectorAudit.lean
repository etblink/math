import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorCanonicalSector

/-! Independent full-space consumer; no assumption about seed support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

theorem canonical_sector_width_bound (a b : Fin 3) (m : Occupation) :
    (colorActiveSites a b m).card ≤ 8 := by
  simpa using (Finset.card_le_univ (colorActiveSites a b m))

#print axioms canonical_sector_width_bound

theorem canonical_sector_width_controls :
    (colorActiveSites 0 1 0).card = 0 ∧
    (colorActiveSites 0 1 3).card = 0 ∧
    (colorActiveSites 0 1 9).card = 2 ∧
    (colorActiveSites 0 2 3).card = 1 ∧
    (colorActiveSites 1 2 4).card = 1 := by
  decide +kernel

#print axioms canonical_sector_width_controls

theorem canonical_sector_contains_original (a b : Fin 3) (m : Occupation) (hab : a < b) :
    ∃ (k : ℕ) (S : ColorSector k a b) (u : Fin (2 ^ k)),
      S.embedMask u = m ∧ StrictMono S.site ∧ k ≤ 8 := by
  exact ⟨(colorActiveSites a b m).card, canonicalColorSector a b m (ne_of_lt hab),
    canonicalCoordinate a b m, canonicalSector_recover a b m (ne_of_lt hab),
    canonicalSite_strictMono a b m, canonical_sector_width_bound a b m⟩

#print axioms canonical_sector_contains_original

/-- This conditional criterion exposes exactly the remaining seed binding
obligation: local annihilation on all canonical sectors suffices globally. -/
theorem canonical_sector_global_criterion (f : Occupation → ℤ) (a b : Fin 3)
    (hab : a < b)
    (hz : ∀ (m : Occupation) (u : Fin (2 ^ (colorActiveSites a b m).card)),
      templateResidual (k := (colorActiveSites a b m).card)
        (sectorVector (canonicalColorSector a b m (ne_of_lt hab)) f) u = 0)
    (m : Occupation) :
    packedColorPlane a b (integerPacked f) m = 0 := by
  let S := canonicalColorSector a b m (ne_of_lt hab)
  let u := canonicalCoordinate a b m
  have he : S.embedMask u = m := canonicalSector_recover a b m (ne_of_lt hab)
  have hzero : templateResidual (k := (colorActiveSites a b m).card)
      (sectorVector S f) u = 0 := hz m u
  calc
    _ = packedColorPlane a b (integerPacked f) (S.embedMask u) :=
      congrArg (fun t : Occupation => packedColorPlane a b (integerPacked f) t) he.symm
    _ = _ := by
      rw [packedColorPlane_sector_at S f u hab, hzero, mul_zero, Int.cast_zero]

#print axioms canonical_sector_global_criterion

end FCP.BFSSFixed52Independent
