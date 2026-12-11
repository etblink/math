import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorPairedSign

/-! Conditional sector transport. The frame laws isolate geometry from the
arithmetic proof; existence and frozen coefficient binding are separate gates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedColor
open scoped BigOperators

def sectorFactor {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i : Fin k) : ℤ :=
  if u.val.testBit i.val then colorBitSign (spectator i) else 1

def sectorTwist {k : ℕ} (spectator : Fin k → Bool) (u : Fin (2 ^ k)) : ℤ :=
  ∏ i : Fin k, sectorFactor spectator u i

private theorem bitSign_square (b : Bool) :
    colorBitSign b * colorBitSign b = 1 := by
  cases b <;> decide

private theorem sectorFactor_square {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i : Fin k) :
    sectorFactor spectator u i * sectorFactor spectator u i = 1 := by
  unfold sectorFactor
  split
  · exact bitSign_square _
  · norm_num

theorem sectorTwist_square {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) :
    sectorTwist spectator u * sectorTwist spectator u = 1 := by
  unfold sectorTwist
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => sectorFactor_square spectator u i)

#print axioms sectorTwist_square

private theorem sectorFactor_same {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i j : Fin k) (h : i ≠ j) :
    sectorFactor spectator (xorMask (n := k) u i) j = sectorFactor spectator u j := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold sectorFactor
  rw [xorMask_bit, decide_eq_false hv]
  simp

private theorem sectorFactor_flip {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i : Fin k) :
    sectorFactor spectator (xorMask (n := k) u i) i =
      colorBitSign (spectator i) * sectorFactor spectator u i := by
  unfold sectorFactor
  rw [xorMask_bit, decide_eq_true rfl]
  cases hu : u.val.testBit i.val <;> cases hs : spectator i <;>
    simp [hu, hs, colorBitSign]

theorem sectorTwist_flip {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i : Fin k) :
    sectorTwist spectator (xorMask (n := k) u i) =
      colorBitSign (spectator i) * sectorTwist spectator u := by
  have hrest : (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
      sectorFactor spectator (xorMask (n := k) u i) j) =
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, sectorFactor spectator u j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact sectorFactor_same spectator u i j (Ne.symm (Finset.mem_erase.mp hj).1)
  calc
    _ = sectorFactor spectator (xorMask (n := k) u i) i *
        (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
          sectorFactor spectator (xorMask (n := k) u i) j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = colorBitSign (spectator i) *
        (sectorFactor spectator u i *
          (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, sectorFactor spectator u j)) := by
      rw [sectorFactor_flip, hrest, mul_assoc]
    _ = _ := congrArg (fun z : ℤ => colorBitSign (spectator i) * z)
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i))

#print axioms sectorTwist_flip

theorem sectorTwist_pair {k : ℕ} (spectator : Fin k → Bool)
    (u : Fin (2 ^ k)) (i : Fin k) :
    sectorTwist spectator u * sectorTwist spectator (xorMask (n := k) u i) =
      colorBitSign (spectator i) := by
  rw [sectorTwist_flip]
  calc
    _ = (sectorTwist spectator u * sectorTwist spectator u) *
        colorBitSign (spectator i) := by ring
    _ = _ := by rw [sectorTwist_square, one_mul]

#print axioms sectorTwist_pair

/-- The exact interface for a sector: every active site occurs once,
and the local toggle implements the original two-bit predecessor. -/
structure ColorSector (k : ℕ) (a b : Fin 3) where
  site : Fin k ↪ Fin 8
  embedMask : Fin (2 ^ k) → Occupation
  spectator : Fin k → Bool
  active : ∀ (u : Fin (2 ^ k)) (j : Fin 8),
    ((embedMask u).val.testBit (colorModeAt j a).val ≠
      (embedMask u).val.testBit (colorModeAt j b).val) ↔
      j ∈ (Finset.univ : Finset (Fin k)).map site
  qbit : ∀ (u : Fin (2 ^ k)) (i : Fin k),
    (embedMask u).val.testBit (colorModeAt (site i) b).val =
      u.val.testBit i.val
  predecessor : ∀ (u : Fin (2 ^ k)) (i : Fin k),
    colorPairPredecessor (embedMask u) (colorModeAt (site i) a) (colorModeAt (site i) b) =
      embedMask (xorMask (n := k) u i)
  spectator_eq : ∀ (u : Fin (2 ^ k)) (i : Fin k),
    colorSpectatorSign (embedMask u) (colorModeAt (site i) a) (colorModeAt (site i) b) =
      colorBitSign (spectator i)

def sectorVector {k : ℕ} {a b : Fin 3} (S : ColorSector k a b)
    (f : Occupation → ℤ) (u : Fin (2 ^ k)) : ℤ :=
  sectorTwist S.spectator u * f (S.embedMask u)

theorem colorPairedResidual_sector {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (f : Occupation → ℤ) (u : Fin (2 ^ k)) :
    colorPairedResidual f a b (S.embedMask u) =
      2 * sectorTwist S.spectator u * templateResidual (k := k) (sectorVector S f) u := by
  let m := S.embedMask u
  let T : Fin 8 → ℤ := fun j =>
    let p := colorModeAt j a
    let q := colorModeAt j b
    if m.val.testBit p.val = m.val.testBit q.val then 0
    else 2 * colorBitSign (m.val.testBit q.val) * colorSpectatorSign m p q *
      f (colorPairPredecessor m p q)
  change (∑ j : Fin 8, T j) = _
  calc
    _ = ∑ j ∈ (Finset.univ : Finset (Fin k)).map S.site, T j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have he : m.val.testBit (colorModeAt j a).val =
          m.val.testBit (colorModeAt j b).val := by
        by_contra hn
        exact hj ((S.active u j).mp hn)
      dsimp only [T]
      rw [ite_eq_left he]
    _ = ∑ i : Fin k, T (S.site i) := Finset.sum_map _ _ _
    _ = _ := by
      unfold templateResidual
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have ha : m.val.testBit (colorModeAt (S.site i) a).val ≠
          m.val.testBit (colorModeAt (S.site i) b).val :=
        (S.active u (S.site i)).mpr
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      dsimp only [T, m]
      rw [ite_eq_right ha, S.qbit u i, S.spectator_eq u i, S.predecessor u i]
      change 2 * colorBitSign (u.val.testBit i.val) * colorBitSign (S.spectator i) *
        f (S.embedMask (xorMask (n := k) u i)) =
          2 * sectorTwist S.spectator u *
            (colorBitSign (u.val.testBit i.val) *
              (sectorTwist S.spectator (xorMask (n := k) u i) *
                f (S.embedMask (xorMask (n := k) u i))))
      rw [← sectorTwist_pair S.spectator u i]
      ring

#print axioms colorPairedResidual_sector

theorem packedColorPlane_sector_at {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (f : Occupation → ℤ) (u : Fin (2 ^ k))
    (hab : a.val < b.val) :
    packedColorPlane a b (integerPacked f) (S.embedMask u) =
      ((2 * sectorTwist S.spectator u *
        templateResidual (k := k) (sectorVector S f) u : ℤ) : ℂ) := by
  rw [packedColorPlane_paired_at f a b (S.embedMask u) hab, colorPairedResidual_sector]

#print axioms packedColorPlane_sector_at

theorem packedColorPlane_sector_zero_of_template {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (f : Occupation → ℤ) (c : ℤ)
    (v : Fin (2 ^ k) → ℤ) (hab : a.val < b.val)
    (hbind : ∀ u, sectorVector S f u = c * v u)
    (hz : ∀ u, templateResidual (k := k) v u = 0)
    (u : Fin (2 ^ k)) :
    packedColorPlane a b (integerPacked f) (S.embedMask u) = 0 := by
  have hfun : sectorVector S f = (fun j => c * v j) := funext hbind
  have hres : templateResidual (k := k) (sectorVector S f) u = 0 := by
    calc
      _ = templateResidual (k := k) (fun j => c * v j) u :=
        congrArg (fun w : Fin (2 ^ k) → ℤ => templateResidual (k := k) w u) hfun
      _ = c * templateResidual (k := k) v u := templateResidual_scale (k := k) c v u
      _ = 0 := by rw [hz u, mul_zero]
  rw [packedColorPlane_sector_at S f u hab, hres, mul_zero, Int.cast_zero]

#print axioms packedColorPlane_sector_zero_of_template

end FCP.BFSSFixed52
