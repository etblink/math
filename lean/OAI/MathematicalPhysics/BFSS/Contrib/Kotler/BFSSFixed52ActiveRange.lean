import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

/-! Exact finite coverage of active output buckets. Adjacent certified
intervals compose without reevaluating any bucket or trusting a manifest. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum

def ActiveBucketRange (i : SpaceIndex) (lo hi : ℕ) : Prop :=
  ∀ b : Fin 256, lo ≤ b.val → b.val < hi →
    bucketSortedZero b i (activePhase i) = true

theorem activeBucketRange_single (i : SpaceIndex) (b : Fin 256)
    (h : bucketSortedZero b i (activePhase i) = true) :
    ActiveBucketRange i b.val (b.val + 1) := by
  intro c hc hd
  have he : c = b := Fin.ext (by omega)
  subst c
  exact h

#print axioms activeBucketRange_single

theorem activeBucketRange_join (i : SpaceIndex) (lo mid hi : ℕ)
    (hl : ActiveBucketRange i lo mid) (hr : ActiveBucketRange i mid hi) :
    ActiveBucketRange i lo hi := by
  intro b hblo hbhi
  by_cases h : b.val < mid
  · exact hl b hblo h
  · exact hr b (by omega) hbhi

#print axioms activeBucketRange_join

theorem activeBucketRange_all (i : SpaceIndex) (h : ActiveBucketRange i 0 256)
    (b : Fin 256) : bucketSortedZero b i (activePhase i) = true :=
  h b (Nat.zero_le _) b.isLt

#print axioms activeBucketRange_all

end FCP.BFSSFixed52
