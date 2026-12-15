import diagnostics.Fixed52ExchangeChunks.B036

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.T036
open OAI.BFSSQuantum FCP.BFSSFixed52

private def treeLLLL_in : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2372184, -18), (2372400, -39), (2372760, -6)]
private def treeLLLL_out : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6)]

private theorem treeLLLL_perm : treeLLLL_in.Perm treeLLLL_out := by
  exact (List.perm_middle (a := ((2359314, -42) : ℕ × ℤ)) (l₁ := [(2359332, -42)]) (l₂ := [(2372184, -18), (2372400, -39), (2372760, -6)])).trans (List.Perm.cons (2359314, -42) ((List.perm_middle (a := ((2359332, -42) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2372184, -18), (2372400, -39), (2372760, -6)])).trans (List.Perm.cons (2359332, -42) ((List.perm_middle (a := ((2372184, -18) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2372400, -39), (2372760, -6)])).trans (List.Perm.cons (2372184, -18) ((List.perm_middle (a := ((2372400, -39) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2372760, -6)])).trans (List.Perm.cons (2372400, -39) ((List.perm_middle (a := ((2372760, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2372760, -6) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLLLR_in : List (ℕ × ℤ) := [(2380392, -18), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15)]
private def treeLLLR_out : List (ℕ × ℤ) := [(2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18)]

private theorem treeLLLR_perm : treeLLLR_in.Perm treeLLLR_out := by
  exact (List.perm_middle (a := ((2372904, -15) : ℕ × ℤ)) (l₁ := [(2380392, -18), (2373744, -39), (2373912, 24), (2373800, -15)]) (l₂ := [])).trans (List.Perm.cons (2372904, -15) ((List.perm_middle (a := ((2373744, -39) : ℕ × ℤ)) (l₁ := [(2380392, -18)]) (l₂ := [(2373912, 24), (2373800, -15)])).trans (List.Perm.cons (2373744, -39) ((List.perm_middle (a := ((2373800, -15) : ℕ × ℤ)) (l₁ := [(2380392, -18), (2373912, 24)]) (l₂ := [])).trans (List.Perm.cons (2373800, -15) ((List.perm_middle (a := ((2373912, 24) : ℕ × ℤ)) (l₁ := [(2380392, -18)]) (l₂ := [])).trans (List.Perm.cons (2373912, 24) ((List.perm_middle (a := ((2380392, -18) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2380392, -18) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLLL_in : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2372184, -18), (2372400, -39), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6)]
private def treeLLL_out : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18)]

private theorem treeLLL_left : treeLLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2372904)) = treeLLLL_in := by
  decide +kernel

private theorem treeLLL_right : treeLLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2372904)) = treeLLLR_in := by
  decide +kernel

private theorem treeLLL_join : treeLLL_out = treeLLLL_out ++ treeLLLR_out := rfl

section
attribute [local irreducible] treeLLL_in treeLLL_out treeLLLL_in treeLLLL_out treeLLLR_in treeLLLR_out

private theorem treeLLL_perm : treeLLL_in.Perm treeLLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2372904)) treeLLL_in
  rw [treeLLL_left, treeLLL_right] at hp
  rw [treeLLL_join]
  exact hp.symm.trans (treeLLLL_perm.append treeLLLR_perm)

end

private def treeLLRL_in : List (ℕ × ℤ) := [(2380464, 39), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24)]
private def treeLLRL_out : List (ℕ × ℤ) := [(2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15)]

private theorem treeLLRL_perm : treeLLRL_in.Perm treeLLRL_out := by
  exact (List.perm_middle (a := ((2380464, 39) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24)])).trans (List.Perm.cons (2380464, 39) ((List.perm_middle (a := ((2380912, 39) : ℕ × ℤ)) (l₁ := [(2381976, -15)]) (l₂ := [(2381080, -15), (2380968, 24)])).trans (List.Perm.cons (2380912, 39) ((List.perm_middle (a := ((2380968, 24) : ℕ × ℤ)) (l₁ := [(2381976, -15), (2381080, -15)]) (l₂ := [])).trans (List.Perm.cons (2380968, 24) ((List.perm_middle (a := ((2381080, -15) : ℕ × ℤ)) (l₁ := [(2381976, -15)]) (l₂ := [])).trans (List.Perm.cons (2381080, -15) ((List.perm_middle (a := ((2381976, -15) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2381976, -15) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLLRR_in : List (ℕ × ℤ) := [(2382120, -6), (2384496, -48), (2384664, 24), (2384552, -24), (2385000, -24), (2385072, 24)]
private def treeLLRR_out : List (ℕ × ℤ) := [(2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24)]

private theorem treeLLRR_perm : treeLLRR_in.Perm treeLLRR_out := by
  exact (List.perm_middle (a := ((2382120, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2384496, -48), (2384664, 24), (2384552, -24), (2385000, -24), (2385072, 24)])).trans (List.Perm.cons (2382120, -6) ((List.perm_middle (a := ((2384496, -48) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2384664, 24), (2384552, -24), (2385000, -24), (2385072, 24)])).trans (List.Perm.cons (2384496, -48) ((List.perm_middle (a := ((2384552, -24) : ℕ × ℤ)) (l₁ := [(2384664, 24)]) (l₂ := [(2385000, -24), (2385072, 24)])).trans (List.Perm.cons (2384552, -24) ((List.perm_middle (a := ((2384664, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2385000, -24), (2385072, 24)])).trans (List.Perm.cons (2384664, 24) ((List.perm_middle (a := ((2385000, -24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2385072, 24)])).trans (List.Perm.cons (2385000, -24) ((List.perm_middle (a := ((2385072, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2385072, 24) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))

private def treeLLR_in : List (ℕ × ℤ) := [(2380464, 39), (2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24), (2384496, -48), (2384664, 24), (2384552, -24), (2385000, -24), (2385072, 24)]
private def treeLLR_out : List (ℕ × ℤ) := [(2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24)]

private theorem treeLLR_left : treeLLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2382120)) = treeLLRL_in := by
  decide +kernel

private theorem treeLLR_right : treeLLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2382120)) = treeLLRR_in := by
  decide +kernel

private theorem treeLLR_join : treeLLR_out = treeLLRL_out ++ treeLLRR_out := rfl

section
attribute [local irreducible] treeLLR_in treeLLR_out treeLLRL_in treeLLRL_out treeLLRR_in treeLLRR_out

private theorem treeLLR_perm : treeLLR_in.Perm treeLLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2382120)) treeLLR_in
  rw [treeLLR_left, treeLLR_right] at hp
  rw [treeLLR_join]
  exact hp.symm.trans (treeLLRL_perm.append treeLLRR_perm)

end

private def treeLL_in : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2380464, 39), (2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24), (2372184, -18), (2372400, -39), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6), (2384496, -48), (2384664, 24), (2384552, -24), (2385000, -24), (2385072, 24)]
private def treeLL_out : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18), (2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24)]

private theorem treeLL_left : treeLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2380464)) = treeLLL_in := by
  decide +kernel

private theorem treeLL_right : treeLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2380464)) = treeLLR_in := by
  decide +kernel

private theorem treeLL_join : treeLL_out = treeLLL_out ++ treeLLR_out := rfl

section
attribute [local irreducible] treeLL_in treeLL_out treeLLL_in treeLLL_out treeLLR_in treeLLR_out

private theorem treeLL_perm : treeLL_in.Perm treeLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2380464)) treeLL_in
  rw [treeLL_left, treeLL_right] at hp
  rw [treeLL_join]
  exact hp.symm.trans (treeLLL_perm.append treeLLR_perm)

end

private def treeLRLL_in : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396772, -10), (2396754, -10)]
private def treeLRLL_out : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10)]

private theorem treeLRLL_perm : treeLRLL_in.Perm treeLRLL_out := by
  exact (List.perm_middle (a := ((2386008, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2386224, 24), (2396745, 20), (2396772, -10), (2396754, -10)])).trans (List.Perm.cons (2386008, 24) ((List.perm_middle (a := ((2386224, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2396745, 20), (2396772, -10), (2396754, -10)])).trans (List.Perm.cons (2386224, 24) ((List.perm_middle (a := ((2396745, 20) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2396772, -10), (2396754, -10)])).trans (List.Perm.cons (2396745, 20) ((List.perm_middle (a := ((2396754, -10) : ℕ × ℤ)) (l₁ := [(2396772, -10)]) (l₂ := [])).trans (List.Perm.cons (2396754, -10) ((List.perm_middle (a := ((2396772, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2396772, -10) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLRLR_in : List (ℕ × ℤ) := [(2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2397258, -10)]
private def treeLRLR_out : List (ℕ × ℤ) := [(2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10)]

private theorem treeLRLR_perm : treeLRLR_in.Perm treeLRLR_out := by
  exact (List.perm_middle (a := ((2396810, -10) : ℕ × ℤ)) (l₁ := [(2396940, -10), (2396961, -10)]) (l₂ := [(2396817, -10), (2397258, -10)])).trans (List.Perm.cons (2396810, -10) ((List.perm_middle (a := ((2396817, -10) : ℕ × ℤ)) (l₁ := [(2396940, -10), (2396961, -10)]) (l₂ := [(2397258, -10)])).trans (List.Perm.cons (2396817, -10) ((List.perm_middle (a := ((2396940, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2396961, -10), (2397258, -10)])).trans (List.Perm.cons (2396940, -10) ((List.perm_middle (a := ((2396961, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2397258, -10)])).trans (List.Perm.cons (2396961, -10) ((List.perm_middle (a := ((2397258, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2397258, -10) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLRL_in : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2397258, -10)]
private def treeLRL_out : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10)]

private theorem treeLRL_left : treeLRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2396810)) = treeLRLL_in := by
  decide +kernel

private theorem treeLRL_right : treeLRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2396810)) = treeLRLR_in := by
  decide +kernel

private theorem treeLRL_join : treeLRL_out = treeLRLL_out ++ treeLRLR_out := rfl

section
attribute [local irreducible] treeLRL_in treeLRL_out treeLRLL_in treeLRLL_out treeLRLR_in treeLRLR_out

private theorem treeLRL_perm : treeLRL_in.Perm treeLRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2396810)) treeLRL_in
  rw [treeLRL_left, treeLRL_right] at hp
  rw [treeLRL_join]
  exact hp.symm.trans (treeLRLL_perm.append treeLRLR_perm)

end

private def treeLRRL_in : List (ℕ × ℤ) := [(2397265, -10), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)]
private def treeLRRL_out : List (ℕ × ℤ) := [(2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8)]

private theorem treeLRRL_perm : treeLRRL_in.Perm treeLRRL_out := by
  exact (List.perm_middle (a := ((2397265, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)])).trans (List.Perm.cons (2397265, -10) ((List.perm_middle (a := ((2397321, -10) : ℕ × ℤ)) (l₁ := [(2397460, -8)]) (l₂ := [(2397348, -8), (2397330, -24)])).trans (List.Perm.cons (2397321, -10) ((List.perm_middle (a := ((2397330, -24) : ℕ × ℤ)) (l₁ := [(2397460, -8), (2397348, -8)]) (l₂ := [])).trans (List.Perm.cons (2397330, -24) ((List.perm_middle (a := ((2397348, -8) : ℕ × ℤ)) (l₁ := [(2397460, -8)]) (l₂ := [])).trans (List.Perm.cons (2397348, -8) ((List.perm_middle (a := ((2397460, -8) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2397460, -8) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLRRR_in : List (ℕ × ℤ) := [(2398284, -10), (2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8), (2397474, -8)]
private def treeLRRR_out : List (ℕ × ℤ) := [(2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10)]

private theorem treeLRRR_perm : treeLRRR_in.Perm treeLRRR_out := by
  exact (List.perm_middle (a := ((2397474, -8) : ℕ × ℤ)) (l₁ := [(2398284, -10), (2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8)]) (l₂ := [])).trans (List.Perm.cons (2397474, -8) ((List.perm_middle (a := ((2398284, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8)])).trans (List.Perm.cons (2398284, -10) ((List.perm_middle (a := ((2398305, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2398473, -10), (2398370, -8), (2398356, -8)])).trans (List.Perm.cons (2398305, -10) ((List.perm_middle (a := ((2398356, -8) : ℕ × ℤ)) (l₁ := [(2398473, -10), (2398370, -8)]) (l₂ := [])).trans (List.Perm.cons (2398356, -8) ((List.perm_middle (a := ((2398370, -8) : ℕ × ℤ)) (l₁ := [(2398473, -10)]) (l₂ := [])).trans (List.Perm.cons (2398370, -8) ((List.perm_middle (a := ((2398473, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2398473, -10) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))

private def treeLRR_in : List (ℕ × ℤ) := [(2398284, -10), (2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8), (2397265, -10), (2397474, -8), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)]
private def treeLRR_out : List (ℕ × ℤ) := [(2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8), (2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10)]

private theorem treeLRR_left : treeLRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2397474)) = treeLRRL_in := by
  decide +kernel

private theorem treeLRR_right : treeLRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2397474)) = treeLRRR_in := by
  decide +kernel

private theorem treeLRR_join : treeLRR_out = treeLRRL_out ++ treeLRRR_out := rfl

section
attribute [local irreducible] treeLRR_in treeLRR_out treeLRRL_in treeLRRL_out treeLRRR_in treeLRRR_out

private theorem treeLRR_perm : treeLRR_in.Perm treeLRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2397474)) treeLRR_in
  rw [treeLRR_left, treeLRR_right] at hp
  rw [treeLRR_join]
  exact hp.symm.trans (treeLRRL_perm.append treeLRRR_perm)

end

private def treeLR_in : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2398284, -10), (2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8), (2397258, -10), (2397265, -10), (2397474, -8), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)]
private def treeLR_out : List (ℕ × ℤ) := [(2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10), (2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8), (2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10)]

private theorem treeLR_left : treeLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2397265)) = treeLRL_in := by
  decide +kernel

private theorem treeLR_right : treeLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2397265)) = treeLRR_in := by
  decide +kernel

private theorem treeLR_join : treeLR_out = treeLRL_out ++ treeLRR_out := rfl

section
attribute [local irreducible] treeLR_in treeLR_out treeLRL_in treeLRL_out treeLRR_in treeLRR_out

private theorem treeLR_perm : treeLR_in.Perm treeLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2397265)) treeLR_in
  rw [treeLR_left, treeLR_right] at hp
  rw [treeLR_join]
  exact hp.symm.trans (treeLRL_perm.append treeLRR_perm)

end

private def treeL_in : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2380464, 39), (2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24), (2372184, -18), (2372400, -39), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6), (2384496, -48), (2384664, 24), (2384552, -24), (2386008, 24), (2386224, 24), (2385000, -24), (2385072, 24), (2396745, 20), (2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2398284, -10), (2398305, -10), (2398473, -10), (2398370, -8), (2398356, -8), (2397258, -10), (2397265, -10), (2397474, -8), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)]
private def treeL_out : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18), (2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24), (2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10), (2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8), (2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10)]

private theorem treeL_left : treeL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2386008)) = treeLL_in := by
  decide +kernel

private theorem treeL_right : treeL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2386008)) = treeLR_in := by
  decide +kernel

private theorem treeL_join : treeL_out = treeLL_out ++ treeLR_out := rfl

section
attribute [local irreducible] treeL_in treeL_out treeLL_in treeLL_out treeLR_in treeLR_out

private theorem treeL_perm : treeL_in.Perm treeL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2386008)) treeL_in
  rw [treeL_left, treeL_right] at hp
  rw [treeL_join]
  exact hp.symm.trans (treeLL_perm.append treeLR_perm)

end

private def treeRLLL_in : List (ℕ × ℤ) := [(2398500, -24), (2398482, -8), (2400842, 26), (2400849, 8), (2400905, 8)]
private def treeRLLL_out : List (ℕ × ℤ) := [(2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8)]

private theorem treeRLLL_perm : treeRLLL_in.Perm treeRLLL_out := by
  exact (List.perm_middle (a := ((2398482, -8) : ℕ × ℤ)) (l₁ := [(2398500, -24)]) (l₂ := [(2400842, 26), (2400849, 8), (2400905, 8)])).trans (List.Perm.cons (2398482, -8) ((List.perm_middle (a := ((2398500, -24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2400842, 26), (2400849, 8), (2400905, 8)])).trans (List.Perm.cons (2398500, -24) ((List.perm_middle (a := ((2400842, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2400849, 8), (2400905, 8)])).trans (List.Perm.cons (2400842, 26) ((List.perm_middle (a := ((2400849, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2400905, 8)])).trans (List.Perm.cons (2400849, 8) ((List.perm_middle (a := ((2400905, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2400905, 8) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRLLR_in : List (ℕ × ℤ) := [(2401058, -26), (2401044, 13), (2400932, 13), (2401353, 8), (2401380, 13)]
private def treeRLLR_out : List (ℕ × ℤ) := [(2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13)]

private theorem treeRLLR_perm : treeRLLR_in.Perm treeRLLR_out := by
  exact (List.perm_middle (a := ((2400932, 13) : ℕ × ℤ)) (l₁ := [(2401058, -26), (2401044, 13)]) (l₂ := [(2401353, 8), (2401380, 13)])).trans (List.Perm.cons (2400932, 13) ((List.perm_middle (a := ((2401044, 13) : ℕ × ℤ)) (l₁ := [(2401058, -26)]) (l₂ := [(2401353, 8), (2401380, 13)])).trans (List.Perm.cons (2401044, 13) ((List.perm_middle (a := ((2401058, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2401353, 8), (2401380, 13)])).trans (List.Perm.cons (2401058, -26) ((List.perm_middle (a := ((2401353, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2401380, 13)])).trans (List.Perm.cons (2401353, 8) ((List.perm_middle (a := ((2401380, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2401380, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRLL_in : List (ℕ × ℤ) := [(2398500, -24), (2398482, -8), (2400842, 26), (2400849, 8), (2401058, -26), (2401044, 13), (2400905, 8), (2400932, 13), (2401353, 8), (2401380, 13)]
private def treeRLL_out : List (ℕ × ℤ) := [(2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13)]

private theorem treeRLL_left : treeRLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2400932)) = treeRLLL_in := by
  decide +kernel

private theorem treeRLL_right : treeRLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2400932)) = treeRLLR_in := by
  decide +kernel

private theorem treeRLL_join : treeRLL_out = treeRLLL_out ++ treeRLLR_out := rfl

section
attribute [local irreducible] treeRLL_in treeRLL_out treeRLLL_in treeRLLL_out treeRLLR_in treeRLLR_out

private theorem treeRLL_perm : treeRLL_in.Perm treeRLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2400932)) treeRLL_in
  rw [treeRLL_left, treeRLL_right] at hp
  rw [treeRLL_join]
  exact hp.symm.trans (treeRLLL_perm.append treeRLLR_perm)

end

private def treeRLRL_in : List (ℕ × ℤ) := [(2402402, -26), (2402388, 13), (2401548, 13), (2401569, -2), (2401425, -6)]
private def treeRLRL_out : List (ℕ × ℤ) := [(2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26)]

private theorem treeRLRL_perm : treeRLRL_in.Perm treeRLRL_out := by
  exact (List.perm_middle (a := ((2401425, -6) : ℕ × ℤ)) (l₁ := [(2402402, -26), (2402388, 13), (2401548, 13), (2401569, -2)]) (l₂ := [])).trans (List.Perm.cons (2401425, -6) ((List.perm_middle (a := ((2401548, 13) : ℕ × ℤ)) (l₁ := [(2402402, -26), (2402388, 13)]) (l₂ := [(2401569, -2)])).trans (List.Perm.cons (2401548, 13) ((List.perm_middle (a := ((2401569, -2) : ℕ × ℤ)) (l₁ := [(2402402, -26), (2402388, 13)]) (l₂ := [])).trans (List.Perm.cons (2401569, -2) ((List.perm_middle (a := ((2402388, 13) : ℕ × ℤ)) (l₁ := [(2402402, -26)]) (l₂ := [])).trans (List.Perm.cons (2402388, 13) ((List.perm_middle (a := ((2402402, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2402402, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRLRR_in : List (ℕ × ℤ) := [(2409036, 26), (2409057, 8), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2)]
private def treeRLRR_out : List (ℕ × ℤ) := [(2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8)]

private theorem treeRLRR_perm : treeRLRR_in.Perm treeRLRR_out := by
  exact (List.perm_middle (a := ((2402444, 13) : ℕ × ℤ)) (l₁ := [(2409036, 26), (2409057, 8), (2402570, -26), (2402577, -2)]) (l₂ := [(2402465, -2)])).trans (List.Perm.cons (2402444, 13) ((List.perm_middle (a := ((2402465, -2) : ℕ × ℤ)) (l₁ := [(2409036, 26), (2409057, 8), (2402570, -26), (2402577, -2)]) (l₂ := [])).trans (List.Perm.cons (2402465, -2) ((List.perm_middle (a := ((2402570, -26) : ℕ × ℤ)) (l₁ := [(2409036, 26), (2409057, 8)]) (l₂ := [(2402577, -2)])).trans (List.Perm.cons (2402570, -26) ((List.perm_middle (a := ((2402577, -2) : ℕ × ℤ)) (l₁ := [(2409036, 26), (2409057, 8)]) (l₂ := [])).trans (List.Perm.cons (2402577, -2) ((List.perm_middle (a := ((2409036, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2409057, 8)])).trans (List.Perm.cons (2409036, 26) ((List.perm_middle (a := ((2409057, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2409057, 8) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))

private def treeRLR_in : List (ℕ × ℤ) := [(2409036, 26), (2409057, 8), (2402402, -26), (2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2), (2401548, 13), (2401569, -2), (2401425, -6)]
private def treeRLR_out : List (ℕ × ℤ) := [(2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8)]

private theorem treeRLR_left : treeRLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2402444)) = treeRLRL_in := by
  decide +kernel

private theorem treeRLR_right : treeRLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2402444)) = treeRLRR_in := by
  decide +kernel

private theorem treeRLR_join : treeRLR_out = treeRLRL_out ++ treeRLRR_out := rfl

section
attribute [local irreducible] treeRLR_in treeRLR_out treeRLRL_in treeRLRL_out treeRLRR_in treeRLRR_out

private theorem treeRLR_perm : treeRLR_in.Perm treeRLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2402444)) treeRLR_in
  rw [treeRLR_left, treeRLR_right] at hp
  rw [treeRLR_join]
  exact hp.symm.trans (treeRLRL_perm.append treeRLRR_perm)

end

private def treeRL_in : List (ℕ × ℤ) := [(2398500, -24), (2398482, -8), (2409036, 26), (2409057, 8), (2400842, 26), (2400849, 8), (2401058, -26), (2401044, 13), (2400905, 8), (2400932, 13), (2402402, -26), (2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2), (2401353, 8), (2401380, 13), (2401548, 13), (2401569, -2), (2401425, -6)]
private def treeRL_out : List (ℕ × ℤ) := [(2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13), (2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8)]

private theorem treeRL_left : treeRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2401425)) = treeRLL_in := by
  decide +kernel

private theorem treeRL_right : treeRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2401425)) = treeRLR_in := by
  decide +kernel

private theorem treeRL_join : treeRL_out = treeRLL_out ++ treeRLR_out := rfl

section
attribute [local irreducible] treeRL_in treeRL_out treeRLL_in treeRLL_out treeRLR_in treeRLR_out

private theorem treeRL_perm : treeRL_in.Perm treeRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2401425)) treeRL_in
  rw [treeRL_left, treeRL_right] at hp
  rw [treeRL_join]
  exact hp.symm.trans (treeRLL_perm.append treeRLR_perm)

end

private def treeRRLL_in : List (ℕ × ℤ) := [(2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2409556, -26)]
private def treeRRLL_out : List (ℕ × ℤ) := [(2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26)]

private theorem treeRRLL_perm : treeRRLL_in.Perm treeRRLL_out := by
  exact (List.perm_middle (a := ((2409108, -26) : ℕ × ℤ)) (l₁ := [(2409225, 8), (2409234, 13), (2409122, 13)]) (l₂ := [(2409556, -26)])).trans (List.Perm.cons (2409108, -26) ((List.perm_middle (a := ((2409122, 13) : ℕ × ℤ)) (l₁ := [(2409225, 8), (2409234, 13)]) (l₂ := [(2409556, -26)])).trans (List.Perm.cons (2409122, 13) ((List.perm_middle (a := ((2409225, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2409234, 13), (2409556, -26)])).trans (List.Perm.cons (2409225, 8) ((List.perm_middle (a := ((2409234, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2409556, -26)])).trans (List.Perm.cons (2409234, 13) ((List.perm_middle (a := ((2409556, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2409556, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRRLR_in : List (ℕ × ℤ) := [(2410569, 8), (2409570, 13), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2)]
private def treeRRLR_out : List (ℕ × ℤ) := [(2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8)]

private theorem treeRRLR_perm : treeRRLR_in.Perm treeRRLR_out := by
  exact (List.perm_middle (a := ((2409570, 13) : ℕ × ℤ)) (l₁ := [(2410569, 8)]) (l₂ := [(2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2)])).trans (List.Perm.cons (2409570, 13) ((List.perm_middle (a := ((2409612, -26) : ℕ × ℤ)) (l₁ := [(2410569, 8), (2409738, 13), (2409745, -2)]) (l₂ := [(2409633, -2)])).trans (List.Perm.cons (2409612, -26) ((List.perm_middle (a := ((2409633, -2) : ℕ × ℤ)) (l₁ := [(2410569, 8), (2409738, 13), (2409745, -2)]) (l₂ := [])).trans (List.Perm.cons (2409633, -2) ((List.perm_middle (a := ((2409738, 13) : ℕ × ℤ)) (l₁ := [(2410569, 8)]) (l₂ := [(2409745, -2)])).trans (List.Perm.cons (2409738, 13) ((List.perm_middle (a := ((2409745, -2) : ℕ × ℤ)) (l₁ := [(2410569, 8)]) (l₂ := [])).trans (List.Perm.cons (2409745, -2) ((List.perm_middle (a := ((2410569, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2410569, 8) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))

private def treeRRL_in : List (ℕ × ℤ) := [(2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2410569, 8), (2409570, 13), (2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2)]
private def treeRRL_out : List (ℕ × ℤ) := [(2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26), (2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8)]

private theorem treeRRL_left : treeRRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2409570)) = treeRRLL_in := by
  decide +kernel

private theorem treeRRL_right : treeRRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2409570)) = treeRRLR_in := by
  decide +kernel

private theorem treeRRL_join : treeRRL_out = treeRRLL_out ++ treeRRLR_out := rfl

section
attribute [local irreducible] treeRRL_in treeRRL_out treeRRLL_in treeRRLL_out treeRRLR_in treeRRLR_out

private theorem treeRRL_perm : treeRRL_in.Perm treeRRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2409570)) treeRRL_in
  rw [treeRRL_left, treeRRL_right] at hp
  rw [treeRRL_join]
  exact hp.symm.trans (treeRRLL_perm.append treeRRLR_perm)

end

private def treeRRRL_in : List (ℕ × ℤ) := [(2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2422512, 24)]
private def treeRRRL_out : List (ℕ × ℤ) := [(2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24)]

private theorem treeRRRL_perm : treeRRRL_in.Perm treeRRRL_out := by
  exact (List.perm_middle (a := ((2410578, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2410785, -6), (2410634, 13), (2410641, -2), (2422512, 24)])).trans (List.Perm.cons (2410578, 13) ((List.perm_middle (a := ((2410634, 13) : ℕ × ℤ)) (l₁ := [(2410785, -6)]) (l₂ := [(2410641, -2), (2422512, 24)])).trans (List.Perm.cons (2410634, 13) ((List.perm_middle (a := ((2410641, -2) : ℕ × ℤ)) (l₁ := [(2410785, -6)]) (l₂ := [(2422512, 24)])).trans (List.Perm.cons (2410641, -2) ((List.perm_middle (a := ((2410785, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2422512, 24)])).trans (List.Perm.cons (2410785, -6) ((List.perm_middle (a := ((2422512, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2422512, 24) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRRRR_in : List (ℕ × ℤ) := [(2423664, 24), (2423720, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]
private def treeRRRR_out : List (ℕ × ℤ) := [(2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]

private theorem treeRRRR_perm : treeRRRR_in.Perm treeRRRR_out := by
  exact (List.perm_middle (a := ((2422680, 24) : ℕ × ℤ)) (l₁ := [(2423664, 24), (2423720, 24)]) (l₂ := [(2424168, 24), (2424024, 24), (2424240, -48)])).trans (List.Perm.cons (2422680, 24) ((List.perm_middle (a := ((2423664, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2423720, 24), (2424168, 24), (2424024, 24), (2424240, -48)])).trans (List.Perm.cons (2423664, 24) ((List.perm_middle (a := ((2423720, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2424168, 24), (2424024, 24), (2424240, -48)])).trans (List.Perm.cons (2423720, 24) ((List.perm_middle (a := ((2424024, 24) : ℕ × ℤ)) (l₁ := [(2424168, 24)]) (l₂ := [(2424240, -48)])).trans (List.Perm.cons (2424024, 24) ((List.perm_middle (a := ((2424168, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2424240, -48)])).trans (List.Perm.cons (2424168, 24) ((List.perm_middle (a := ((2424240, -48) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2424240, -48) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))

private def treeRRR_in : List (ℕ × ℤ) := [(2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2423664, 24), (2423720, 24), (2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]
private def treeRRR_out : List (ℕ × ℤ) := [(2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]

private theorem treeRRR_left : treeRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2422680)) = treeRRRL_in := by
  decide +kernel

private theorem treeRRR_right : treeRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2422680)) = treeRRRR_in := by
  decide +kernel

private theorem treeRRR_join : treeRRR_out = treeRRRL_out ++ treeRRRR_out := rfl

section
attribute [local irreducible] treeRRR_in treeRRR_out treeRRRL_in treeRRRL_out treeRRRR_in treeRRRR_out

private theorem treeRRR_perm : treeRRR_in.Perm treeRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2422680)) treeRRR_in
  rw [treeRRR_left, treeRRR_right] at hp
  rw [treeRRR_join]
  exact hp.symm.trans (treeRRRL_perm.append treeRRRR_perm)

end

private def treeRR_in : List (ℕ × ℤ) := [(2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2410569, 8), (2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2409570, 13), (2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2), (2423664, 24), (2423720, 24), (2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]
private def treeRR_out : List (ℕ × ℤ) := [(2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26), (2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8), (2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]

private theorem treeRR_left : treeRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2410578)) = treeRRL_in := by
  decide +kernel

private theorem treeRR_right : treeRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2410578)) = treeRRR_in := by
  decide +kernel

private theorem treeRR_join : treeRR_out = treeRRL_out ++ treeRRR_out := rfl

section
attribute [local irreducible] treeRR_in treeRR_out treeRRL_in treeRRL_out treeRRR_in treeRRR_out

private theorem treeRR_perm : treeRR_in.Perm treeRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2410578)) treeRR_in
  rw [treeRR_left, treeRR_right] at hp
  rw [treeRR_join]
  exact hp.symm.trans (treeRRL_perm.append treeRRR_perm)

end

private def treeR_in : List (ℕ × ℤ) := [(2398500, -24), (2398482, -8), (2409036, 26), (2409057, 8), (2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2410569, 8), (2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2409570, 13), (2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2), (2400842, 26), (2400849, 8), (2401058, -26), (2401044, 13), (2400905, 8), (2400932, 13), (2402402, -26), (2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2), (2401353, 8), (2401380, 13), (2401548, 13), (2401569, -2), (2401425, -6), (2423664, 24), (2423720, 24), (2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]
private def treeR_out : List (ℕ × ℤ) := [(2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13), (2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8), (2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26), (2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8), (2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]

private theorem treeR_left : treeR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2409108)) = treeRL_in := by
  decide +kernel

private theorem treeR_right : treeR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2409108)) = treeRR_in := by
  decide +kernel

private theorem treeR_join : treeR_out = treeRL_out ++ treeRR_out := rfl

section
attribute [local irreducible] treeR_in treeR_out treeRL_in treeRL_out treeRR_in treeRR_out

private theorem treeR_perm : treeR_in.Perm treeR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2409108)) treeR_in
  rw [treeR_left, treeR_right] at hp
  rw [treeR_join]
  exact hp.symm.trans (treeRL_perm.append treeRR_perm)

end

private def tree_in : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2380464, 39), (2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24), (2372184, -18), (2372400, -39), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6), (2384496, -48), (2384664, 24), (2384552, -24), (2386008, 24), (2386224, 24), (2385000, -24), (2385072, 24), (2396745, 20), (2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2398284, -10), (2398305, -10), (2398473, -10), (2398500, -24), (2398482, -8), (2398370, -8), (2398356, -8), (2397258, -10), (2397265, -10), (2397474, -8), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24), (2409036, 26), (2409057, 8), (2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2410569, 8), (2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2409570, 13), (2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2), (2400842, 26), (2400849, 8), (2401058, -26), (2401044, 13), (2400905, 8), (2400932, 13), (2402402, -26), (2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2), (2401353, 8), (2401380, 13), (2401548, 13), (2401569, -2), (2401425, -6), (2423664, 24), (2423720, 24), (2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]
private def tree_out : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18), (2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24), (2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10), (2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8), (2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10), (2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13), (2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8), (2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26), (2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8), (2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]

private theorem tree_left : tree_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2398482)) = treeL_in := by
  decide +kernel

private theorem tree_right : tree_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2398482)) = treeR_in := by
  decide +kernel

private theorem tree_join : tree_out = treeL_out ++ treeR_out := rfl

section
attribute [local irreducible] tree_in tree_out treeL_in treeL_out treeR_in treeR_out

private theorem tree_perm : tree_in.Perm tree_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2398482)) tree_in
  rw [tree_left, tree_right] at hp
  rw [tree_join]
  exact hp.symm.trans (treeL_perm.append treeR_perm)

end

theorem mapped_perm : ((colorSourceBlock 36).map exchangeRecord).Perm (colorSourceBlock 36) := by
  rw [FCP.BFSSFixed52ExchangeChunks.B036.source_eq, FCP.BFSSFixed52ExchangeChunks.B036.map_eq]
  exact tree_perm

#print axioms mapped_perm

theorem block_transport (m : Occupation) :
    recordSum (exchangeMask m).val (colorSourceBlock 36) =
      exchangeSign m * recordSum m.val (colorSourceBlock 36) := by
  have hb : ∀ r ∈ colorSourceBlock 36, r.1 < 2 ^ 24 := by
    rw [FCP.BFSSFixed52ExchangeChunks.B036.source_eq]
    exact FCP.BFSSFixed52ExchangeChunks.B036.source_bounded
  calc
    _ = recordSum (exchangeMask m).val ((colorSourceBlock 36).map exchangeRecord) :=
      (recordSum_perm_color _ mapped_perm).symm
    _ = _ := exchangeRecord_sum _ hb m

#print axioms block_transport

end FCP.BFSSFixed52ExchangeChunks.T036
