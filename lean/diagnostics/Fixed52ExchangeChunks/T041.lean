import diagnostics.Fixed52ExchangeChunks.B041
import diagnostics.Fixed52ExchangeChunks.B050

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.T041
open OAI.BFSSQuantum FCP.BFSSFixed52

private def treeLLLL_in : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3281994, 10)]
private def treeLLLL_out : List (ℕ × ℤ) := [(3281481, -10), (3281490, 4), (3281508, 6), (3281546, 4), (3281553, -44), (3281676, 6), (3281697, 12), (3281994, 10)]

private theorem treeLLLL_perm : treeLLLL_in.Perm treeLLLL_out := by
  exact (List.perm_middle (a := ((3281481, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3281994, 10)])).trans (List.Perm.cons (3281481, -10) ((List.perm_middle (a := ((3281490, 4) : ℕ × ℤ)) (l₁ := [(3281508, 6)]) (l₂ := [(3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3281994, 10)])).trans (List.Perm.cons (3281490, 4) ((List.perm_middle (a := ((3281508, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3281994, 10)])).trans (List.Perm.cons (3281508, 6) ((List.perm_middle (a := ((3281546, 4) : ℕ × ℤ)) (l₁ := [(3281676, 6), (3281697, 12)]) (l₂ := [(3281553, -44), (3281994, 10)])).trans (List.Perm.cons (3281546, 4) ((List.perm_middle (a := ((3281553, -44) : ℕ × ℤ)) (l₁ := [(3281676, 6), (3281697, 12)]) (l₂ := [(3281994, 10)])).trans (List.Perm.cons (3281553, -44) ((List.perm_middle (a := ((3281676, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3281697, 12), (3281994, 10)])).trans (List.Perm.cons (3281676, 6) ((List.perm_middle (a := ((3281697, 12) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3281994, 10)])).trans (List.Perm.cons (3281697, 12) ((List.perm_middle (a := ((3281994, 10) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3281994, 10) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLLR_in : List (ℕ × ℤ) := [(3283041, 6), (3283092, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8)]
private def treeLLLR_out : List (ℕ × ℤ) := [(3282001, 4), (3282057, 4), (3282066, -8), (3282084, 4), (3282196, 4), (3282210, -44), (3283041, 6), (3283092, 10)]

private theorem treeLLLR_perm : treeLLLR_in.Perm treeLLLR_out := by
  exact (List.perm_middle (a := ((3282001, 4) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10)]) (l₂ := [(3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8)])).trans (List.Perm.cons (3282001, 4) ((List.perm_middle (a := ((3282057, 4) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10), (3282210, -44), (3282196, 4)]) (l₂ := [(3282084, 4), (3282066, -8)])).trans (List.Perm.cons (3282057, 4) ((List.perm_middle (a := ((3282066, -8) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10), (3282210, -44), (3282196, 4), (3282084, 4)]) (l₂ := [])).trans (List.Perm.cons (3282066, -8) ((List.perm_middle (a := ((3282084, 4) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10), (3282210, -44), (3282196, 4)]) (l₂ := [])).trans (List.Perm.cons (3282084, 4) ((List.perm_middle (a := ((3282196, 4) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10), (3282210, -44)]) (l₂ := [])).trans (List.Perm.cons (3282196, 4) ((List.perm_middle (a := ((3282210, -44) : ℕ × ℤ)) (l₁ := [(3283041, 6), (3283092, 10)]) (l₂ := [])).trans (List.Perm.cons (3282210, -44) ((List.perm_middle (a := ((3283041, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3283092, 10)])).trans (List.Perm.cons (3283041, 6) ((List.perm_middle (a := ((3283092, 10) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3283092, 10) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLL_in : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6), (3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8)]
private def treeLLL_out : List (ℕ × ℤ) := [(3281481, -10), (3281490, 4), (3281508, 6), (3281546, 4), (3281553, -44), (3281676, 6), (3281697, 12), (3281994, 10), (3282001, 4), (3282057, 4), (3282066, -8), (3282084, 4), (3282196, 4), (3282210, -44), (3283041, 6), (3283092, 10)]

private theorem treeLLL_left : treeLLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3282001)) = treeLLLL_in := by
  decide +kernel

private theorem treeLLL_right : treeLLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3282001)) = treeLLLR_in := by
  decide +kernel

private theorem treeLLL_join : treeLLL_out = treeLLLL_out ++ treeLLLR_out := rfl

section
attribute [local irreducible] treeLLL_in treeLLL_out treeLLLL_in treeLLLL_out treeLLLR_in treeLLLR_out

private theorem treeLLL_perm : treeLLL_in.Perm treeLLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3282001)) treeLLL_in
  rw [treeLLL_left, treeLLL_right] at hp
  rw [treeLLL_join]
  exact hp.symm.trans (treeLLLL_perm.append treeLLLR_perm)

end

private def treeLLRL_in : List (ℕ × ℤ) := [(3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)]
private def treeLLRL_out : List (ℕ × ℤ) := [(3283106, 4), (3283209, 6), (3283218, 4), (3283236, -10), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)]

private theorem treeLLRL_perm : treeLLRL_in.Perm treeLLRL_out := by
  exact (List.perm_middle (a := ((3283106, 4) : ℕ × ℤ)) (l₁ := [(3283209, 6), (3283236, -10), (3283218, 4)]) (l₂ := [(3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3283106, 4) ((List.perm_middle (a := ((3283209, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3283236, -10), (3283218, 4), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3283209, 6) ((List.perm_middle (a := ((3283218, 4) : ℕ × ℤ)) (l₁ := [(3283236, -10)]) (l₂ := [(3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3283218, 4) ((List.perm_middle (a := ((3283236, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3283236, -10) ((List.perm_middle (a := ((3285578, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3285585, 13), (3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3285578, -26) ((List.perm_middle (a := ((3285585, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3285641, 13), (3285650, -26)])).trans (List.Perm.cons (3285585, 13) ((List.perm_middle (a := ((3285641, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3285650, -26)])).trans (List.Perm.cons (3285641, 13) ((List.perm_middle (a := ((3285650, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3285650, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLRR_in : List (ℕ × ℤ) := [(3285794, 52), (3285780, 13), (3285668, 13), (3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)]
private def treeLLRR_out : List (ℕ × ℤ) := [(3285668, 13), (3285780, 13), (3285794, 52), (3286089, -2), (3286098, 13), (3286116, -11), (3286154, 13), (3286161, -2)]

private theorem treeLLRR_perm : treeLLRR_in.Perm treeLLRR_out := by
  exact (List.perm_middle (a := ((3285668, 13) : ℕ × ℤ)) (l₁ := [(3285794, 52), (3285780, 13)]) (l₂ := [(3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3285668, 13) ((List.perm_middle (a := ((3285780, 13) : ℕ × ℤ)) (l₁ := [(3285794, 52)]) (l₂ := [(3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3285780, 13) ((List.perm_middle (a := ((3285794, 52) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3285794, 52) ((List.perm_middle (a := ((3286089, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3286089, -2) ((List.perm_middle (a := ((3286098, 13) : ℕ × ℤ)) (l₁ := [(3286116, -11)]) (l₂ := [(3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3286098, 13) ((List.perm_middle (a := ((3286116, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3286154, 13), (3286161, -2)])).trans (List.Perm.cons (3286116, -11) ((List.perm_middle (a := ((3286154, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3286161, -2)])).trans (List.Perm.cons (3286154, 13) ((List.perm_middle (a := ((3286161, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3286161, -2) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLR_in : List (ℕ × ℤ) := [(3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3285578, -26), (3285585, 13), (3285794, 52), (3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26), (3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)]
private def treeLLR_out : List (ℕ × ℤ) := [(3283106, 4), (3283209, 6), (3283218, 4), (3283236, -10), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26), (3285668, 13), (3285780, 13), (3285794, 52), (3286089, -2), (3286098, 13), (3286116, -11), (3286154, 13), (3286161, -2)]

private theorem treeLLR_left : treeLLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3285668)) = treeLLRL_in := by
  decide +kernel

private theorem treeLLR_right : treeLLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3285668)) = treeLLRR_in := by
  decide +kernel

private theorem treeLLR_join : treeLLR_out = treeLLRL_out ++ treeLLRR_out := rfl

section
attribute [local irreducible] treeLLR_in treeLLR_out treeLLRL_in treeLLRL_out treeLLRR_in treeLLRR_out

private theorem treeLLR_perm : treeLLR_in.Perm treeLLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3285668)) treeLLR_in
  rw [treeLLR_left, treeLLR_right] at hp
  rw [treeLLR_join]
  exact hp.symm.trans (treeLLRL_perm.append treeLLRR_perm)

end

private def treeLL_in : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6), (3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8), (3285578, -26), (3285585, 13), (3285794, 52), (3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26), (3286089, -2), (3286116, -11), (3286098, 13), (3286154, 13), (3286161, -2)]
private def treeLL_out : List (ℕ × ℤ) := [(3281481, -10), (3281490, 4), (3281508, 6), (3281546, 4), (3281553, -44), (3281676, 6), (3281697, 12), (3281994, 10), (3282001, 4), (3282057, 4), (3282066, -8), (3282084, 4), (3282196, 4), (3282210, -44), (3283041, 6), (3283092, 10), (3283106, 4), (3283209, 6), (3283218, 4), (3283236, -10), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26), (3285668, 13), (3285780, 13), (3285794, 52), (3286089, -2), (3286098, 13), (3286116, -11), (3286154, 13), (3286161, -2)]

private theorem treeLL_left : treeLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3283106)) = treeLLL_in := by
  decide +kernel

private theorem treeLL_right : treeLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3283106)) = treeLLR_in := by
  decide +kernel

private theorem treeLL_join : treeLL_out = treeLLL_out ++ treeLLR_out := rfl

section
attribute [local irreducible] treeLL_in treeLL_out treeLLL_in treeLLL_out treeLLR_in treeLLR_out

private theorem treeLL_perm : treeLL_in.Perm treeLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3283106)) treeLL_in
  rw [treeLL_left, treeLL_right] at hp
  rw [treeLL_join]
  exact hp.symm.trans (treeLLL_perm.append treeLLR_perm)

end

private def treeLRLL_in : List (ℕ × ℤ) := [(3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286284, -11), (3286305, 4)]
private def treeLRLL_out : List (ℕ × ℤ) := [(3286284, -11), (3286305, 4), (3287124, -5), (3287138, 13), (3287180, -5), (3287201, -11), (3287306, 13), (3287313, -11)]

private theorem treeLRLL_perm : treeLRLL_in.Perm treeLRLL_out := by
  exact (List.perm_middle (a := ((3286284, -11) : ℕ × ℤ)) (l₁ := [(3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11)]) (l₂ := [(3286305, 4)])).trans (List.Perm.cons (3286284, -11) ((List.perm_middle (a := ((3286305, 4) : ℕ × ℤ)) (l₁ := [(3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11)]) (l₂ := [])).trans (List.Perm.cons (3286305, 4) ((List.perm_middle (a := ((3287124, -5) : ℕ × ℤ)) (l₁ := [(3287138, 13)]) (l₂ := [(3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11)])).trans (List.Perm.cons (3287124, -5) ((List.perm_middle (a := ((3287138, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11)])).trans (List.Perm.cons (3287138, 13) ((List.perm_middle (a := ((3287180, -5) : ℕ × ℤ)) (l₁ := [(3287306, 13), (3287313, -11)]) (l₂ := [(3287201, -11)])).trans (List.Perm.cons (3287180, -5) ((List.perm_middle (a := ((3287201, -11) : ℕ × ℤ)) (l₁ := [(3287306, 13), (3287313, -11)]) (l₂ := [])).trans (List.Perm.cons (3287201, -11) ((List.perm_middle (a := ((3287306, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3287313, -11)])).trans (List.Perm.cons (3287306, 13) ((List.perm_middle (a := ((3287313, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3287313, -11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRLR_in : List (ℕ × ℤ) := [(3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13)]
private def treeLRLR_out : List (ℕ × ℤ) := [(3293844, -26), (3293858, -26), (3293970, -26), (3293988, 26), (3294292, 13), (3294306, 13), (3294348, 13), (3294369, 13)]

private theorem treeLRLR_perm : treeLRLR_in.Perm treeLRLR_out := by
  exact (List.perm_middle (a := ((3293844, -26) : ℕ × ℤ)) (l₁ := [(3293988, 26), (3293970, -26), (3293858, -26)]) (l₂ := [(3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3293844, -26) ((List.perm_middle (a := ((3293858, -26) : ℕ × ℤ)) (l₁ := [(3293988, 26), (3293970, -26)]) (l₂ := [(3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3293858, -26) ((List.perm_middle (a := ((3293970, -26) : ℕ × ℤ)) (l₁ := [(3293988, 26)]) (l₂ := [(3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3293970, -26) ((List.perm_middle (a := ((3293988, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3293988, 26) ((List.perm_middle (a := ((3294292, 13) : ℕ × ℤ)) (l₁ := [(3294306, 13)]) (l₂ := [(3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3294292, 13) ((List.perm_middle (a := ((3294306, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3294348, 13), (3294369, 13)])).trans (List.Perm.cons (3294306, 13) ((List.perm_middle (a := ((3294348, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3294369, 13)])).trans (List.Perm.cons (3294348, 13) ((List.perm_middle (a := ((3294369, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3294369, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRL_in : List (ℕ × ℤ) := [(3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3294306, 13), (3294292, 13), (3294348, 13), (3294369, 13), (3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286284, -11), (3286305, 4)]
private def treeLRL_out : List (ℕ × ℤ) := [(3286284, -11), (3286305, 4), (3287124, -5), (3287138, 13), (3287180, -5), (3287201, -11), (3287306, 13), (3287313, -11), (3293844, -26), (3293858, -26), (3293970, -26), (3293988, 26), (3294292, 13), (3294306, 13), (3294348, 13), (3294369, 13)]

private theorem treeLRL_left : treeLRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3293844)) = treeLRLL_in := by
  decide +kernel

private theorem treeLRL_right : treeLRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3293844)) = treeLRLR_in := by
  decide +kernel

private theorem treeLRL_join : treeLRL_out = treeLRLL_out ++ treeLRLR_out := rfl

section
attribute [local irreducible] treeLRL_in treeLRL_out treeLRLL_in treeLRLL_out treeLRLR_in treeLRLR_out

private theorem treeLRL_perm : treeLRL_in.Perm treeLRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3293844)) treeLRL_in
  rw [treeLRL_left, treeLRL_right] at hp
  rw [treeLRL_join]
  exact hp.symm.trans (treeLRLL_perm.append treeLRLR_perm)

end

private def treeLRRL_in : List (ℕ × ℤ) := [(3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295370, -2), (3295377, -2), (3294474, 13), (3294481, 13)]
private def treeLRRL_out : List (ℕ × ℤ) := [(3294474, 13), (3294481, 13), (3295305, -6), (3295314, -2), (3295332, 8), (3295370, -2), (3295377, -2), (3295500, 8)]

private theorem treeLRRL_perm : treeLRRL_in.Perm treeLRRL_out := by
  exact (List.perm_middle (a := ((3294474, 13) : ℕ × ℤ)) (l₁ := [(3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295370, -2), (3295377, -2)]) (l₂ := [(3294481, 13)])).trans (List.Perm.cons (3294474, 13) ((List.perm_middle (a := ((3294481, 13) : ℕ × ℤ)) (l₁ := [(3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295370, -2), (3295377, -2)]) (l₂ := [])).trans (List.Perm.cons (3294481, 13) ((List.perm_middle (a := ((3295305, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3295332, 8), (3295314, -2), (3295500, 8), (3295370, -2), (3295377, -2)])).trans (List.Perm.cons (3295305, -6) ((List.perm_middle (a := ((3295314, -2) : ℕ × ℤ)) (l₁ := [(3295332, 8)]) (l₂ := [(3295500, 8), (3295370, -2), (3295377, -2)])).trans (List.Perm.cons (3295314, -2) ((List.perm_middle (a := ((3295332, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3295500, 8), (3295370, -2), (3295377, -2)])).trans (List.Perm.cons (3295332, 8) ((List.perm_middle (a := ((3295370, -2) : ℕ × ℤ)) (l₁ := [(3295500, 8)]) (l₂ := [(3295377, -2)])).trans (List.Perm.cons (3295370, -2) ((List.perm_middle (a := ((3295377, -2) : ℕ × ℤ)) (l₁ := [(3295500, 8)]) (l₂ := [])).trans (List.Perm.cons (3295377, -2) ((List.perm_middle (a := ((3295500, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3295500, 8) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRRRL_in : List (ℕ × ℤ) := [(3295521, 8), (3308400, 15), (3307248, -39), (3307416, -39)]
private def treeLRRRL_out : List (ℕ × ℤ) := [(3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15)]

private theorem treeLRRRL_perm : treeLRRRL_in.Perm treeLRRRL_out := by
  exact (List.perm_middle (a := ((3295521, 8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3308400, 15), (3307248, -39), (3307416, -39)])).trans (List.Perm.cons (3295521, 8) ((List.perm_middle (a := ((3307248, -39) : ℕ × ℤ)) (l₁ := [(3308400, 15)]) (l₂ := [(3307416, -39)])).trans (List.Perm.cons (3307248, -39) ((List.perm_middle (a := ((3307416, -39) : ℕ × ℤ)) (l₁ := [(3308400, 15)]) (l₂ := [])).trans (List.Perm.cons (3307416, -39) ((List.perm_middle (a := ((3308400, 15) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3308400, 15) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))

private def treeLRRRR_in : List (ℕ × ℤ) := [(3308456, 15), (3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)]
private def treeLRRRR_out : List (ℕ × ℤ) := [(3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48)]

private theorem treeLRRRR_perm : treeLRRRR_in.Perm treeLRRRR_out := by
  exact (List.perm_middle (a := ((3308456, 15) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)])).trans (List.Perm.cons (3308456, 15) ((List.perm_middle (a := ((3308760, -18) : ℕ × ℤ)) (l₁ := [(3308904, -6)]) (l₂ := [(3308976, 24), (3310211, 48)])).trans (List.Perm.cons (3308760, -18) ((List.perm_middle (a := ((3308904, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3308976, 24), (3310211, 48)])).trans (List.Perm.cons (3308904, -6) ((List.perm_middle (a := ((3308976, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3310211, 48)])).trans (List.Perm.cons (3308976, 24) ((List.perm_middle (a := ((3310211, 48) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3310211, 48) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLRRR_in : List (ℕ × ℤ) := [(3295521, 8), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)]
private def treeLRRR_out : List (ℕ × ℤ) := [(3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15), (3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48)]

private theorem treeLRRR_left : treeLRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3308456)) = treeLRRRL_in := by
  decide +kernel

private theorem treeLRRR_right : treeLRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3308456)) = treeLRRRR_in := by
  decide +kernel

private theorem treeLRRR_join : treeLRRR_out = treeLRRRL_out ++ treeLRRRR_out := rfl

section
attribute [local irreducible] treeLRRR_in treeLRRR_out treeLRRRL_in treeLRRRL_out treeLRRRR_in treeLRRRR_out

private theorem treeLRRR_perm : treeLRRR_in.Perm treeLRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3308456)) treeLRRR_in
  rw [treeLRRR_left, treeLRRR_right] at hp
  rw [treeLRRR_join]
  exact hp.symm.trans (treeLRRRL_perm.append treeLRRRR_perm)

end

private def treeLRR_in : List (ℕ × ℤ) := [(3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295521, 8), (3295370, -2), (3295377, -2), (3294474, 13), (3294481, 13), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)]
private def treeLRR_out : List (ℕ × ℤ) := [(3294474, 13), (3294481, 13), (3295305, -6), (3295314, -2), (3295332, 8), (3295370, -2), (3295377, -2), (3295500, 8), (3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15), (3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48)]

private theorem treeLRR_left : treeLRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3295521)) = treeLRRL_in := by
  decide +kernel

private theorem treeLRR_right : treeLRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3295521)) = treeLRRR_in := by
  decide +kernel

private theorem treeLRR_join : treeLRR_out = treeLRRL_out ++ treeLRRR_out := rfl

section
attribute [local irreducible] treeLRR_in treeLRR_out treeLRRL_in treeLRRL_out treeLRRR_in treeLRRR_out

private theorem treeLRR_perm : treeLRR_in.Perm treeLRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3295521)) treeLRR_in
  rw [treeLRR_left, treeLRR_right] at hp
  rw [treeLRR_join]
  exact hp.symm.trans (treeLRRL_perm.append treeLRRR_perm)

end

private def treeLR_in : List (ℕ × ℤ) := [(3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295521, 8), (3295370, -2), (3295377, -2), (3294306, 13), (3294292, 13), (3294474, 13), (3294481, 13), (3294348, 13), (3294369, 13), (3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286284, -11), (3286305, 4), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)]
private def treeLR_out : List (ℕ × ℤ) := [(3286284, -11), (3286305, 4), (3287124, -5), (3287138, 13), (3287180, -5), (3287201, -11), (3287306, 13), (3287313, -11), (3293844, -26), (3293858, -26), (3293970, -26), (3293988, 26), (3294292, 13), (3294306, 13), (3294348, 13), (3294369, 13), (3294474, 13), (3294481, 13), (3295305, -6), (3295314, -2), (3295332, 8), (3295370, -2), (3295377, -2), (3295500, 8), (3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15), (3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48)]

private theorem treeLR_left : treeLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3294474)) = treeLRL_in := by
  decide +kernel

private theorem treeLR_right : treeLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3294474)) = treeLRR_in := by
  decide +kernel

private theorem treeLR_join : treeLR_out = treeLRL_out ++ treeLRR_out := rfl

section
attribute [local irreducible] treeLR_in treeLR_out treeLRL_in treeLRL_out treeLRR_in treeLRR_out

private theorem treeLR_perm : treeLR_in.Perm treeLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3294474)) treeLR_in
  rw [treeLR_left, treeLR_right] at hp
  rw [treeLR_join]
  exact hp.symm.trans (treeLRL_perm.append treeLRR_perm)

end

private def treeL_in : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6), (3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8), (3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295521, 8), (3295370, -2), (3295377, -2), (3294306, 13), (3294292, 13), (3294474, 13), (3294481, 13), (3294348, 13), (3294369, 13), (3285578, -26), (3285585, 13), (3285794, 52), (3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26), (3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286089, -2), (3286116, -11), (3286098, 13), (3286284, -11), (3286305, 4), (3286154, 13), (3286161, -2), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310211, 48)]
private def treeL_out : List (ℕ × ℤ) := [(3281481, -10), (3281490, 4), (3281508, 6), (3281546, 4), (3281553, -44), (3281676, 6), (3281697, 12), (3281994, 10), (3282001, 4), (3282057, 4), (3282066, -8), (3282084, 4), (3282196, 4), (3282210, -44), (3283041, 6), (3283092, 10), (3283106, 4), (3283209, 6), (3283218, 4), (3283236, -10), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26), (3285668, 13), (3285780, 13), (3285794, 52), (3286089, -2), (3286098, 13), (3286116, -11), (3286154, 13), (3286161, -2), (3286284, -11), (3286305, 4), (3287124, -5), (3287138, 13), (3287180, -5), (3287201, -11), (3287306, 13), (3287313, -11), (3293844, -26), (3293858, -26), (3293970, -26), (3293988, 26), (3294292, 13), (3294306, 13), (3294348, 13), (3294369, 13), (3294474, 13), (3294481, 13), (3295305, -6), (3295314, -2), (3295332, 8), (3295370, -2), (3295377, -2), (3295500, 8), (3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15), (3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48)]

private theorem treeL_left : treeL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3286284)) = treeLL_in := by
  decide +kernel

private theorem treeL_right : treeL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3286284)) = treeLR_in := by
  decide +kernel

private theorem treeL_join : treeL_out = treeLL_out ++ treeLR_out := rfl

section
attribute [local irreducible] treeL_in treeL_out treeLL_in treeLL_out treeLR_in treeLR_out

private theorem treeL_perm : treeL_in.Perm treeL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3286284)) treeL_in
  rw [treeL_left, treeL_right] at hp
  rw [treeL_join]
  exact hp.symm.trans (treeLL_perm.append treeLR_perm)

end

private def treeRLLL_in : List (ℕ × ℤ) := [(3310341, -6), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3323724, -11), (3323594, -13), (3323601, 11)]
private def treeRLLL_out : List (ℕ × ℤ) := [(3310341, -6), (3310659, 6), (3310854, 48), (3311685, -6), (3311750, 6), (3323594, -13), (3323601, 11), (3323724, -11)]

private theorem treeRLLL_perm : treeRLLL_in.Perm treeRLLL_out := by
  exact (List.perm_middle (a := ((3310341, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3323724, -11), (3323594, -13), (3323601, 11)])).trans (List.Perm.cons (3310341, -6) ((List.perm_middle (a := ((3310659, 6) : ℕ × ℤ)) (l₁ := [(3311685, -6), (3311750, 6)]) (l₂ := [(3310854, 48), (3323724, -11), (3323594, -13), (3323601, 11)])).trans (List.Perm.cons (3310659, 6) ((List.perm_middle (a := ((3310854, 48) : ℕ × ℤ)) (l₁ := [(3311685, -6), (3311750, 6)]) (l₂ := [(3323724, -11), (3323594, -13), (3323601, 11)])).trans (List.Perm.cons (3310854, 48) ((List.perm_middle (a := ((3311685, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3311750, 6), (3323724, -11), (3323594, -13), (3323601, 11)])).trans (List.Perm.cons (3311685, -6) ((List.perm_middle (a := ((3311750, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3323724, -11), (3323594, -13), (3323601, 11)])).trans (List.Perm.cons (3311750, 6) ((List.perm_middle (a := ((3323594, -13) : ℕ × ℤ)) (l₁ := [(3323724, -11)]) (l₂ := [(3323601, 11)])).trans (List.Perm.cons (3323594, -13) ((List.perm_middle (a := ((3323601, 11) : ℕ × ℤ)) (l₁ := [(3323724, -11)]) (l₂ := [])).trans (List.Perm.cons (3323601, 11) ((List.perm_middle (a := ((3323724, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3323724, -11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLLR_in : List (ℕ × ℤ) := [(3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3323745, 4), (3323810, -52), (3323796, -13)]
private def treeRLLR_out : List (ℕ × ℤ) := [(3323745, 4), (3323796, -13), (3323810, -52), (3324620, -5), (3324641, -11), (3324746, -13), (3324753, 2), (3324809, 13)]

private theorem treeRLLR_perm : treeRLLR_in.Perm treeRLLR_out := by
  exact (List.perm_middle (a := ((3323745, 4) : ℕ × ℤ)) (l₁ := [(3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13)]) (l₂ := [(3323810, -52), (3323796, -13)])).trans (List.Perm.cons (3323745, 4) ((List.perm_middle (a := ((3323796, -13) : ℕ × ℤ)) (l₁ := [(3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3323810, -52)]) (l₂ := [])).trans (List.Perm.cons (3323796, -13) ((List.perm_middle (a := ((3323810, -52) : ℕ × ℤ)) (l₁ := [(3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13)]) (l₂ := [])).trans (List.Perm.cons (3323810, -52) ((List.perm_middle (a := ((3324620, -5) : ℕ × ℤ)) (l₁ := [(3324746, -13), (3324753, 2)]) (l₂ := [(3324641, -11), (3324809, 13)])).trans (List.Perm.cons (3324620, -5) ((List.perm_middle (a := ((3324641, -11) : ℕ × ℤ)) (l₁ := [(3324746, -13), (3324753, 2)]) (l₂ := [(3324809, 13)])).trans (List.Perm.cons (3324641, -11) ((List.perm_middle (a := ((3324746, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3324753, 2), (3324809, 13)])).trans (List.Perm.cons (3324746, -13) ((List.perm_middle (a := ((3324753, 2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3324809, 13)])).trans (List.Perm.cons (3324753, 2) ((List.perm_middle (a := ((3324809, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3324809, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLL_in : List (ℕ × ℤ) := [(3310341, -6), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3323724, -11), (3323745, 4), (3323594, -13), (3323601, 11), (3323810, -52), (3323796, -13)]
private def treeRLL_out : List (ℕ × ℤ) := [(3310341, -6), (3310659, 6), (3310854, 48), (3311685, -6), (3311750, 6), (3323594, -13), (3323601, 11), (3323724, -11), (3323745, 4), (3323796, -13), (3323810, -52), (3324620, -5), (3324641, -11), (3324746, -13), (3324753, 2), (3324809, 13)]

private theorem treeRLL_left : treeRLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3323745)) = treeRLLL_in := by
  decide +kernel

private theorem treeRLL_right : treeRLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3323745)) = treeRLLR_in := by
  decide +kernel

private theorem treeRLL_join : treeRLL_out = treeRLLL_out ++ treeRLLR_out := rfl

section
attribute [local irreducible] treeRLL_in treeRLL_out treeRLLL_in treeRLLL_out treeRLLR_in treeRLLR_out

private theorem treeRLL_perm : treeRLL_in.Perm treeRLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3323745)) treeRLL_in
  rw [treeRLL_left, treeRLL_right] at hp
  rw [treeRLL_join]
  exact hp.symm.trans (treeRLLL_perm.append treeRLLR_perm)

end

private def treeRLRL_in : List (ℕ × ℤ) := [(3324836, 13), (3324818, -26), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26)]
private def treeRLRL_out : List (ℕ × ℤ) := [(3324818, -26), (3324836, 13), (3325140, 5), (3325154, -13), (3325257, -2), (3325266, 13), (3325284, -11), (3325322, 26)]

private theorem treeRLRL_perm : treeRLRL_in.Perm treeRLRL_out := by
  exact (List.perm_middle (a := ((3324818, -26) : ℕ × ℤ)) (l₁ := [(3324836, 13)]) (l₂ := [(3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26)])).trans (List.Perm.cons (3324818, -26) ((List.perm_middle (a := ((3324836, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26)])).trans (List.Perm.cons (3324836, 13) ((List.perm_middle (a := ((3325140, 5) : ℕ × ℤ)) (l₁ := [(3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13)]) (l₂ := [(3325322, 26)])).trans (List.Perm.cons (3325140, 5) ((List.perm_middle (a := ((3325154, -13) : ℕ × ℤ)) (l₁ := [(3325257, -2), (3325284, -11), (3325266, 13)]) (l₂ := [(3325322, 26)])).trans (List.Perm.cons (3325154, -13) ((List.perm_middle (a := ((3325257, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3325284, -11), (3325266, 13), (3325322, 26)])).trans (List.Perm.cons (3325257, -2) ((List.perm_middle (a := ((3325266, 13) : ℕ × ℤ)) (l₁ := [(3325284, -11)]) (l₂ := [(3325322, 26)])).trans (List.Perm.cons (3325266, 13) ((List.perm_middle (a := ((3325284, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3325322, 26)])).trans (List.Perm.cons (3325284, -11) ((List.perm_middle (a := ((3325322, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3325322, 26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLRR_in : List (ℕ × ℤ) := [(3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3325329, -13)]
private def treeRLRR_out : List (ℕ × ℤ) := [(3325329, -13), (3331788, 13), (3331809, 13), (3331914, -13), (3331921, -13), (3331977, -26), (3331986, 52), (3332004, -26)]

private theorem treeRLRR_perm : treeRLRR_in.Perm treeRLRR_out := by
  exact (List.perm_middle (a := ((3325329, -13) : ℕ × ℤ)) (l₁ := [(3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52)]) (l₂ := [])).trans (List.Perm.cons (3325329, -13) ((List.perm_middle (a := ((3331788, 13) : ℕ × ℤ)) (l₁ := [(3331914, -13), (3331921, -13)]) (l₂ := [(3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52)])).trans (List.Perm.cons (3331788, 13) ((List.perm_middle (a := ((3331809, 13) : ℕ × ℤ)) (l₁ := [(3331914, -13), (3331921, -13)]) (l₂ := [(3331977, -26), (3332004, -26), (3331986, 52)])).trans (List.Perm.cons (3331809, 13) ((List.perm_middle (a := ((3331914, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3331921, -13), (3331977, -26), (3332004, -26), (3331986, 52)])).trans (List.Perm.cons (3331914, -13) ((List.perm_middle (a := ((3331921, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3331977, -26), (3332004, -26), (3331986, 52)])).trans (List.Perm.cons (3331921, -13) ((List.perm_middle (a := ((3331977, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3332004, -26), (3331986, 52)])).trans (List.Perm.cons (3331977, -26) ((List.perm_middle (a := ((3331986, 52) : ℕ × ℤ)) (l₁ := [(3332004, -26)]) (l₂ := [])).trans (List.Perm.cons (3331986, 52) ((List.perm_middle (a := ((3332004, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3332004, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLR_in : List (ℕ × ℤ) := [(3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3324836, 13), (3324818, -26), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26), (3325329, -13)]
private def treeRLR_out : List (ℕ × ℤ) := [(3324818, -26), (3324836, 13), (3325140, 5), (3325154, -13), (3325257, -2), (3325266, 13), (3325284, -11), (3325322, 26), (3325329, -13), (3331788, 13), (3331809, 13), (3331914, -13), (3331921, -13), (3331977, -26), (3331986, 52), (3332004, -26)]

private theorem treeRLR_left : treeRLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3325329)) = treeRLRL_in := by
  decide +kernel

private theorem treeRLR_right : treeRLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3325329)) = treeRLRR_in := by
  decide +kernel

private theorem treeRLR_join : treeRLR_out = treeRLRL_out ++ treeRLRR_out := rfl

section
attribute [local irreducible] treeRLR_in treeRLR_out treeRLRL_in treeRLRL_out treeRLRR_in treeRLRR_out

private theorem treeRLR_perm : treeRLR_in.Perm treeRLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3325329)) treeRLR_in
  rw [treeRLR_left, treeRLR_right] at hp
  rw [treeRLR_join]
  exact hp.symm.trans (treeRLRL_perm.append treeRLRR_perm)

end

private def treeRL_in : List (ℕ × ℤ) := [(3310341, -6), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3324836, 13), (3324818, -26), (3323724, -11), (3323745, 4), (3323594, -13), (3323601, 11), (3323810, -52), (3323796, -13), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26), (3325329, -13)]
private def treeRL_out : List (ℕ × ℤ) := [(3310341, -6), (3310659, 6), (3310854, 48), (3311685, -6), (3311750, 6), (3323594, -13), (3323601, 11), (3323724, -11), (3323745, 4), (3323796, -13), (3323810, -52), (3324620, -5), (3324641, -11), (3324746, -13), (3324753, 2), (3324809, 13), (3324818, -26), (3324836, 13), (3325140, 5), (3325154, -13), (3325257, -2), (3325266, 13), (3325284, -11), (3325322, 26), (3325329, -13), (3331788, 13), (3331809, 13), (3331914, -13), (3331921, -13), (3331977, -26), (3331986, 52), (3332004, -26)]

private theorem treeRL_left : treeRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3324818)) = treeRLL_in := by
  decide +kernel

private theorem treeRL_right : treeRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3324818)) = treeRLR_in := by
  decide +kernel

private theorem treeRL_join : treeRL_out = treeRLL_out ++ treeRLR_out := rfl

section
attribute [local irreducible] treeRL_in treeRL_out treeRLL_in treeRLL_out treeRLR_in treeRLR_out

private theorem treeRL_perm : treeRL_in.Perm treeRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3324818)) treeRL_in
  rw [treeRL_left, treeRL_right] at hp
  rw [treeRL_join]
  exact hp.symm.trans (treeRLL_perm.append treeRLR_perm)

end

private def treeRRLL_in : List (ℕ × ℤ) := [(3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3333321, -2), (3333330, 4)]
private def treeRRLL_out : List (ℕ × ℤ) := [(3332810, 11), (3332817, 11), (3332940, -5), (3332961, -5), (3333012, -13), (3333026, -13), (3333321, -2), (3333330, 4)]

private theorem treeRRLL_perm : treeRRLL_in.Perm treeRRLL_out := by
  exact (List.perm_middle (a := ((3332810, 11) : ℕ × ℤ)) (l₁ := [(3332940, -5), (3332961, -5)]) (l₂ := [(3332817, 11), (3333026, -13), (3333012, -13), (3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3332810, 11) ((List.perm_middle (a := ((3332817, 11) : ℕ × ℤ)) (l₁ := [(3332940, -5), (3332961, -5)]) (l₂ := [(3333026, -13), (3333012, -13), (3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3332817, 11) ((List.perm_middle (a := ((3332940, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3332961, -5), (3333026, -13), (3333012, -13), (3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3332940, -5) ((List.perm_middle (a := ((3332961, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3333026, -13), (3333012, -13), (3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3332961, -5) ((List.perm_middle (a := ((3333012, -13) : ℕ × ℤ)) (l₁ := [(3333026, -13)]) (l₂ := [(3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3333012, -13) ((List.perm_middle (a := ((3333026, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3333321, -2), (3333330, 4)])).trans (List.Perm.cons (3333026, -13) ((List.perm_middle (a := ((3333321, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3333330, 4)])).trans (List.Perm.cons (3333321, -2) ((List.perm_middle (a := ((3333330, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3333330, 4) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRLR_in : List (ℕ × ℤ) := [(3333474, 11), (3333460, 11), (3333348, -2), (3333516, 13), (3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)]
private def treeRRLR_out : List (ℕ × ℤ) := [(3333348, -2), (3333460, 11), (3333474, 11), (3333516, 13), (3333537, 13), (3335892, -13), (3335906, 26), (3336009, 13)]

private theorem treeRRLR_perm : treeRRLR_in.Perm treeRRLR_out := by
  exact (List.perm_middle (a := ((3333348, -2) : ℕ × ℤ)) (l₁ := [(3333474, 11), (3333460, 11)]) (l₂ := [(3333516, 13), (3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)])).trans (List.Perm.cons (3333348, -2) ((List.perm_middle (a := ((3333460, 11) : ℕ × ℤ)) (l₁ := [(3333474, 11)]) (l₂ := [(3333516, 13), (3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)])).trans (List.Perm.cons (3333460, 11) ((List.perm_middle (a := ((3333474, 11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3333516, 13), (3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)])).trans (List.Perm.cons (3333474, 11) ((List.perm_middle (a := ((3333516, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)])).trans (List.Perm.cons (3333516, 13) ((List.perm_middle (a := ((3333537, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3336009, 13), (3335906, 26), (3335892, -13)])).trans (List.Perm.cons (3333537, 13) ((List.perm_middle (a := ((3335892, -13) : ℕ × ℤ)) (l₁ := [(3336009, 13), (3335906, 26)]) (l₂ := [])).trans (List.Perm.cons (3335892, -13) ((List.perm_middle (a := ((3335906, 26) : ℕ × ℤ)) (l₁ := [(3336009, 13)]) (l₂ := [])).trans (List.Perm.cons (3335906, 26) ((List.perm_middle (a := ((3336009, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3336009, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRL_in : List (ℕ × ℤ) := [(3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3333474, 11), (3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4), (3333516, 13), (3333537, 13), (3336009, 13), (3335906, 26), (3335892, -13)]
private def treeRRL_out : List (ℕ × ℤ) := [(3332810, 11), (3332817, 11), (3332940, -5), (3332961, -5), (3333012, -13), (3333026, -13), (3333321, -2), (3333330, 4), (3333348, -2), (3333460, 11), (3333474, 11), (3333516, 13), (3333537, 13), (3335892, -13), (3335906, 26), (3336009, 13)]

private theorem treeRRL_left : treeRRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3333348)) = treeRRLL_in := by
  decide +kernel

private theorem treeRRL_right : treeRRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3333348)) = treeRRLR_in := by
  decide +kernel

private theorem treeRRL_join : treeRRL_out = treeRRLL_out ++ treeRRLR_out := rfl

section
attribute [local irreducible] treeRRL_in treeRRL_out treeRRLL_in treeRRLL_out treeRRLR_in treeRRLR_out

private theorem treeRRL_perm : treeRRL_in.Perm treeRRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3333348)) treeRRL_in
  rw [treeRRL_left, treeRRL_right] at hp
  rw [treeRRL_join]
  exact hp.symm.trans (treeRRLL_perm.append treeRRLR_perm)

end

private def treeRRRL_in : List (ℕ × ℤ) := [(3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3336036, 13), (3336018, -26), (3336074, -52), (3336081, -13)]
private def treeRRRL_out : List (ℕ × ℤ) := [(3336018, -26), (3336036, 13), (3336074, -52), (3336081, -13), (3336905, -11), (3336914, 13), (3336932, -2), (3337044, 2)]

private theorem treeRRRL_perm : treeRRRL_in.Perm treeRRRL_out := by
  exact (List.perm_middle (a := ((3336018, -26) : ℕ × ℤ)) (l₁ := [(3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3336036, 13)]) (l₂ := [(3336074, -52), (3336081, -13)])).trans (List.Perm.cons (3336018, -26) ((List.perm_middle (a := ((3336036, 13) : ℕ × ℤ)) (l₁ := [(3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13)]) (l₂ := [(3336074, -52), (3336081, -13)])).trans (List.Perm.cons (3336036, 13) ((List.perm_middle (a := ((3336074, -52) : ℕ × ℤ)) (l₁ := [(3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13)]) (l₂ := [(3336081, -13)])).trans (List.Perm.cons (3336074, -52) ((List.perm_middle (a := ((3336081, -13) : ℕ × ℤ)) (l₁ := [(3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13)]) (l₂ := [])).trans (List.Perm.cons (3336081, -13) ((List.perm_middle (a := ((3336905, -11) : ℕ × ℤ)) (l₁ := [(3337044, 2)]) (l₂ := [(3336932, -2), (3336914, 13)])).trans (List.Perm.cons (3336905, -11) ((List.perm_middle (a := ((3336914, 13) : ℕ × ℤ)) (l₁ := [(3337044, 2), (3336932, -2)]) (l₂ := [])).trans (List.Perm.cons (3336914, 13) ((List.perm_middle (a := ((3336932, -2) : ℕ × ℤ)) (l₁ := [(3337044, 2)]) (l₂ := [])).trans (List.Perm.cons (3336932, -2) ((List.perm_middle (a := ((3337044, 2) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3337044, 2) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRRRL_in : List (ℕ × ℤ) := [(3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13)]
private def treeRRRRL_out : List (ℕ × ℤ) := [(3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13)]

private theorem treeRRRRL_perm : treeRRRRL_in.Perm treeRRRRL_out := by
  exact (List.perm_middle (a := ((3337058, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3337100, 4), (3337121, -11), (3337418, -13)])).trans (List.Perm.cons (3337058, -13) ((List.perm_middle (a := ((3337100, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3337121, -11), (3337418, -13)])).trans (List.Perm.cons (3337100, 4) ((List.perm_middle (a := ((3337121, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3337418, -13)])).trans (List.Perm.cons (3337121, -11) ((List.perm_middle (a := ((3337418, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3337418, -13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))

private def treeRRRRR_in : List (ℕ × ℤ) := [(3337548, -11), (3337569, -5), (3337425, 5), (3337634, -13), (3337620, 11)]
private def treeRRRRR_out : List (ℕ × ℤ) := [(3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem treeRRRRR_perm : treeRRRRR_in.Perm treeRRRRR_out := by
  exact (List.perm_middle (a := ((3337425, 5) : ℕ × ℤ)) (l₁ := [(3337548, -11), (3337569, -5)]) (l₂ := [(3337634, -13), (3337620, 11)])).trans (List.Perm.cons (3337425, 5) ((List.perm_middle (a := ((3337548, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3337569, -5), (3337634, -13), (3337620, 11)])).trans (List.Perm.cons (3337548, -11) ((List.perm_middle (a := ((3337569, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(3337634, -13), (3337620, 11)])).trans (List.Perm.cons (3337569, -5) ((List.perm_middle (a := ((3337620, 11) : ℕ × ℤ)) (l₁ := [(3337634, -13)]) (l₂ := [])).trans (List.Perm.cons (3337620, 11) ((List.perm_middle (a := ((3337634, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (3337634, -13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRRRR_in : List (ℕ × ℤ) := [(3337058, -13), (3337100, 4), (3337121, -11), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]
private def treeRRRR_out : List (ℕ × ℤ) := [(3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13), (3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem treeRRRR_left : treeRRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3337425)) = treeRRRRL_in := by
  decide +kernel

private theorem treeRRRR_right : treeRRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3337425)) = treeRRRRR_in := by
  decide +kernel

private theorem treeRRRR_join : treeRRRR_out = treeRRRRL_out ++ treeRRRRR_out := rfl

section
attribute [local irreducible] treeRRRR_in treeRRRR_out treeRRRRL_in treeRRRRL_out treeRRRRR_in treeRRRRR_out

private theorem treeRRRR_perm : treeRRRR_in.Perm treeRRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3337425)) treeRRRR_in
  rw [treeRRRR_left, treeRRRR_right] at hp
  rw [treeRRRR_join]
  exact hp.symm.trans (treeRRRRL_perm.append treeRRRRR_perm)

end

private def treeRRR_in : List (ℕ × ℤ) := [(3337058, -13), (3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4), (3337121, -11), (3336036, 13), (3336018, -26), (3336074, -52), (3336081, -13), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]
private def treeRRR_out : List (ℕ × ℤ) := [(3336018, -26), (3336036, 13), (3336074, -52), (3336081, -13), (3336905, -11), (3336914, 13), (3336932, -2), (3337044, 2), (3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13), (3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem treeRRR_left : treeRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3337058)) = treeRRRL_in := by
  decide +kernel

private theorem treeRRR_right : treeRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3337058)) = treeRRRR_in := by
  decide +kernel

private theorem treeRRR_join : treeRRR_out = treeRRRL_out ++ treeRRRR_out := rfl

section
attribute [local irreducible] treeRRR_in treeRRR_out treeRRRL_in treeRRRL_out treeRRRR_in treeRRRR_out

private theorem treeRRR_perm : treeRRR_in.Perm treeRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3337058)) treeRRR_in
  rw [treeRRR_left, treeRRR_right] at hp
  rw [treeRRR_join]
  exact hp.symm.trans (treeRRRL_perm.append treeRRRR_perm)

end

private def treeRR_in : List (ℕ × ℤ) := [(3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3333474, 11), (3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4), (3333516, 13), (3333537, 13), (3337058, -13), (3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4), (3337121, -11), (3336009, 13), (3336036, 13), (3336018, -26), (3335906, 26), (3335892, -13), (3336074, -52), (3336081, -13), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]
private def treeRR_out : List (ℕ × ℤ) := [(3332810, 11), (3332817, 11), (3332940, -5), (3332961, -5), (3333012, -13), (3333026, -13), (3333321, -2), (3333330, 4), (3333348, -2), (3333460, 11), (3333474, 11), (3333516, 13), (3333537, 13), (3335892, -13), (3335906, 26), (3336009, 13), (3336018, -26), (3336036, 13), (3336074, -52), (3336081, -13), (3336905, -11), (3336914, 13), (3336932, -2), (3337044, 2), (3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13), (3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem treeRR_left : treeRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3336018)) = treeRRL_in := by
  decide +kernel

private theorem treeRR_right : treeRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3336018)) = treeRRR_in := by
  decide +kernel

private theorem treeRR_join : treeRR_out = treeRRL_out ++ treeRRR_out := rfl

section
attribute [local irreducible] treeRR_in treeRR_out treeRRL_in treeRRL_out treeRRR_in treeRRR_out

private theorem treeRR_perm : treeRR_in.Perm treeRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3336018)) treeRR_in
  rw [treeRR_left, treeRR_right] at hp
  rw [treeRR_join]
  exact hp.symm.trans (treeRRL_perm.append treeRRR_perm)

end

private def treeR_in : List (ℕ × ℤ) := [(3310341, -6), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3333474, 11), (3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4), (3333516, 13), (3333537, 13), (3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3324836, 13), (3324818, -26), (3323724, -11), (3323745, 4), (3323594, -13), (3323601, 11), (3323810, -52), (3323796, -13), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26), (3325329, -13), (3337058, -13), (3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4), (3337121, -11), (3336009, 13), (3336036, 13), (3336018, -26), (3335906, 26), (3335892, -13), (3336074, -52), (3336081, -13), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]
private def treeR_out : List (ℕ × ℤ) := [(3310341, -6), (3310659, 6), (3310854, 48), (3311685, -6), (3311750, 6), (3323594, -13), (3323601, 11), (3323724, -11), (3323745, 4), (3323796, -13), (3323810, -52), (3324620, -5), (3324641, -11), (3324746, -13), (3324753, 2), (3324809, 13), (3324818, -26), (3324836, 13), (3325140, 5), (3325154, -13), (3325257, -2), (3325266, 13), (3325284, -11), (3325322, 26), (3325329, -13), (3331788, 13), (3331809, 13), (3331914, -13), (3331921, -13), (3331977, -26), (3331986, 52), (3332004, -26), (3332810, 11), (3332817, 11), (3332940, -5), (3332961, -5), (3333012, -13), (3333026, -13), (3333321, -2), (3333330, 4), (3333348, -2), (3333460, 11), (3333474, 11), (3333516, 13), (3333537, 13), (3335892, -13), (3335906, 26), (3336009, 13), (3336018, -26), (3336036, 13), (3336074, -52), (3336081, -13), (3336905, -11), (3336914, 13), (3336932, -2), (3337044, 2), (3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13), (3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem treeR_left : treeR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3332810)) = treeRL_in := by
  decide +kernel

private theorem treeR_right : treeR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3332810)) = treeRR_in := by
  decide +kernel

private theorem treeR_join : treeR_out = treeRL_out ++ treeRR_out := rfl

section
attribute [local irreducible] treeR_in treeR_out treeRL_in treeRL_out treeRR_in treeRR_out

private theorem treeR_perm : treeR_in.Perm treeR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3332810)) treeR_in
  rw [treeR_left, treeR_right] at hp
  rw [treeR_join]
  exact hp.symm.trans (treeRL_perm.append treeRR_perm)

end

private def tree_in : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6), (3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8), (3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295521, 8), (3295370, -2), (3295377, -2), (3294306, 13), (3294292, 13), (3294474, 13), (3294481, 13), (3294348, 13), (3294369, 13), (3285578, -26), (3285585, 13), (3285794, 52), (3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26), (3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286089, -2), (3286116, -11), (3286098, 13), (3286284, -11), (3286305, 4), (3286154, 13), (3286161, -2), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310341, -6), (3310211, 48), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3333474, 11), (3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4), (3333516, 13), (3333537, 13), (3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3324836, 13), (3324818, -26), (3323724, -11), (3323745, 4), (3323594, -13), (3323601, 11), (3323810, -52), (3323796, -13), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26), (3325329, -13), (3337058, -13), (3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4), (3337121, -11), (3336009, 13), (3336036, 13), (3336018, -26), (3335906, 26), (3335892, -13), (3336074, -52), (3336081, -13), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]
private def tree_out : List (ℕ × ℤ) := [(3281481, -10), (3281490, 4), (3281508, 6), (3281546, 4), (3281553, -44), (3281676, 6), (3281697, 12), (3281994, 10), (3282001, 4), (3282057, 4), (3282066, -8), (3282084, 4), (3282196, 4), (3282210, -44), (3283041, 6), (3283092, 10), (3283106, 4), (3283209, 6), (3283218, 4), (3283236, -10), (3285578, -26), (3285585, 13), (3285641, 13), (3285650, -26), (3285668, 13), (3285780, 13), (3285794, 52), (3286089, -2), (3286098, 13), (3286116, -11), (3286154, 13), (3286161, -2), (3286284, -11), (3286305, 4), (3287124, -5), (3287138, 13), (3287180, -5), (3287201, -11), (3287306, 13), (3287313, -11), (3293844, -26), (3293858, -26), (3293970, -26), (3293988, 26), (3294292, 13), (3294306, 13), (3294348, 13), (3294369, 13), (3294474, 13), (3294481, 13), (3295305, -6), (3295314, -2), (3295332, 8), (3295370, -2), (3295377, -2), (3295500, 8), (3295521, 8), (3307248, -39), (3307416, -39), (3308400, 15), (3308456, 15), (3308760, -18), (3308904, -6), (3308976, 24), (3310211, 48), (3310341, -6), (3310659, 6), (3310854, 48), (3311685, -6), (3311750, 6), (3323594, -13), (3323601, 11), (3323724, -11), (3323745, 4), (3323796, -13), (3323810, -52), (3324620, -5), (3324641, -11), (3324746, -13), (3324753, 2), (3324809, 13), (3324818, -26), (3324836, 13), (3325140, 5), (3325154, -13), (3325257, -2), (3325266, 13), (3325284, -11), (3325322, 26), (3325329, -13), (3331788, 13), (3331809, 13), (3331914, -13), (3331921, -13), (3331977, -26), (3331986, 52), (3332004, -26), (3332810, 11), (3332817, 11), (3332940, -5), (3332961, -5), (3333012, -13), (3333026, -13), (3333321, -2), (3333330, 4), (3333348, -2), (3333460, 11), (3333474, 11), (3333516, 13), (3333537, 13), (3335892, -13), (3335906, 26), (3336009, 13), (3336018, -26), (3336036, 13), (3336074, -52), (3336081, -13), (3336905, -11), (3336914, 13), (3336932, -2), (3337044, 2), (3337058, -13), (3337100, 4), (3337121, -11), (3337418, -13), (3337425, 5), (3337548, -11), (3337569, -5), (3337620, 11), (3337634, -13)]

private theorem tree_left : tree_in.filter (fun r : ℕ × ℤ => decide (r.1 < 3310341)) = treeL_in := by
  decide +kernel

private theorem tree_right : tree_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 3310341)) = treeR_in := by
  decide +kernel

private theorem tree_join : tree_out = treeL_out ++ treeR_out := rfl

section
attribute [local irreducible] tree_in tree_out treeL_in treeL_out treeR_in treeR_out

private theorem tree_perm : tree_in.Perm tree_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 3310341)) tree_in
  rw [tree_left, tree_right] at hp
  rw [tree_join]
  exact hp.symm.trans (treeL_perm.append treeR_perm)

end

theorem mapped_perm : ((colorSourceBlock 41).map exchangeRecord).Perm (colorSourceBlock 50) := by
  rw [FCP.BFSSFixed52ExchangeChunks.B041.source_eq, FCP.BFSSFixed52ExchangeChunks.B041.map_eq, FCP.BFSSFixed52ExchangeChunks.B050.source_eq]
  exact tree_perm

#print axioms mapped_perm

theorem block_transport (m : Occupation) :
    recordSum (exchangeMask m).val (colorSourceBlock 50) =
      exchangeSign m * recordSum m.val (colorSourceBlock 41) := by
  have hb : ∀ r ∈ colorSourceBlock 41, r.1 < 2 ^ 24 := by
    rw [FCP.BFSSFixed52ExchangeChunks.B041.source_eq]
    exact FCP.BFSSFixed52ExchangeChunks.B041.source_bounded
  calc
    _ = recordSum (exchangeMask m).val ((colorSourceBlock 41).map exchangeRecord) :=
      (recordSum_perm_color _ mapped_perm).symm
    _ = _ := exchangeRecord_sum _ hb m

#print axioms block_transport

end FCP.BFSSFixed52ExchangeChunks.T041
