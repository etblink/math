import diagnostics.Fixed52ExchangeChunks.B050
import diagnostics.Fixed52ExchangeChunks.B041

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.T050
open OAI.BFSSQuantum FCP.BFSSFixed52

private def treeLLLL_in : List (ℕ × ℤ) := [(2691657, -10), (2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2692177, 6)]
private def treeLLLL_out : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6)]

private theorem treeLLLL_perm : treeLLLL_in.Perm treeLLLL_out := by
  exact (List.perm_middle (a := ((2691657, -10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2692177, 6)])).trans (List.Perm.cons (2691657, -10) ((List.perm_middle (a := ((2691666, 6) : ℕ × ℤ)) (l₁ := [(2691684, 4)]) (l₂ := [(2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2692177, 6)])).trans (List.Perm.cons (2691666, 6) ((List.perm_middle (a := ((2691684, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2692177, 6)])).trans (List.Perm.cons (2691684, 4) ((List.perm_middle (a := ((2691722, 6) : ℕ × ℤ)) (l₁ := [(2691852, 4), (2691873, -44)]) (l₂ := [(2691729, 12), (2692177, 6)])).trans (List.Perm.cons (2691722, 6) ((List.perm_middle (a := ((2691729, 12) : ℕ × ℤ)) (l₁ := [(2691852, 4), (2691873, -44)]) (l₂ := [(2692177, 6)])).trans (List.Perm.cons (2691729, 12) ((List.perm_middle (a := ((2691852, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2691873, -44), (2692177, 6)])).trans (List.Perm.cons (2691852, 4) ((List.perm_middle (a := ((2691873, -44) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2692177, 6)])).trans (List.Perm.cons (2691873, -44) ((List.perm_middle (a := ((2692177, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2692177, 6) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLLR_in : List (ℕ × ℤ) := [(2693196, 10), (2693217, 4), (2693268, -44), (2692386, 10), (2692372, 4), (2692233, 6), (2692260, 4), (2692242, -10)]
private def treeLLLR_out : List (ℕ × ℤ) := [(2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44)]

private theorem treeLLLR_perm : treeLLLR_in.Perm treeLLLR_out := by
  exact (List.perm_middle (a := ((2692233, 6) : ℕ × ℤ)) (l₁ := [(2693196, 10), (2693217, 4), (2693268, -44), (2692386, 10), (2692372, 4)]) (l₂ := [(2692260, 4), (2692242, -10)])).trans (List.Perm.cons (2692233, 6) ((List.perm_middle (a := ((2692242, -10) : ℕ × ℤ)) (l₁ := [(2693196, 10), (2693217, 4), (2693268, -44), (2692386, 10), (2692372, 4), (2692260, 4)]) (l₂ := [])).trans (List.Perm.cons (2692242, -10) ((List.perm_middle (a := ((2692260, 4) : ℕ × ℤ)) (l₁ := [(2693196, 10), (2693217, 4), (2693268, -44), (2692386, 10), (2692372, 4)]) (l₂ := [])).trans (List.Perm.cons (2692260, 4) ((List.perm_middle (a := ((2692372, 4) : ℕ × ℤ)) (l₁ := [(2693196, 10), (2693217, 4), (2693268, -44), (2692386, 10)]) (l₂ := [])).trans (List.Perm.cons (2692372, 4) ((List.perm_middle (a := ((2692386, 10) : ℕ × ℤ)) (l₁ := [(2693196, 10), (2693217, 4), (2693268, -44)]) (l₂ := [])).trans (List.Perm.cons (2692386, 10) ((List.perm_middle (a := ((2693196, 10) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2693217, 4), (2693268, -44)])).trans (List.Perm.cons (2693196, 10) ((List.perm_middle (a := ((2693217, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2693268, -44)])).trans (List.Perm.cons (2693217, 4) ((List.perm_middle (a := ((2693268, -44) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2693268, -44) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLL_in : List (ℕ × ℤ) := [(2691657, -10), (2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2693196, 10), (2693217, 4), (2693268, -44), (2692177, 6), (2692386, 10), (2692372, 4), (2692233, 6), (2692260, 4), (2692242, -10)]
private def treeLLL_out : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6), (2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44)]

private theorem treeLLL_left : treeLLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2692233)) = treeLLLL_in := by
  decide +kernel

private theorem treeLLL_right : treeLLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2692233)) = treeLLLR_in := by
  decide +kernel

private theorem treeLLL_join : treeLLL_out = treeLLLL_out ++ treeLLLR_out := rfl

section
attribute [local irreducible] treeLLL_in treeLLL_out treeLLLL_in treeLLLL_out treeLLLR_in treeLLLR_out

private theorem treeLLL_perm : treeLLL_in.Perm treeLLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2692233)) treeLLL_in
  rw [treeLLL_left, treeLLL_right] at hp
  rw [treeLLL_join]
  exact hp.symm.trans (treeLLLL_perm.append treeLLLR_perm)

end

private def treeLLRL_in : List (ℕ × ℤ) := [(2693385, 4), (2693412, -8), (2693394, 4), (2693282, 4), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26)]
private def treeLLRL_out : List (ℕ × ℤ) := [(2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26)]

private theorem treeLLRL_perm : treeLLRL_in.Perm treeLLRL_out := by
  exact (List.perm_middle (a := ((2693282, 4) : ℕ × ℤ)) (l₁ := [(2693385, 4), (2693412, -8), (2693394, 4)]) (l₂ := [(2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26)])).trans (List.Perm.cons (2693282, 4) ((List.perm_middle (a := ((2693385, 4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2693412, -8), (2693394, 4), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26)])).trans (List.Perm.cons (2693385, 4) ((List.perm_middle (a := ((2693394, 4) : ℕ × ℤ)) (l₁ := [(2693412, -8)]) (l₂ := [(2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26)])).trans (List.Perm.cons (2693394, 4) ((List.perm_middle (a := ((2693412, -8) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26)])).trans (List.Perm.cons (2693412, -8) ((List.perm_middle (a := ((2695826, 26) : ℕ × ℤ)) (l₁ := [(2695970, -26), (2695956, -26), (2695844, -26)]) (l₂ := [])).trans (List.Perm.cons (2695826, 26) ((List.perm_middle (a := ((2695844, -26) : ℕ × ℤ)) (l₁ := [(2695970, -26), (2695956, -26)]) (l₂ := [])).trans (List.Perm.cons (2695844, -26) ((List.perm_middle (a := ((2695956, -26) : ℕ × ℤ)) (l₁ := [(2695970, -26)]) (l₂ := [])).trans (List.Perm.cons (2695956, -26) ((List.perm_middle (a := ((2695970, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2695970, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLRR_in : List (ℕ × ℤ) := [(2697300, 13), (2696265, -6), (2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)]
private def treeLLRR_out : List (ℕ × ℤ) := [(2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13)]

private theorem treeLLRR_perm : treeLLRR_in.Perm treeLLRR_out := by
  exact (List.perm_middle (a := ((2696265, -6) : ℕ × ℤ)) (l₁ := [(2697300, 13)]) (l₂ := [(2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)])).trans (List.Perm.cons (2696265, -6) ((List.perm_middle (a := ((2696274, 8) : ℕ × ℤ)) (l₁ := [(2697300, 13), (2696292, -2)]) (l₂ := [(2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)])).trans (List.Perm.cons (2696274, 8) ((List.perm_middle (a := ((2696292, -2) : ℕ × ℤ)) (l₁ := [(2697300, 13)]) (l₂ := [(2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)])).trans (List.Perm.cons (2696292, -2) ((List.perm_middle (a := ((2696330, 8) : ℕ × ℤ)) (l₁ := [(2697300, 13), (2696460, -2), (2696481, -2)]) (l₂ := [(2696337, 8)])).trans (List.Perm.cons (2696330, 8) ((List.perm_middle (a := ((2696337, 8) : ℕ × ℤ)) (l₁ := [(2697300, 13), (2696460, -2), (2696481, -2)]) (l₂ := [])).trans (List.Perm.cons (2696337, 8) ((List.perm_middle (a := ((2696460, -2) : ℕ × ℤ)) (l₁ := [(2697300, 13)]) (l₂ := [(2696481, -2)])).trans (List.Perm.cons (2696460, -2) ((List.perm_middle (a := ((2696481, -2) : ℕ × ℤ)) (l₁ := [(2697300, 13)]) (l₂ := [])).trans (List.Perm.cons (2696481, -2) ((List.perm_middle (a := ((2697300, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2697300, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLLR_in : List (ℕ × ℤ) := [(2693385, 4), (2693412, -8), (2693394, 4), (2693282, 4), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26), (2697300, 13), (2696265, -6), (2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)]
private def treeLLR_out : List (ℕ × ℤ) := [(2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26), (2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13)]

private theorem treeLLR_left : treeLLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2696265)) = treeLLRL_in := by
  decide +kernel

private theorem treeLLR_right : treeLLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2696265)) = treeLLRR_in := by
  decide +kernel

private theorem treeLLR_join : treeLLR_out = treeLLRL_out ++ treeLLRR_out := rfl

section
attribute [local irreducible] treeLLR_in treeLLR_out treeLLRL_in treeLLRL_out treeLLRR_in treeLLRR_out

private theorem treeLLR_perm : treeLLR_in.Perm treeLLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2696265)) treeLLR_in
  rw [treeLLR_left, treeLLR_right] at hp
  rw [treeLLR_join]
  exact hp.symm.trans (treeLLRL_perm.append treeLLRR_perm)

end

private def treeLL_in : List (ℕ × ℤ) := [(2691657, -10), (2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2693196, 10), (2693217, 4), (2693385, 4), (2693412, -8), (2693394, 4), (2693282, 4), (2693268, -44), (2692177, 6), (2692386, 10), (2692372, 4), (2692233, 6), (2692260, 4), (2692242, -10), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26), (2697300, 13), (2696265, -6), (2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8)]
private def treeLL_out : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6), (2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44), (2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26), (2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13)]

private theorem treeLL_left : treeLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2693282)) = treeLLL_in := by
  decide +kernel

private theorem treeLL_right : treeLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2693282)) = treeLLR_in := by
  decide +kernel

private theorem treeLL_join : treeLL_out = treeLLL_out ++ treeLLR_out := rfl

section
attribute [local irreducible] treeLL_in treeLL_out treeLLL_in treeLLL_out treeLLR_in treeLLR_out

private theorem treeLL_perm : treeLL_in.Perm treeLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2693282)) treeLL_in
  rw [treeLL_left, treeLL_right] at hp
  rw [treeLL_join]
  exact hp.symm.trans (treeLLL_perm.append treeLLR_perm)

end

private def treeLRLL_in : List (ℕ × ℤ) := [(2703948, -26), (2703969, 13), (2704020, 52), (2697314, 13), (2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13)]
private def treeLRLL_out : List (ℕ × ℤ) := [(2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52)]

private theorem treeLRLL_perm : treeLRLL_in.Perm treeLRLL_out := by
  exact (List.perm_middle (a := ((2697314, 13) : ℕ × ℤ)) (l₁ := [(2703948, -26), (2703969, 13), (2704020, 52)]) (l₂ := [(2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13)])).trans (List.Perm.cons (2697314, 13) ((List.perm_middle (a := ((2697356, 13) : ℕ × ℤ)) (l₁ := [(2703948, -26), (2703969, 13), (2704020, 52), (2697482, 13), (2697489, 13)]) (l₂ := [(2697377, 13)])).trans (List.Perm.cons (2697356, 13) ((List.perm_middle (a := ((2697377, 13) : ℕ × ℤ)) (l₁ := [(2703948, -26), (2703969, 13), (2704020, 52), (2697482, 13), (2697489, 13)]) (l₂ := [])).trans (List.Perm.cons (2697377, 13) ((List.perm_middle (a := ((2697482, 13) : ℕ × ℤ)) (l₁ := [(2703948, -26), (2703969, 13), (2704020, 52)]) (l₂ := [(2697489, 13)])).trans (List.Perm.cons (2697482, 13) ((List.perm_middle (a := ((2697489, 13) : ℕ × ℤ)) (l₁ := [(2703948, -26), (2703969, 13), (2704020, 52)]) (l₂ := [])).trans (List.Perm.cons (2697489, 13) ((List.perm_middle (a := ((2703948, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2703969, 13), (2704020, 52)])).trans (List.Perm.cons (2703948, -26) ((List.perm_middle (a := ((2703969, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2704020, 52)])).trans (List.Perm.cons (2703969, 13) ((List.perm_middle (a := ((2704020, 52) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2704020, 52) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRLR_in : List (ℕ × ℤ) := [(2704137, 13), (2704164, -26), (2704146, 13), (2704034, 13), (2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11)]
private def treeLRLR_out : List (ℕ × ℤ) := [(2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11)]

private theorem treeLRLR_perm : treeLRLR_in.Perm treeLRLR_out := by
  exact (List.perm_middle (a := ((2704034, 13) : ℕ × ℤ)) (l₁ := [(2704137, 13), (2704164, -26), (2704146, 13)]) (l₂ := [(2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704034, 13) ((List.perm_middle (a := ((2704137, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2704164, -26), (2704146, 13), (2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704137, 13) ((List.perm_middle (a := ((2704146, 13) : ℕ × ℤ)) (l₁ := [(2704164, -26)]) (l₂ := [(2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704146, 13) ((List.perm_middle (a := ((2704164, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704164, -26) ((List.perm_middle (a := ((2704468, 13) : ℕ × ℤ)) (l₁ := [(2704482, -5)]) (l₂ := [(2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704468, 13) ((List.perm_middle (a := ((2704482, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2704524, 13), (2704545, -11)])).trans (List.Perm.cons (2704482, -5) ((List.perm_middle (a := ((2704524, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2704545, -11)])).trans (List.Perm.cons (2704524, 13) ((List.perm_middle (a := ((2704545, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2704545, -11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRL_in : List (ℕ × ℤ) := [(2703948, -26), (2703969, 13), (2704137, 13), (2704164, -26), (2704146, 13), (2704034, 13), (2704020, 52), (2704482, -5), (2704468, 13), (2704524, 13), (2704545, -11), (2697314, 13), (2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13)]
private def treeLRL_out : List (ℕ × ℤ) := [(2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52), (2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11)]

private theorem treeLRL_left : treeLRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2704034)) = treeLRLL_in := by
  decide +kernel

private theorem treeLRL_right : treeLRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2704034)) = treeLRLR_in := by
  decide +kernel

private theorem treeLRL_join : treeLRL_out = treeLRLL_out ++ treeLRLR_out := rfl

section
attribute [local irreducible] treeLRL_in treeLRL_out treeLRLL_in treeLRLL_out treeLRLR_in treeLRLR_out

private theorem treeLRL_perm : treeLRL_in.Perm treeLRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2704034)) treeLRL_in
  rw [treeLRL_left, treeLRL_right] at hp
  rw [treeLRL_join]
  exact hp.symm.trans (treeLRLL_perm.append treeLRLR_perm)

end

private def treeLRRL_in : List (ℕ × ℤ) := [(2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705546, -11), (2705553, 4), (2704650, -5), (2704657, -11)]
private def treeLRRL_out : List (ℕ × ℤ) := [(2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13)]

private theorem treeLRRL_perm : treeLRRL_in.Perm treeLRRL_out := by
  exact (List.perm_middle (a := ((2704650, -5) : ℕ × ℤ)) (l₁ := [(2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705546, -11), (2705553, 4)]) (l₂ := [(2704657, -11)])).trans (List.Perm.cons (2704650, -5) ((List.perm_middle (a := ((2704657, -11) : ℕ × ℤ)) (l₁ := [(2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705546, -11), (2705553, 4)]) (l₂ := [])).trans (List.Perm.cons (2704657, -11) ((List.perm_middle (a := ((2705481, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2705508, 13), (2705490, -11), (2705676, 13), (2705546, -11), (2705553, 4)])).trans (List.Perm.cons (2705481, -2) ((List.perm_middle (a := ((2705490, -11) : ℕ × ℤ)) (l₁ := [(2705508, 13)]) (l₂ := [(2705676, 13), (2705546, -11), (2705553, 4)])).trans (List.Perm.cons (2705490, -11) ((List.perm_middle (a := ((2705508, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2705676, 13), (2705546, -11), (2705553, 4)])).trans (List.Perm.cons (2705508, 13) ((List.perm_middle (a := ((2705546, -11) : ℕ × ℤ)) (l₁ := [(2705676, 13)]) (l₂ := [(2705553, 4)])).trans (List.Perm.cons (2705546, -11) ((List.perm_middle (a := ((2705553, 4) : ℕ × ℤ)) (l₁ := [(2705676, 13)]) (l₂ := [])).trans (List.Perm.cons (2705553, 4) ((List.perm_middle (a := ((2705676, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2705676, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeLRRRL_in : List (ℕ × ℤ) := [(2705697, -2), (2718576, -39), (2717424, 15), (2717592, 15)]
private def treeLRRRL_out : List (ℕ × ℤ) := [(2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39)]

private theorem treeLRRRL_perm : treeLRRRL_in.Perm treeLRRRL_out := by
  exact (List.perm_middle (a := ((2705697, -2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2718576, -39), (2717424, 15), (2717592, 15)])).trans (List.Perm.cons (2705697, -2) ((List.perm_middle (a := ((2717424, 15) : ℕ × ℤ)) (l₁ := [(2718576, -39)]) (l₂ := [(2717592, 15)])).trans (List.Perm.cons (2717424, 15) ((List.perm_middle (a := ((2717592, 15) : ℕ × ℤ)) (l₁ := [(2718576, -39)]) (l₂ := [])).trans (List.Perm.cons (2717592, 15) ((List.perm_middle (a := ((2718576, -39) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2718576, -39) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))

private def treeLRRRR_in : List (ℕ × ℤ) := [(2718632, -39), (2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)]
private def treeLRRRR_out : List (ℕ × ℤ) := [(2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6)]

private theorem treeLRRRR_perm : treeLRRRR_in.Perm treeLRRRR_out := by
  exact (List.perm_middle (a := ((2718632, -39) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)])).trans (List.Perm.cons (2718632, -39) ((List.perm_middle (a := ((2718936, -6) : ℕ × ℤ)) (l₁ := [(2719080, -18)]) (l₂ := [(2719152, 24), (2720387, -6)])).trans (List.Perm.cons (2718936, -6) ((List.perm_middle (a := ((2719080, -18) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2719152, 24), (2720387, -6)])).trans (List.Perm.cons (2719080, -18) ((List.perm_middle (a := ((2719152, 24) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2720387, -6)])).trans (List.Perm.cons (2719152, 24) ((List.perm_middle (a := ((2720387, -6) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2720387, -6) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeLRRR_in : List (ℕ × ℤ) := [(2705697, -2), (2718576, -39), (2718632, -39), (2717424, 15), (2717592, 15), (2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)]
private def treeLRRR_out : List (ℕ × ℤ) := [(2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6)]

private theorem treeLRRR_left : treeLRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2718632)) = treeLRRRL_in := by
  decide +kernel

private theorem treeLRRR_right : treeLRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2718632)) = treeLRRRR_in := by
  decide +kernel

private theorem treeLRRR_join : treeLRRR_out = treeLRRRL_out ++ treeLRRRR_out := rfl

section
attribute [local irreducible] treeLRRR_in treeLRRR_out treeLRRRL_in treeLRRRL_out treeLRRRR_in treeLRRRR_out

private theorem treeLRRR_perm : treeLRRR_in.Perm treeLRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2718632)) treeLRRR_in
  rw [treeLRRR_left, treeLRRR_right] at hp
  rw [treeLRRR_join]
  exact hp.symm.trans (treeLRRRL_perm.append treeLRRRR_perm)

end

private def treeLRR_in : List (ℕ × ℤ) := [(2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705697, -2), (2705546, -11), (2705553, 4), (2704650, -5), (2704657, -11), (2718576, -39), (2718632, -39), (2717424, 15), (2717592, 15), (2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)]
private def treeLRR_out : List (ℕ × ℤ) := [(2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13), (2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6)]

private theorem treeLRR_left : treeLRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2705697)) = treeLRRL_in := by
  decide +kernel

private theorem treeLRR_right : treeLRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2705697)) = treeLRRR_in := by
  decide +kernel

private theorem treeLRR_join : treeLRR_out = treeLRRL_out ++ treeLRRR_out := rfl

section
attribute [local irreducible] treeLRR_in treeLRR_out treeLRRL_in treeLRRL_out treeLRRR_in treeLRRR_out

private theorem treeLRR_perm : treeLRR_in.Perm treeLRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2705697)) treeLRR_in
  rw [treeLRR_left, treeLRR_right] at hp
  rw [treeLRR_join]
  exact hp.symm.trans (treeLRRL_perm.append treeLRRR_perm)

end

private def treeLR_in : List (ℕ × ℤ) := [(2703948, -26), (2703969, 13), (2704137, 13), (2704164, -26), (2704146, 13), (2704034, 13), (2704020, 52), (2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705697, -2), (2705546, -11), (2705553, 4), (2704482, -5), (2704468, 13), (2704650, -5), (2704657, -11), (2704524, 13), (2704545, -11), (2697314, 13), (2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13), (2718576, -39), (2718632, -39), (2717424, 15), (2717592, 15), (2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)]
private def treeLR_out : List (ℕ × ℤ) := [(2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52), (2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11), (2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13), (2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6)]

private theorem treeLR_left : treeLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2704650)) = treeLRL_in := by
  decide +kernel

private theorem treeLR_right : treeLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2704650)) = treeLRR_in := by
  decide +kernel

private theorem treeLR_join : treeLR_out = treeLRL_out ++ treeLRR_out := rfl

section
attribute [local irreducible] treeLR_in treeLR_out treeLRL_in treeLRL_out treeLRR_in treeLRR_out

private theorem treeLR_perm : treeLR_in.Perm treeLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2704650)) treeLR_in
  rw [treeLR_left, treeLR_right] at hp
  rw [treeLR_join]
  exact hp.symm.trans (treeLRL_perm.append treeLRR_perm)

end

private def treeL_in : List (ℕ × ℤ) := [(2691657, -10), (2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2693196, 10), (2693217, 4), (2693385, 4), (2693412, -8), (2693394, 4), (2693282, 4), (2693268, -44), (2692177, 6), (2692386, 10), (2692372, 4), (2692233, 6), (2692260, 4), (2692242, -10), (2703948, -26), (2703969, 13), (2704137, 13), (2704164, -26), (2704146, 13), (2704034, 13), (2704020, 52), (2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705697, -2), (2705546, -11), (2705553, 4), (2704482, -5), (2704468, 13), (2704650, -5), (2704657, -11), (2704524, 13), (2704545, -11), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26), (2697314, 13), (2697300, 13), (2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13), (2696265, -6), (2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8), (2718576, -39), (2718632, -39), (2717424, 15), (2717592, 15), (2719080, -18), (2718936, -6), (2719152, 24), (2720387, -6)]
private def treeL_out : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6), (2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44), (2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26), (2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13), (2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52), (2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11), (2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13), (2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6)]

private theorem treeL_left : treeL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2697314)) = treeLL_in := by
  decide +kernel

private theorem treeL_right : treeL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2697314)) = treeLR_in := by
  decide +kernel

private theorem treeL_join : treeL_out = treeLL_out ++ treeLR_out := rfl

section
attribute [local irreducible] treeL_in treeL_out treeLL_in treeLL_out treeLR_in treeLR_out

private theorem treeL_perm : treeL_in.Perm treeL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2697314)) treeL_in
  rw [treeL_left, treeL_right] at hp
  rw [treeL_join]
  exact hp.symm.trans (treeLL_perm.append treeLR_perm)

end

private def treeRLLL_in : List (ℕ × ℤ) := [(2720517, 48), (2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2733900, 11), (2733770, -5), (2733777, -5)]
private def treeRLLL_out : List (ℕ × ℤ) := [(2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11)]

private theorem treeRLLL_perm : treeRLLL_in.Perm treeRLLL_out := by
  exact (List.perm_middle (a := ((2720517, 48) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2733900, 11), (2733770, -5), (2733777, -5)])).trans (List.Perm.cons (2720517, 48) ((List.perm_middle (a := ((2720835, -6) : ℕ × ℤ)) (l₁ := [(2721861, 6), (2721926, -48)]) (l₂ := [(2721030, -6), (2733900, 11), (2733770, -5), (2733777, -5)])).trans (List.Perm.cons (2720835, -6) ((List.perm_middle (a := ((2721030, -6) : ℕ × ℤ)) (l₁ := [(2721861, 6), (2721926, -48)]) (l₂ := [(2733900, 11), (2733770, -5), (2733777, -5)])).trans (List.Perm.cons (2721030, -6) ((List.perm_middle (a := ((2721861, 6) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2721926, -48), (2733900, 11), (2733770, -5), (2733777, -5)])).trans (List.Perm.cons (2721861, 6) ((List.perm_middle (a := ((2721926, -48) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2733900, 11), (2733770, -5), (2733777, -5)])).trans (List.Perm.cons (2721926, -48) ((List.perm_middle (a := ((2733770, -5) : ℕ × ℤ)) (l₁ := [(2733900, 11)]) (l₂ := [(2733777, -5)])).trans (List.Perm.cons (2733770, -5) ((List.perm_middle (a := ((2733777, -5) : ℕ × ℤ)) (l₁ := [(2733900, 11)]) (l₂ := [])).trans (List.Perm.cons (2733777, -5) ((List.perm_middle (a := ((2733900, 11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2733900, 11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLLR_in : List (ℕ × ℤ) := [(2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2733921, 11), (2733986, 13), (2733972, 13)]
private def treeRLLR_out : List (ℕ × ℤ) := [(2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26)]

private theorem treeRLLR_perm : treeRLLR_in.Perm treeRLLR_out := by
  exact (List.perm_middle (a := ((2733921, 11) : ℕ × ℤ)) (l₁ := [(2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26)]) (l₂ := [(2733986, 13), (2733972, 13)])).trans (List.Perm.cons (2733921, 11) ((List.perm_middle (a := ((2733972, 13) : ℕ × ℤ)) (l₁ := [(2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2733986, 13)]) (l₂ := [])).trans (List.Perm.cons (2733972, 13) ((List.perm_middle (a := ((2733986, 13) : ℕ × ℤ)) (l₁ := [(2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26)]) (l₂ := [])).trans (List.Perm.cons (2733986, 13) ((List.perm_middle (a := ((2734796, -13) : ℕ × ℤ)) (l₁ := [(2734922, 13), (2734929, 13)]) (l₂ := [(2734817, -13), (2734985, 26)])).trans (List.Perm.cons (2734796, -13) ((List.perm_middle (a := ((2734817, -13) : ℕ × ℤ)) (l₁ := [(2734922, 13), (2734929, 13)]) (l₂ := [(2734985, 26)])).trans (List.Perm.cons (2734817, -13) ((List.perm_middle (a := ((2734922, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2734929, 13), (2734985, 26)])).trans (List.Perm.cons (2734922, 13) ((List.perm_middle (a := ((2734929, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2734985, 26)])).trans (List.Perm.cons (2734929, 13) ((List.perm_middle (a := ((2734985, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2734985, 26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLL_in : List (ℕ × ℤ) := [(2720517, 48), (2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2733900, 11), (2733921, 11), (2733770, -5), (2733777, -5), (2733986, 13), (2733972, 13)]
private def treeRLL_out : List (ℕ × ℤ) := [(2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26)]

private theorem treeRLL_left : treeRLL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2733921)) = treeRLLL_in := by
  decide +kernel

private theorem treeRLL_right : treeRLL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2733921)) = treeRLLR_in := by
  decide +kernel

private theorem treeRLL_join : treeRLL_out = treeRLLL_out ++ treeRLLR_out := rfl

section
attribute [local irreducible] treeRLL_in treeRLL_out treeRLLL_in treeRLLL_out treeRLLR_in treeRLLR_out

private theorem treeRLL_perm : treeRLL_in.Perm treeRLL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2733921)) treeRLL_in
  rw [treeRLL_left, treeRLL_right] at hp
  rw [treeRLL_join]
  exact hp.symm.trans (treeRLLL_perm.append treeRLLR_perm)

end

private def treeRLRL_in : List (ℕ × ℤ) := [(2735012, -52), (2734994, 26), (2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13)]
private def treeRLRL_out : List (ℕ × ℤ) := [(2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13)]

private theorem treeRLRL_perm : treeRLRL_in.Perm treeRLRL_out := by
  exact (List.perm_middle (a := ((2734994, 26) : ℕ × ℤ)) (l₁ := [(2735012, -52)]) (l₂ := [(2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13)])).trans (List.Perm.cons (2734994, 26) ((List.perm_middle (a := ((2735012, -52) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13)])).trans (List.Perm.cons (2735012, -52) ((List.perm_middle (a := ((2735316, -11) : ℕ × ℤ)) (l₁ := [(2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11)]) (l₂ := [(2735498, 13)])).trans (List.Perm.cons (2735316, -11) ((List.perm_middle (a := ((2735330, -11) : ℕ × ℤ)) (l₁ := [(2735433, 2), (2735460, -4), (2735442, 2)]) (l₂ := [(2735498, 13)])).trans (List.Perm.cons (2735330, -11) ((List.perm_middle (a := ((2735433, 2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2735460, -4), (2735442, 2), (2735498, 13)])).trans (List.Perm.cons (2735433, 2) ((List.perm_middle (a := ((2735442, 2) : ℕ × ℤ)) (l₁ := [(2735460, -4)]) (l₂ := [(2735498, 13)])).trans (List.Perm.cons (2735442, 2) ((List.perm_middle (a := ((2735460, -4) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2735498, 13)])).trans (List.Perm.cons (2735460, -4) ((List.perm_middle (a := ((2735498, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2735498, 13) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLRR_in : List (ℕ × ℤ) := [(2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13), (2735505, 13)]
private def treeRLRR_out : List (ℕ × ℤ) := [(2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26)]

private theorem treeRLRR_perm : treeRLRR_in.Perm treeRLRR_out := by
  exact (List.perm_middle (a := ((2735505, 13) : ℕ × ℤ)) (l₁ := [(2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13)]) (l₂ := [])).trans (List.Perm.cons (2735505, 13) ((List.perm_middle (a := ((2741964, -13) : ℕ × ℤ)) (l₁ := [(2742090, -5), (2742097, -11)]) (l₂ := [(2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13)])).trans (List.Perm.cons (2741964, -13) ((List.perm_middle (a := ((2741985, 2) : ℕ × ℤ)) (l₁ := [(2742090, -5), (2742097, -11)]) (l₂ := [(2742153, -13), (2742180, 26), (2742162, -13)])).trans (List.Perm.cons (2741985, 2) ((List.perm_middle (a := ((2742090, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2742097, -11), (2742153, -13), (2742180, 26), (2742162, -13)])).trans (List.Perm.cons (2742090, -5) ((List.perm_middle (a := ((2742097, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2742153, -13), (2742180, 26), (2742162, -13)])).trans (List.Perm.cons (2742097, -11) ((List.perm_middle (a := ((2742153, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2742180, 26), (2742162, -13)])).trans (List.Perm.cons (2742153, -13) ((List.perm_middle (a := ((2742162, -13) : ℕ × ℤ)) (l₁ := [(2742180, 26)]) (l₂ := [])).trans (List.Perm.cons (2742162, -13) ((List.perm_middle (a := ((2742180, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2742180, 26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRLR_in : List (ℕ × ℤ) := [(2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13), (2735012, -52), (2734994, 26), (2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13), (2735505, 13)]
private def treeRLR_out : List (ℕ × ℤ) := [(2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26)]

private theorem treeRLR_left : treeRLR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2735505)) = treeRLRL_in := by
  decide +kernel

private theorem treeRLR_right : treeRLR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2735505)) = treeRLRR_in := by
  decide +kernel

private theorem treeRLR_join : treeRLR_out = treeRLRL_out ++ treeRLRR_out := rfl

section
attribute [local irreducible] treeRLR_in treeRLR_out treeRLRL_in treeRLRL_out treeRLRR_in treeRLRR_out

private theorem treeRLR_perm : treeRLR_in.Perm treeRLR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2735505)) treeRLR_in
  rw [treeRLR_left, treeRLR_right] at hp
  rw [treeRLR_join]
  exact hp.symm.trans (treeRLRL_perm.append treeRLRR_perm)

end

private def treeRL_in : List (ℕ × ℤ) := [(2720517, 48), (2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13), (2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2735012, -52), (2734994, 26), (2733900, 11), (2733921, 11), (2733770, -5), (2733777, -5), (2733986, 13), (2733972, 13), (2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13), (2735505, 13)]
private def treeRL_out : List (ℕ × ℤ) := [(2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26), (2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26)]

private theorem treeRL_left : treeRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2734994)) = treeRLL_in := by
  decide +kernel

private theorem treeRL_right : treeRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2734994)) = treeRLR_in := by
  decide +kernel

private theorem treeRL_join : treeRL_out = treeRLL_out ++ treeRLR_out := rfl

section
attribute [local irreducible] treeRL_in treeRL_out treeRLL_in treeRLL_out treeRLR_in treeRLR_out

private theorem treeRL_perm : treeRL_in.Perm treeRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2734994)) treeRL_in
  rw [treeRL_left, treeRL_right] at hp
  rw [treeRL_join]
  exact hp.symm.trans (treeRLL_perm.append treeRLR_perm)

end

private def treeRRLL_in : List (ℕ × ℤ) := [(2743116, -13), (2743137, 11), (2742986, -11), (2742993, 4), (2743202, 13), (2743188, 52), (2743497, 2), (2743506, 11)]
private def treeRRLL_out : List (ℕ × ℤ) := [(2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11)]

private theorem treeRRLL_perm : treeRRLL_in.Perm treeRRLL_out := by
  exact (List.perm_middle (a := ((2742986, -11) : ℕ × ℤ)) (l₁ := [(2743116, -13), (2743137, 11)]) (l₂ := [(2742993, 4), (2743202, 13), (2743188, 52), (2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2742986, -11) ((List.perm_middle (a := ((2742993, 4) : ℕ × ℤ)) (l₁ := [(2743116, -13), (2743137, 11)]) (l₂ := [(2743202, 13), (2743188, 52), (2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2742993, 4) ((List.perm_middle (a := ((2743116, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743137, 11), (2743202, 13), (2743188, 52), (2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2743116, -13) ((List.perm_middle (a := ((2743137, 11) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743202, 13), (2743188, 52), (2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2743137, 11) ((List.perm_middle (a := ((2743188, 52) : ℕ × ℤ)) (l₁ := [(2743202, 13)]) (l₂ := [(2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2743188, 52) ((List.perm_middle (a := ((2743202, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743497, 2), (2743506, 11)])).trans (List.Perm.cons (2743202, 13) ((List.perm_middle (a := ((2743497, 2) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743506, 11)])).trans (List.Perm.cons (2743497, 2) ((List.perm_middle (a := ((2743506, 11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2743506, 11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRLR_in : List (ℕ × ℤ) := [(2743650, -5), (2743636, 13), (2743524, -13), (2743692, 26), (2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)]
private def treeRRLR_out : List (ℕ × ℤ) := [(2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11)]

private theorem treeRRLR_perm : treeRRLR_in.Perm treeRRLR_out := by
  exact (List.perm_middle (a := ((2743524, -13) : ℕ × ℤ)) (l₁ := [(2743650, -5), (2743636, 13)]) (l₂ := [(2743692, 26), (2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)])).trans (List.Perm.cons (2743524, -13) ((List.perm_middle (a := ((2743636, 13) : ℕ × ℤ)) (l₁ := [(2743650, -5)]) (l₂ := [(2743692, 26), (2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)])).trans (List.Perm.cons (2743636, 13) ((List.perm_middle (a := ((2743650, -5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743692, 26), (2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)])).trans (List.Perm.cons (2743650, -5) ((List.perm_middle (a := ((2743692, 26) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)])).trans (List.Perm.cons (2743692, 26) ((List.perm_middle (a := ((2743713, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2746185, 11), (2746082, -2), (2746068, 13)])).trans (List.Perm.cons (2743713, -13) ((List.perm_middle (a := ((2746068, 13) : ℕ × ℤ)) (l₁ := [(2746185, 11), (2746082, -2)]) (l₂ := [])).trans (List.Perm.cons (2746068, 13) ((List.perm_middle (a := ((2746082, -2) : ℕ × ℤ)) (l₁ := [(2746185, 11)]) (l₂ := [])).trans (List.Perm.cons (2746082, -2) ((List.perm_middle (a := ((2746185, 11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2746185, 11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRL_in : List (ℕ × ℤ) := [(2743116, -13), (2743137, 11), (2742986, -11), (2742993, 4), (2743202, 13), (2743188, 52), (2743650, -5), (2743636, 13), (2743497, 2), (2743524, -13), (2743506, 11), (2743692, 26), (2743713, -13), (2746185, 11), (2746082, -2), (2746068, 13)]
private def treeRRL_out : List (ℕ × ℤ) := [(2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11)]

private theorem treeRRL_left : treeRRL_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2743524)) = treeRRLL_in := by
  decide +kernel

private theorem treeRRL_right : treeRRL_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2743524)) = treeRRLR_in := by
  decide +kernel

private theorem treeRRL_join : treeRRL_out = treeRRLL_out ++ treeRRLR_out := rfl

section
attribute [local irreducible] treeRRL_in treeRRL_out treeRRLL_in treeRRLL_out treeRRLR_in treeRRLR_out

private theorem treeRRL_perm : treeRRL_in.Perm treeRRL_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2743524)) treeRRL_in
  rw [treeRRL_left, treeRRL_right] at hp
  rw [treeRRL_join]
  exact hp.symm.trans (treeRRLL_perm.append treeRRLR_perm)

end

private def treeRRRL_in : List (ℕ × ℤ) := [(2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2746212, -13), (2746194, 2), (2746250, 4), (2746257, -11)]
private def treeRRRL_out : List (ℕ × ℤ) := [(2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26)]

private theorem treeRRRL_perm : treeRRRL_in.Perm treeRRRL_out := by
  exact (List.perm_middle (a := ((2746194, 2) : ℕ × ℤ)) (l₁ := [(2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2746212, -13)]) (l₂ := [(2746250, 4), (2746257, -11)])).trans (List.Perm.cons (2746194, 2) ((List.perm_middle (a := ((2746212, -13) : ℕ × ℤ)) (l₁ := [(2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13)]) (l₂ := [(2746250, 4), (2746257, -11)])).trans (List.Perm.cons (2746212, -13) ((List.perm_middle (a := ((2746250, 4) : ℕ × ℤ)) (l₁ := [(2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13)]) (l₂ := [(2746257, -11)])).trans (List.Perm.cons (2746250, 4) ((List.perm_middle (a := ((2746257, -11) : ℕ × ℤ)) (l₁ := [(2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13)]) (l₂ := [])).trans (List.Perm.cons (2746257, -11) ((List.perm_middle (a := ((2747081, -13) : ℕ × ℤ)) (l₁ := [(2747220, -26)]) (l₂ := [(2747108, 26), (2747090, -13)])).trans (List.Perm.cons (2747081, -13) ((List.perm_middle (a := ((2747090, -13) : ℕ × ℤ)) (l₁ := [(2747220, -26), (2747108, 26)]) (l₂ := [])).trans (List.Perm.cons (2747090, -13) ((List.perm_middle (a := ((2747108, 26) : ℕ × ℤ)) (l₁ := [(2747220, -26)]) (l₂ := [])).trans (List.Perm.cons (2747108, 26) ((List.perm_middle (a := ((2747220, -26) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2747220, -26) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))))))))

private def treeRRRRL_in : List (ℕ × ℤ) := [(2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11)]
private def treeRRRRL_out : List (ℕ × ℤ) := [(2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11)]

private theorem treeRRRRL_perm : treeRRRRL_in.Perm treeRRRRL_out := by
  exact (List.perm_middle (a := ((2747234, 13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2747276, -52), (2747297, -13), (2747594, -11)])).trans (List.Perm.cons (2747234, 13) ((List.perm_middle (a := ((2747276, -52) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2747297, -13), (2747594, -11)])).trans (List.Perm.cons (2747276, -52) ((List.perm_middle (a := ((2747297, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2747594, -11)])).trans (List.Perm.cons (2747297, -13) ((List.perm_middle (a := ((2747594, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2747594, -11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))

private def treeRRRRR_in : List (ℕ × ℤ) := [(2747724, -13), (2747745, 5), (2747601, -5), (2747810, -11), (2747796, 13)]
private def treeRRRRR_out : List (ℕ × ℤ) := [(2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem treeRRRRR_perm : treeRRRRR_in.Perm treeRRRRR_out := by
  exact (List.perm_middle (a := ((2747601, -5) : ℕ × ℤ)) (l₁ := [(2747724, -13), (2747745, 5)]) (l₂ := [(2747810, -11), (2747796, 13)])).trans (List.Perm.cons (2747601, -5) ((List.perm_middle (a := ((2747724, -13) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2747745, 5), (2747810, -11), (2747796, 13)])).trans (List.Perm.cons (2747724, -13) ((List.perm_middle (a := ((2747745, 5) : ℕ × ℤ)) (l₁ := []) (l₂ := [(2747810, -11), (2747796, 13)])).trans (List.Perm.cons (2747745, 5) ((List.perm_middle (a := ((2747796, 13) : ℕ × ℤ)) (l₁ := [(2747810, -11)]) (l₂ := [])).trans (List.Perm.cons (2747796, 13) ((List.perm_middle (a := ((2747810, -11) : ℕ × ℤ)) (l₁ := []) (l₂ := [])).trans (List.Perm.cons (2747810, -11) (List.Perm.refl ([] : List (ℕ × ℤ))))))))))))

private def treeRRRR_in : List (ℕ × ℤ) := [(2747234, 13), (2747276, -52), (2747297, -13), (2747724, -13), (2747745, 5), (2747594, -11), (2747601, -5), (2747810, -11), (2747796, 13)]
private def treeRRRR_out : List (ℕ × ℤ) := [(2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem treeRRRR_left : treeRRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2747601)) = treeRRRRL_in := by
  decide +kernel

private theorem treeRRRR_right : treeRRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2747601)) = treeRRRRR_in := by
  decide +kernel

private theorem treeRRRR_join : treeRRRR_out = treeRRRRL_out ++ treeRRRRR_out := rfl

section
attribute [local irreducible] treeRRRR_in treeRRRR_out treeRRRRL_in treeRRRRL_out treeRRRRR_in treeRRRRR_out

private theorem treeRRRR_perm : treeRRRR_in.Perm treeRRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2747601)) treeRRRR_in
  rw [treeRRRR_left, treeRRRR_right] at hp
  rw [treeRRRR_join]
  exact hp.symm.trans (treeRRRRL_perm.append treeRRRRR_perm)

end

private def treeRRR_in : List (ℕ × ℤ) := [(2747234, 13), (2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2747276, -52), (2747297, -13), (2746212, -13), (2746194, 2), (2746250, 4), (2746257, -11), (2747724, -13), (2747745, 5), (2747594, -11), (2747601, -5), (2747810, -11), (2747796, 13)]
private def treeRRR_out : List (ℕ × ℤ) := [(2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem treeRRR_left : treeRRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2747234)) = treeRRRL_in := by
  decide +kernel

private theorem treeRRR_right : treeRRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2747234)) = treeRRRR_in := by
  decide +kernel

private theorem treeRRR_join : treeRRR_out = treeRRRL_out ++ treeRRRR_out := rfl

section
attribute [local irreducible] treeRRR_in treeRRR_out treeRRRL_in treeRRRL_out treeRRRR_in treeRRRR_out

private theorem treeRRR_perm : treeRRR_in.Perm treeRRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2747234)) treeRRR_in
  rw [treeRRR_left, treeRRR_right] at hp
  rw [treeRRR_join]
  exact hp.symm.trans (treeRRRL_perm.append treeRRRR_perm)

end

private def treeRR_in : List (ℕ × ℤ) := [(2743116, -13), (2743137, 11), (2742986, -11), (2742993, 4), (2743202, 13), (2743188, 52), (2743650, -5), (2743636, 13), (2743497, 2), (2743524, -13), (2743506, 11), (2743692, 26), (2743713, -13), (2747234, 13), (2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2747276, -52), (2747297, -13), (2746185, 11), (2746212, -13), (2746194, 2), (2746082, -2), (2746068, 13), (2746250, 4), (2746257, -11), (2747724, -13), (2747745, 5), (2747594, -11), (2747601, -5), (2747810, -11), (2747796, 13)]
private def treeRR_out : List (ℕ × ℤ) := [(2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11), (2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem treeRR_left : treeRR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2746194)) = treeRRL_in := by
  decide +kernel

private theorem treeRR_right : treeRR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2746194)) = treeRRR_in := by
  decide +kernel

private theorem treeRR_join : treeRR_out = treeRRL_out ++ treeRRR_out := rfl

section
attribute [local irreducible] treeRR_in treeRR_out treeRRL_in treeRRL_out treeRRR_in treeRRR_out

private theorem treeRR_perm : treeRR_in.Perm treeRR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2746194)) treeRR_in
  rw [treeRR_left, treeRR_right] at hp
  rw [treeRR_join]
  exact hp.symm.trans (treeRRL_perm.append treeRRR_perm)

end

private def treeR_in : List (ℕ × ℤ) := [(2720517, 48), (2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2743116, -13), (2743137, 11), (2742986, -11), (2742993, 4), (2743202, 13), (2743188, 52), (2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13), (2743650, -5), (2743636, 13), (2743497, 2), (2743524, -13), (2743506, 11), (2743692, 26), (2743713, -13), (2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2735012, -52), (2734994, 26), (2733900, 11), (2733921, 11), (2733770, -5), (2733777, -5), (2733986, 13), (2733972, 13), (2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13), (2735505, 13), (2747234, 13), (2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2747276, -52), (2747297, -13), (2746185, 11), (2746212, -13), (2746194, 2), (2746082, -2), (2746068, 13), (2746250, 4), (2746257, -11), (2747724, -13), (2747745, 5), (2747594, -11), (2747601, -5), (2747810, -11), (2747796, 13)]
private def treeR_out : List (ℕ × ℤ) := [(2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26), (2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26), (2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11), (2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem treeR_left : treeR_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2742986)) = treeRL_in := by
  decide +kernel

private theorem treeR_right : treeR_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2742986)) = treeRR_in := by
  decide +kernel

private theorem treeR_join : treeR_out = treeRL_out ++ treeRR_out := rfl

section
attribute [local irreducible] treeR_in treeR_out treeRL_in treeRL_out treeRR_in treeRR_out

private theorem treeR_perm : treeR_in.Perm treeR_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2742986)) treeR_in
  rw [treeR_left, treeR_right] at hp
  rw [treeR_join]
  exact hp.symm.trans (treeRL_perm.append treeRR_perm)

end

private def tree_in : List (ℕ × ℤ) := [(2691657, -10), (2691684, 4), (2691666, 6), (2691852, 4), (2691873, -44), (2691722, 6), (2691729, 12), (2693196, 10), (2693217, 4), (2693385, 4), (2693412, -8), (2693394, 4), (2693282, 4), (2693268, -44), (2692177, 6), (2692386, 10), (2692372, 4), (2692233, 6), (2692260, 4), (2692242, -10), (2703948, -26), (2703969, 13), (2704137, 13), (2704164, -26), (2704146, 13), (2704034, 13), (2704020, 52), (2705481, -2), (2705508, 13), (2705490, -11), (2705676, 13), (2705697, -2), (2705546, -11), (2705553, 4), (2704482, -5), (2704468, 13), (2704650, -5), (2704657, -11), (2704524, 13), (2704545, -11), (2695970, -26), (2695956, -26), (2695844, -26), (2695826, 26), (2697314, 13), (2697300, 13), (2697482, 13), (2697489, 13), (2697356, 13), (2697377, 13), (2696265, -6), (2696292, -2), (2696274, 8), (2696460, -2), (2696481, -2), (2696330, 8), (2696337, 8), (2718576, -39), (2718632, -39), (2717424, 15), (2717592, 15), (2719080, -18), (2718936, -6), (2719152, 24), (2720517, 48), (2720387, -6), (2721861, 6), (2721926, -48), (2720835, -6), (2721030, -6), (2743116, -13), (2743137, 11), (2742986, -11), (2742993, 4), (2743202, 13), (2743188, 52), (2742090, -5), (2742097, -11), (2741964, -13), (2741985, 2), (2742153, -13), (2742180, 26), (2742162, -13), (2743650, -5), (2743636, 13), (2743497, 2), (2743524, -13), (2743506, 11), (2743692, 26), (2743713, -13), (2734922, 13), (2734929, 13), (2734796, -13), (2734817, -13), (2734985, 26), (2735012, -52), (2734994, 26), (2733900, 11), (2733921, 11), (2733770, -5), (2733777, -5), (2733986, 13), (2733972, 13), (2735433, 2), (2735460, -4), (2735442, 2), (2735330, -11), (2735316, -11), (2735498, 13), (2735505, 13), (2747234, 13), (2747220, -26), (2747081, -13), (2747108, 26), (2747090, -13), (2747276, -52), (2747297, -13), (2746185, 11), (2746212, -13), (2746194, 2), (2746082, -2), (2746068, 13), (2746250, 4), (2746257, -11), (2747724, -13), (2747745, 5), (2747594, -11), (2747601, -5), (2747810, -11), (2747796, 13)]
private def tree_out : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6), (2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44), (2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26), (2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13), (2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52), (2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11), (2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13), (2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6), (2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26), (2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26), (2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11), (2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]

private theorem tree_left : tree_in.filter (fun r : ℕ × ℤ => decide (r.1 < 2720517)) = treeL_in := by
  decide +kernel

private theorem tree_right : tree_in.filter (fun r : ℕ × ℤ => !decide (r.1 < 2720517)) = treeR_in := by
  decide +kernel

private theorem tree_join : tree_out = treeL_out ++ treeR_out := rfl

section
attribute [local irreducible] tree_in tree_out treeL_in treeL_out treeR_in treeR_out

private theorem tree_perm : tree_in.Perm tree_out := by
  have hp := List.filter_append_perm (fun r : ℕ × ℤ => decide (r.1 < 2720517)) tree_in
  rw [tree_left, tree_right] at hp
  rw [tree_join]
  exact hp.symm.trans (treeL_perm.append treeR_perm)

end

theorem mapped_perm : ((colorSourceBlock 50).map exchangeRecord).Perm (colorSourceBlock 41) := by
  rw [FCP.BFSSFixed52ExchangeChunks.B050.source_eq, FCP.BFSSFixed52ExchangeChunks.B050.map_eq, FCP.BFSSFixed52ExchangeChunks.B041.source_eq]
  exact tree_perm

#print axioms mapped_perm

theorem block_transport (m : Occupation) :
    recordSum (exchangeMask m).val (colorSourceBlock 41) =
      exchangeSign m * recordSum m.val (colorSourceBlock 50) := by
  have hb : ∀ r ∈ colorSourceBlock 50, r.1 < 2 ^ 24 := by
    rw [FCP.BFSSFixed52ExchangeChunks.B050.source_eq]
    exact FCP.BFSSFixed52ExchangeChunks.B050.source_bounded
  calc
    _ = recordSum (exchangeMask m).val ((colorSourceBlock 50).map exchangeRecord) :=
      (recordSum_perm_color _ mapped_perm).symm
    _ = _ := exchangeRecord_sum _ hb m

#print axioms block_transport

end FCP.BFSSFixed52ExchangeChunks.T050
