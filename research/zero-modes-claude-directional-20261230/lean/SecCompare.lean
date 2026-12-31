import SecTables

/-! LOCAL CANDIDATE, not qualified. The section lists against the frozen rows.

`val_eqR`: lists with equal coefficients have equal values. `eqF`: the same comparison in a form that the kernel evaluates quickly. `agN1`, `agT1`, `agV`: the
comparisons for `ν`, `t`, `v`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.DirTables
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### The frozen rows -/
theorem val_keys (K : List (Ix × ℕ)) (hK : K.Nodup) (σ : Fin 3 → ℝ) : ∀ L : List MRow, (L.all fun r => K.elem (r.1, r.2.1) || decide (r.2.2 = 0)) = true →
    LineRule.val L σ = ∑ t ∈ K.toFinset, (coR L t.1 t.2 : ℝ) * sm t.1 (lit σ) * (σ 0 ^ 2) ^ t.2
  | [], _ => by unfold LineRule.val coR; simp
  | r :: L, h => by
    have h' : ((K.elem (r.1, r.2.1) || decide (r.2.2 = 0)) && L.all fun r => K.elem (r.1, r.2.1) || decide (r.2.2 = 0)) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    have e : LineRule.val (r :: L) σ = (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ 0 ^ 2) ^ r.2.1 + LineRule.val L σ := by unfold LineRule.val; rw [List.map_cons, List.sum_cons]
    have c (t : Ix × ℕ) : coR (r :: L) t.1 t.2 = (if r.1 = t.1 ∧ r.2.1 = t.2 then r.2.2 else 0) + coR L t.1 t.2 := by unfold coR; rw [List.map_cons, List.sum_cons]
    rw [e, val_keys K hK σ L h'.2]; simp only [c, Rat.cast_add, add_mul, sum_add_distrib]; congr 1
    rcases h'.1 with m | z
    · have m' : (r.1, r.2.1) ∈ K.toFinset := List.mem_toFinset.mpr (List.elem_iff.mp m)
      rw [sum_eq_single (r.1, r.2.1) (fun t _ ht => by rw [ite_eq_right fun k => ht (Prod.ext k.1.symm k.2.symm)]; simp) (fun k => absurd m' k)]
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · have z := of_decide_eq_true z
      rw [z]; simp
theorem val_eqR {K : List (Ix × ℕ)} (hK : K.Nodup) {L L' : List MRow} (h : eqR K L L' = true) (σ : Fin 3 → ℝ) : LineRule.val L σ = LineRule.val L' σ := by
  unfold eqR at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rw [val_keys K hK σ L h.2.1, val_keys K hK σ L' h.2.2]
  exact sum_congr rfl fun t ht => by rw [of_decide_eq_true (List.all_eq_true.mp h.1 t (List.mem_toFinset.mp ht))]
/-! Faster forms of the comparison, for the kernel. -/
def kb (r : MRow) (t : Ix × ℕ) : Bool := Nat.beq r.1.1 t.1.1 && (Nat.beq r.1.2.1 t.1.2.1 && (Nat.beq r.1.2.2 t.1.2.2 && Nat.beq r.2.1 t.2))
theorem kb_iff (r : MRow) (t : Ix × ℕ) : kb r t = true ↔ (r.1 = t.1 ∧ r.2.1 = t.2) := by
  obtain ⟨⟨a, b, c⟩, p, q⟩ := r; obtain ⟨⟨a', b', c'⟩, p'⟩ := t
  unfold kb; simp only [Bool.and_eq_true, Nat.beq_eq, Prod.mk.injEq]; tauto
def coF (t : Ix × ℕ) : List MRow → ℚ
  | [] => 0
  | r :: L => bif kb r t then r.2.2 + coF t L else coF t L
theorem coF_eq (t : Ix × ℕ) : ∀ L : List MRow, coF t L = coR L t.1 t.2
  | [] => rfl
  | r :: L => by
    have e : coR (r :: L) t.1 t.2 = (if r.1 = t.1 ∧ r.2.1 = t.2 then r.2.2 else 0) + coR L t.1 t.2 := by unfold coR; rw [List.map_cons, List.sum_cons]
    rw [e]; unfold coF; rw [coF_eq t L]
    by_cases h : kb r t = true
    · rw [h, ite_eq_left ((kb_iff r t).mp h)]; rfl
    · rw [Bool.not_eq_true] at h
      rw [h, ite_eq_right (fun k => by rw [(kb_iff r t).mpr k] at h; exact Bool.noConfusion h), zero_add]; rfl
def inK (K : List (Ix × ℕ)) (L : List MRow) : Bool := L.all fun r => K.any (kb r) || decide (r.2.2 = 0)
theorem inK_eq {K : List (Ix × ℕ)} {L : List MRow} (h : inK K L = true) : (L.all fun r => K.elem (r.1, r.2.1) || decide (r.2.2 = 0)) = true := by
  refine List.all_eq_true.mpr fun r hr => ?_
  have k := List.all_eq_true.mp h r hr
  rw [Bool.or_eq_true] at k ⊢
  refine k.imp (fun k => ?_) id
  obtain ⟨t, ht, e⟩ := List.any_eq_true.mp k
  have e := (kb_iff r t).mp e
  rw [List.elem_iff, e.1, e.2]; exact ht
def eqF (K : List (Ix × ℕ)) (L L' : List MRow) : Bool := (K.all fun t => decide (coF t L = coF t L')) && (inK K L && inK K L')
theorem eqF_eqR {K : List (Ix × ℕ)} {L L' : List MRow} (h : eqF K L L' = true) : eqR K L L' = true := by
  unfold eqF at h; unfold eqR; rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  refine ⟨List.all_eq_true.mpr fun t ht => ?_, inK_eq h.2.1, inK_eq h.2.2⟩
  have k := of_decide_eq_true (List.all_eq_true.mp h.1 t ht)
  rw [coF_eq, coF_eq] at k; exact decide_eq_true k

/-- One left section against all right sections. -/
def agN1 (l r : ℕ × ℕ) : Bool := decide (keys ((l.2 + r.2) / 2)).Nodup && eqF (keys ((l.2 + r.2) / 2)) (nS l r) (nuRows l r)
def agT1 (l r : ℕ × ℕ) : Bool := decide (keys ((l.2 + r.2) / 2 + 1)).Nodup && eqF (keys ((l.2 + r.2) / 2 + 1)) (tS l r) (sclR 2 (tRows l r))
def agN (l : ℕ × ℕ) : Bool := secs.all (agN1 l)
def agT (l : ℕ × ℕ) : Bool := secs.all (agT1 l)
def agV (l : ℕ × ℕ) : Bool := secs.all fun r => eqS (mons ((l.2 + r.2 + 3) / 2)) (vS l r) (frzL (vRows l r))

#print axioms val_eqR
#print axioms eqF_eqR
end
end FCP.DirTables
