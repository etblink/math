import ArrayEval

/-! LOCAL CANDIDATE, not qualified. Expressions in the array operators, their meaning and their evaluation.

`Ex` has given arrays, contraction combinations and signed sums. `sem` is the family of integer arrays of an expression,
`vl` its stored value, `ok` the conjunction of all bound certificates. **`ex_rep`**: `ok` implies that `vl` stores `sem`.
`dt` is the inner product of two expressions; `store` keeps a value as a literal (evaluated by the kernel, checked again
when used). -/

set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open FCP.DigitArrays
open Finset

inductive Ex
  | b (i : ℕ) : Ex
  | o (L : List (ℤ × Fin 3 × Fin 3)) (e : Ex) : Ex
  | s (c : ℕ → ℤ) (e : Ex) (c' : ℕ → ℤ) (e' : Ex) : Ex

/-- Meaning, for given arrays `f`. -/
def sem (f : ℕ → ℕ → ℕ → ℤ) : Ex → ℕ → ℕ → ℤ
  | .b i, k => f i k
  | .o L e, k => opT L k (sem f e k)
  | .s c e c' e', k => fun j => c k * sem f e k j + c' k * sem f e' k j
/-- Value, for given stored arrays `F`. -/
def vl (F : ℕ → ℕ) (k : ℕ) : Ex → ℕ
  | .b i => F i
  | .o L e => ap L k (vl F k e)
  | .s c e c' e' => cb k [(c k, vl F k e), (c' k, vl F k e')]
/-- All bounds. -/
def ok (F : ℕ → ℕ) (k n : ℕ) : Ex → Bool
  | .b _ => true
  | .o L e => ok F k n e && (wL L k n && tg k n (ap L k (vl F k e)))
  | .s c e c' e' => ok F k n e && (ok F k n e' && (Nat.ble (Nat.mul (Nat.add (c k).natAbs (c' k).natAbs) (Nat.pow 2 n)) (Nat.pow 2 B) && tg k n (cb k [(c k, vl F k e), (c' k, vl F k e')])))

theorem ex_rep {f : ℕ → ℕ → ℕ → ℤ} {F : ℕ → ℕ} {k n : ℕ} (hk : k < 7) (hn : n < B) (hF : ∀ i, St k n (f i k) (F i)) : ∀ e : Ex, ok F k n e = true → St k n (sem f e k) (vl F k e)
  | .b i, _ => hF i
  | .o L e, h => by
    unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ap_rep hk (ex_rep hk hn hF e h.1) hn.le h.2.1 hn h.2.2
  | .s c e c' e', h => by
    unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have a := ex_rep hk hn hF e h.1
    have b := ex_rep hk hn hF e' h.2.1
    have r := cb_rep (V := [(c k, sem f e k), (c' k, sem f e' k)]) (L := [(c k, vl F k e), (c' k, vl F k e')]) (.cons a (.cons b .nil)) hn.le (by
      have w : lcW [(c k, vl F k e), (c' k, vl F k e')] = Nat.add (c k).natAbs (c' k).natAbs := by change (c k).natAbs + ((c' k).natAbs + 0) = _; rfl
      rw [w]; exact h.2.2.1) hn h.2.2.2
    refine rep_congr r fun j _ => ?_
    change c k * sem f e k j + c' k * sem f e' k j = c k * sem f e k j + (c' k * sem f e' k j + 0); ring

/-- A sum of arrays. -/
def dsum (k : ℕ) (u v : ℕ → ℤ) : ℤ := ∑ j ∈ range (DD (nn k)), u j * v j
/-- Inner product of a stored array and the reversal of another. -/
theorem st_dot {k n X Y : ℕ} {u v : ℕ → ℤ} (hk : k < 7) (hn : n ≤ 46) (hX : St k n u X) (hY : St k n v Y) : dsum k u v = dott k n X (rvv k Y) :=
  dott_rep hk hn hX (rvv_rev hk hY (Nat.pow_le_pow_right (by norm_num) (hn.trans (by decide)))) le_rfl le_rfl
theorem rev_dot {k n X Y : ℕ} {u v : ℕ → ℤ} (hk : k < 7) (hn : n ≤ 46) (hX : St k n u X) (hY : Rev k (2 ^ n) v Y) : dsum k u v = dott k n X Y := dott_rep hk hn hX hY le_rfl le_rfl

/-- The base: the seed only. -/
noncomputable def f₀ : ℕ → ℕ → ℕ → ℤ := fun _ => seedV
noncomputable def F₀ (k : ℕ) : ℕ → ℕ := fun _ => XX k
theorem st₀ {k n : ℕ} (hk : k < 7) (hn : 7 ≤ n) (i : ℕ) : St k n (f₀ i k) (F₀ k i) := rep_mono (seed_rep hk) (Nat.pow_le_pow_right (by norm_num) hn)

open Lean Elab Command Term Meta in
/-- `store n := t` adds `def n : ℕ := (the value of t)`. The value is computed by the kernel evaluator; nothing is claimed. -/
elab "store " n:ident " := " t:term : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  let some l := v.rawNatLit? | throwError "not a literal"
  addDecl <| .defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit l, hints := .abbrev, safety := .safe }

#print axioms ex_rep
#print axioms st_dot
end FCP.BlockArrays
