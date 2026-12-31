import SourceWords
import PointEval

/-! LOCAL CANDIDATE, not qualified. The joint certificate with eighteen representatives, in general form.

`secJ L M` is the sector of the seed certificate with the same active triangles, the same order and the same background; its tensor is
the one with the same representative number in the list `L`, its scale is `(7/den) ε g`: `g` the signed scale of the seed, `den = 7` for
the representatives 1 and 2 and `1` otherwise, `ε = -1` exactly for the sectors with flag `f`.
**`joint_of`**: if an array `v` has squared length `n`, the family `L` has squared length `c² n` and their inner product is `c n`, then the
family is `c v`, as a vector and at every configuration. The command `joint_data` writes the arrays in chunks and the tensors; it is not trusted. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open FCP.DigitArrays FCP.TensorTree FCP.SeedTensor FCP.TriangleData
open FCP.TriangleGauge (Cfg)
open FCP.TreeRecords (vecG ew')
open Finset

/-! ### The sectors with other tensors -/
/-- `7 / den`. -/
def d7 (r : ℕ) : ℤ := match r with | 1 => 1 | 2 => 1 | _ => 7
def eps (f : Bool) : ℤ := match f with | true => -1 | false => 1
def secJ (L : List T) (M : Mem) : Sec where
  g := Int.mul (d7 M.r) (Int.mul (eps M.f) M.g)
  as := M.js.zip ((SeedTensor.rp M.r).1.map (xor M.f))
  z := bg M.u
  t := L.getD M.r .z
def secsJ (L : List T) : List Sec := mems.map (secJ L)
/-- Tensors of the right depth. -/
def wfJ (L : List T) : Bool := (List.range 18).all fun r => wfb (SeedTensor.rp r).1.length (L.getD r .z)
theorem mems_r : (mems.all fun M => Nat.blt M.r 18) = true := by decide +kernel

theorem secJ_ok {L : List T} (w : wfJ L = true) {M : Mem} (h : M ∈ mems) : (secJ L M).ok := by
  have s := sec_ok h
  refine ⟨s.1, ?_⟩
  have e : (secJ L M).as.length = (SeedTensor.rp M.r).1.length := by
    change (sec M).as.length = _
    rw [← List.length_map (f := Prod.fst), sec_fst h]; exact (mem_spec h).2.1
  rw [e]
  have l : M.r < 18 := Nat.le_of_ble_eq_true (List.all_eq_true.mp mems_r M h)
  exact wfb_wf _ _ (List.all_eq_true.mp w M.r (List.mem_range.mpr l))
theorem secsJ_ok {L : List T} (w : wfJ L = true) : ∀ S ∈ secsJ L, S.ok := fun S hS => by
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hS; exact secJ_ok w hM
theorem secsJ_apart (L : List T) : (secsJ L).Pairwise fun S S' => ∃ k, oc (occ S.as S.z k) ≠ oc (occ S'.as S'.z k) := by
  have h := sectors_apart
  unfold sectors at h; rw [List.pairwise_map] at h
  unfold secsJ; rw [List.pairwise_map]; exact h
theorem secsJ_shape (L : List T) : ∀ S ∈ secsJ L, okS S = true ∧ (S.as.map Prod.fst).Nodup ∧ ∀ j ∈ S.as.map Prod.fst, S.z j = 0 := by
  intro S hS
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hS
  have := sectors_shape (sec M) (List.mem_map_of_mem hM)
  exact ⟨this.1, this.2⟩

/-- Squared length of the family. -/
def nJ (L : List T) : ℤ := ((secsJ L).map fun S => S.g * S.g * nrm S.t).sum

/-! ### A function on configurations and arrays -/
theorem gen_pt (F : Cfg → ℤ) (x : ℕ → ℕ → ℤ) (n : ℤ) (hF : ∑ z, F z * F z = n)
    (hx : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), x k j * x k j = n) (hc : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), F (cf k j) * x k j = n) :
    ∀ k < 7, ∀ j < DD (nn k), F (cf k j) = x k j := by
  let I : Finset (Σ _ : ℕ, ℕ) := (range 7).sigma fun k => range (DD (nn k))
  let c : (Σ _ : ℕ, ℕ) → Cfg := fun p => cf p.1 p.2
  have hi : Set.InjOn c I := fun p hp q hq e => by
    have hp := mem_sigma.mp hp; have hq := mem_sigma.mp hq
    obtain ⟨a, b⟩ := cf_inj (mem_range.mp hp.1) (mem_range.mp hq.1) (mem_range.mp hp.2) (mem_range.mp hq.2) e
    exact Sigma.ext a (heq_of_eq b)
  have s (g : ℕ → ℕ → ℤ) : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), g k j = ∑ p ∈ I, g p.1 p.2 := sum_sigma' _ _ _
  rw [s] at hx hc
  have hs : ∑ z ∈ I.image c, F z * F z = ∑ p ∈ I, F (c p) * F (c p) := sum_image hi
  have le : ∑ p ∈ I, F (c p) * F (c p) ≤ n := by
    rw [← hs, ← hF]; exact sum_le_univ_sum_of_nonneg fun z => mul_self_nonneg _
  have sq : ∑ p ∈ I, (x p.1 p.2 - F (c p)) * (x p.1 p.2 - F (c p)) ≤ 0 := by
    have : ∑ p ∈ I, (x p.1 p.2 - F (c p)) * (x p.1 p.2 - F (c p)) = n - 2 * n + ∑ p ∈ I, F (c p) * F (c p) := by
      rw [← hx]; nth_rw 2 [hx]; rw [← hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by change _ = _ - 2 * (F (c p) * _) + _; ring
    rw [this]; linarith
  intro k hk j hj
  have := (sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg _).mp (le_antisymm sq (sum_nonneg fun p _ => mul_self_nonneg _)) ⟨k, j⟩
    (mem_sigma.mpr ⟨mem_range.mpr hk, mem_range.mpr hj⟩)
  have := mul_self_eq_zero.mp this
  change x k j - F (cf k j) = 0 at this; linarith

/-- **The family is `c` times the array.** -/
theorem joint_of {L : List T} (w : wfJ L = true) (c n : ℤ) (v : ℕ → ℕ → ℤ) (hN : nJ L = c * c * n)
    (hx : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), v k j * v k j = n) (hc : ((secsJ L).map (crS v)).sum = c * n) :
    vecG ew' (fam (secsJ L)) = EV (fun _ => 1) (fun k j => c * v k j) ∧ ∀ k < 7, ∀ j < DD (nn k), fam (secsJ L) (cf k j) = c * v k j := by
  have h1 : ∑ z, fam (secsJ L) z * fam (secsJ L) z = c * c * n := (fam_norm _ (secsJ_ok w) (secsJ_apart L)).trans hN
  have h2 : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), (c * v k j) * (c * v k j) = c * c * n := by
    rw [← hx, mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h3 : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), fam (secsJ L) (cf k j) * (c * v k j) = c * c * n := by
    have := fam_cross v (secsJ L) (secsJ_shape L)
    rw [hc] at this
    rw [mul_assoc, ← this, mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  exact ⟨gen_seed _ _ _ h1 h2 h3 ew', gen_pt _ _ _ h1 h2 h3⟩

/-! ### Stored arrays -/
section Chk
variable (f : ℕ → ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℕ) (e : Ex) (X : ℕ → ℕ) (C : ℕ → List ℕ) (D : ℕ → ℤ)
def jw (k : ℕ) : ℕ := Nat.mul W (Nat.mul (nn k) (nn k))
/-- The array is the value of the expression, within the bounds. -/
def jV (k : ℕ) : Bool := ok (F k) k 40 e && Nat.beq (vl (F k) k e) (X k)
/-- The chunks give the array. -/
def jC (k : ℕ) : Bool := (small W (DD (nn k)) B (X k) && Nat.beq (asm (jw k) (C k)) (X k)) && (C k).all fun c => Nat.ble (Nat.succ c) (Nat.pow 2 (jw k))
def jSq (k : ℕ) : Bool := decide (dott k 40 (X k) (rvv k (X k)) = D k)
def lk (k j : ℕ) : ℤ := chd W (Nat.pow 2 B) (Nat.mul (nn k) (nn k)) (C k) j
end Chk

/-- **From the checks to the certificate.** -/
theorem joint_chk {f : ℕ → ℕ → ℕ → ℤ} {F : ℕ → ℕ → ℕ} {e : Ex} {X : ℕ → ℕ} {C : ℕ → List ℕ} {D : ℕ → ℤ} {L : List T} (c n : ℤ)
    (hF : ∀ k < 7, ∀ i, St k 40 (f i k) (F k i)) (hV : ∀ k < 7, jV F e X k = true) (hC : ∀ k < 7, jC X C k = true) (hD : ∀ k < 7, jSq X D k = true)
    (hn : D 0 + D 1 + D 2 + D 3 + D 4 + D 5 + D 6 = n) (w : wfJ L = true) (hN : nJ L = c * c * n) (hc : ((secsJ L).map (crS (lk C))).sum = c * n) :
    vecG ew' (fam (secsJ L)) = EV (fun _ => 1) (fun k j => c * sem f e k j) ∧ ∀ k < 7, ∀ j < DD (nn k), fam (secsJ L) (cf k j) = c * sem f e k j := by
  have r (k) (hk : k < 7) : St k 40 (sem f e k) (X k) := by
    have h := hV k hk; unfold jV at h; rw [Bool.and_eq_true] at h
    have := ex_rep hk (by decide : 40 < B) (hF k hk) e h.1
    rwa [Nat.eq_of_beq_eq_true h.2] at this
  have l (k) (hk : k < 7) (j) (hj : j < DD (nn k)) : lk C k j = sem f e k j := by
    have h := hC k hk; unfold jC at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have a : lk C k j = dcd W (2 ^ B) (X k) j := by
      unfold lk
      rw [← Nat.eq_of_beq_eq_true h.1.2]
      exact chd_eq (by decide) (Nat.mul_pos (nn_pos hk) (nn_pos hk)) (fun c hc => Nat.le_of_ble_eq_true (List.all_eq_true.mp h.2 c hc)) j
    rw [a]; exact rep_inj par le_rfl (by decide) (dec_rep (by decide) (by decide) h.1.1) (r k hk) hj
  have hx : ∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), sem f e k j * sem f e k j = n := by
    have q (k) (hk : k < 7) : ∑ j ∈ range (DD (nn k)), sem f e k j * sem f e k j = D k := (st_dot hk (by decide) (r k hk) (r k hk)).trans (of_decide_eq_true (hD k hk))
    rw [sum_congr rfl fun k hk => q k (mem_range.mp hk), ← hn]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  have hc' : ((secsJ L).map (crS (sem f e))).sum = c * n := by
    rw [← hc, ← fam_cross _ (secsJ L) (secsJ_shape L), ← fam_cross _ (secsJ L) (secsJ_shape L)]
    exact sum_congr rfl fun k hk => sum_congr rfl fun j hj => by rw [l k (mem_range.mp hk) j (mem_range.mp hj)]
  exact joint_of w c n _ hN hx hc'

/-- The six stored arrays of the `H₃` source as a base. -/
noncomputable def fU : ℕ → ℕ → ℕ → ℤ | 0 => uV 0 1 | 1 => uV 0 2 | 2 => uV 1 0 | 3 => uV 1 2 | 4 => uV 2 0 | _ => uV 2 1
noncomputable def FU (k : ℕ) : ℕ → ℕ | 0 => UL 0 1 k | 1 => UL 0 2 k | 2 => UL 1 0 k | 3 => UL 1 2 k | 4 => UL 2 0 k | _ => UL 2 1 k
theorem stU {k : ℕ} (hk : k < 7) (i : ℕ) : St k 40 (fU i k) (FU k i) := by
  have u (c d : Fin 3) (n : c ≠ d) : St k 40 (uV c.val d.val k) (UL c.val d.val k) := rep_mono (u_rep n hk) (Nat.pow_le_pow_right (by norm_num) (by decide))
  match i with
  | 0 => exact u 0 1 (by decide)
  | 1 => exact u 0 2 (by decide)
  | 2 => exact u 1 0 (by decide)
  | 3 => exact u 1 2 (by decide)
  | 4 => exact u 2 0 (by decide)
  | _ + 5 => exact u 2 1 (by decide)

/-! ### The data -/
/-- Positions of the entries of the tensor of a sector. -/
def tpos (M : Mem) : ℕ × List ℕ :=
  let S := sec M
  let N := nn (bk S)
  let p := base N (pat S) + ((List.finRange 8).map fun j => rks (S.z j) * sd N (pat S) j).sum
  (bk S, (S.as.map fun a => sd N (pat S) a.1).foldl (fun ps d => ps.flatMap fun p => [p, p + d, p + 2 * d]) [p])
/-- A tree from the list of its `3^n` leaves. -/
def tree (a : Array ℤ) : ℕ → ℕ → T
  | 0, i => if a[i]! = 0 then .z else .l a[i]!
  | n + 1, i => match tree a n (3 * i), tree a n (3 * i + 1), tree a n (3 * i + 2) with
    | .z, .z, .z => .z
    | p, q, r => .n p q r
/-- Leaves in order, zeros included. -/
def flat : ℕ → T → List ℤ
  | 0, .l v => [v]
  | 0, _ => [0]
  | n + 1, .n a b c => flat n a ++ flat n b ++ flat n c
  | n + 1, _ => List.replicate (3 ^ (n + 1)) 0

open Lean Elab Command Term Meta in
/-- `joint_data c := F, e` writes `x0 … x6`, `c0 … c6`, `s0 … s6`, `trees` for the expression `e` over the stored arrays `F`:
the entries of the tensors are `c · den · ε · v / g` in the first sector of each representative. Not trusted. -/
elab "joint_data " c:term " := " F:term ", " e:term : command => liftTermElabM do
  let ns ← getCurrNamespace
  let nat := Lean.mkConst ``Nat
  let int := Lean.mkConst ``Int
  let ev (t : Expr) : TermElabM Nat := do
    let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) t)
    let some l := v.rawNatLit? | throwError "not a literal"
    return l
  let elabT (t : TSyntax `term) (ty : Expr) : TermElabM Expr := do
    let e ← elabTermEnsuringType t ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let Fe ← elabT F (← mkArrow nat (← mkArrow nat nat))
  let ee ← elabT e (Lean.mkConst ``Ex)
  let ce ← elabT c int
  let cv ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) ce)
  let ca ← ev cv.appArg!
  let cz : Int := if cv.isAppOf ``Int.negSucc then -(ca : Int) - 1 else ca
  let list (ty : Expr) (xs : List Expr) : Expr := xs.foldr (mkApp3 (Lean.mkConst ``List.cons [.zero]) ty) (mkApp (Lean.mkConst ``List.nil [.zero]) ty)
  let intE (v : Int) : Expr := match v with | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n) | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)
  let add (s : String) (ty v : Expr) : TermElabM Unit := addDecl <| .defnDecl { name := ns ++ Name.mkSimple s, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  let mut arr : Array (Array Int) := #[]
  for k in [0:7] do
    let ke := mkNatLit k
    let l ← ev (mkApp3 (Lean.mkConst ``vl) (mkApp Fe ke) ke ee)
    let m := nn k * nn k
    let mut cs : Array Nat := #[]
    let mut a : Array Int := #[]
    let mut x := l
    let mut sq : Int := 0
    for _ in [0:m] do
      let mut c := x % 2 ^ (W * m)
      cs := cs.push c
      x := x >>> (W * m)
      for _ in [0:m] do
        let d : Int := ((c % 2 ^ W : Nat) : Int) - (2 ^ B : Nat)
        a := a.push d
        sq := sq + d * d
        c := c >>> W
    arr := arr.push a
    add s!"x{k}" nat (mkRawNatLit l)
    add s!"c{k}" (mkApp (Lean.mkConst ``List [.zero]) nat) (list nat (cs.toList.map mkRawNatLit))
    add s!"s{k}" int (intE sq)
  let mut ts : List Expr := []
  for r in [0:18] do
    let some M := mems.find? fun M => M.r = r | throwError "no sector"
    let (k, ps) := tpos M
    let den : Int := 7 / d7 r
    let mut a : Array Int := #[]
    for p in ps do
      let q := cz * den * eps M.f * (arr[k]!)[p]!
      if q % M.g != 0 then throwError "not integral"
      a := a.push (q / M.g)
    let rec toE : T → Expr
      | .z => Lean.mkConst ``T.z
      | .l v => mkApp (Lean.mkConst ``T.l) (intE v)
      | .n a b c => mkApp3 (Lean.mkConst ``T.n) (toE a) (toE b) (toE c)
    add s!"t{r}" (Lean.mkConst ``T) (toE (tree a M.js.length 0))
    ts := Lean.mkConst (ns ++ Name.mkSimple s!"t{r}") :: ts
  add "trees" (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``T)) (list (Lean.mkConst ``T) ts.reverse)

#print axioms joint_of
#print axioms joint_chk
end FCP.BlockArrays
