import SeedCompare

/-! LOCAL CANDIDATE, not qualified. Even moments of the literal field at integer diagonal points.

`moment`: for integers `X` and any power `p`, `‖(Σ_x X_x K_x)^p s‖² = 4^p (Σ_sectors g² ‖hop^p R‖²) / 8072064`, with `K_x`
the literal contractions at `(8,0)`, `(7,1)`, `(0,2)` and `s` the literal seed.
`point_table a b c n` evaluates the 18 representatives: every tree `hop^k R`, `k ≤ n`, is written as a term and each
step is proved by reflexivity in the kernel. The command is not trusted. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace FCP.PointPowers
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier
open FCP.TensorTree FCP.TriangleGauge FCP.TreeRecords FCP.TriangleData FCP.SeedTensor
open Finset

noncomputable section
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

section Generic
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
/-- Iterates of a map that is homogeneous and moves `v F` to `2 v (L F)`. -/
theorem iter_scale {A : Type*} (D : W → W) (L : A → A) (v : A → W) (hs : ∀ (r : ℝ) w, D (r • w) = r • D w) (h : ∀ F, D (v F) = (2 : ℝ) • v (L F))
    (r : ℝ) (F : A) (p : ℕ) : D^[p] (r • v F) = (r * 2 ^ p) • v (L^[p] F) := by
  induction p with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ p ih => rw [Function.iterate_succ_apply', ih, hs, h, Function.iterate_succ_apply', smul_smul, pow_succ, mul_assoc]
theorem real_pull (A : W →L[ℂ] W) (r c : ℝ) (w : W) : c • A (r • w) = r • c • A w := by
  rw [← Complex.coe_smul r w, map_smul, Complex.coe_smul, smul_comm]
theorem cast_sum (A : Fin 3 → W) (X : Fin 3 → ℤ) (u : W) (h : ∑ x, (X x : ℂ) • A x = (2 : ℂ) • u) : ∑ x, (X x : ℝ) • A x = (2 : ℝ) • u := by
  have : ∀ (n : ℤ) (w : W), (n : ℝ) • w = (n : ℂ) • w := fun n w => by rw [← Complex.coe_smul]; push_cast; rfl
  simp only [this, h]; rw [← Complex.coe_smul (2 : ℝ)]; push_cast; rfl
/-- `Σ_x X_x A_x`. -/
def comb (A : Fin 3 → W →L[ℂ] W) (X : Fin 3 → ℝ) (w : W) : W := ∑ x, X x • A x w
theorem comb_smul (A : Fin 3 → W →L[ℂ] W) (X : Fin 3 → ℝ) (r : ℝ) (w : W) : comb A X (r • w) = r • comb A X w := by
  unfold comb; rw [smul_sum]; exact sum_congr rfl fun x _ => real_pull (A x) r (X x) w
theorem norm_scale (r : ℝ) (w : W) : ‖r • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
end Generic

/-- The literal diagonal field, without `1/√2`. -/
def fieldK (X : Fin 3 → ℝ) (w : Fermion 2) : Fermion 2 := comb (fun x => originalTrialK pairedAlgebraData x (sp x)) X w

theorem fieldK_smul (X : Fin 3 → ℝ) (r : ℝ) (w : Fermion 2) : fieldK X (r • w) = r • fieldK X w := comb_smul _ X r w
theorem fieldK_vec (X : Fin 3 → ℤ) (F : Cfg → ℤ) : fieldK (fun x => (X x : ℝ)) (vecG ew' F) = (2 : ℝ) • vecG ew' (opL X F) :=
  cast_sum (fun x => originalTrialK pairedAlgebraData x (sp x) (vecG ew' F)) X _ (vec_field X F)

theorem seed_family : s₀ = (1 / Real.sqrt 8072064 : ℝ) • vecG ew' (fam sectors) := by
  unfold FCP.BFSSFixed52Independent.originalFixed52Seed
  rw [FCP.SeedCompare.seed_binding, vec_carrier]

/-- Total of the representatives. -/
def total (f : ℕ → ℤ) : ℤ := (mems.map fun M => M.g * M.g * f M.r).sum

theorem reps_norm (X : Fin 3 → ℤ) (p : ℕ) {M : Mem} (h : M ∈ mems) :
    nrm ((hop (X 0) (X 1) (X 2) ((sec M).as.map Prod.snd))^[p] (sec M).t) = nrm ((hop (X 0) (X 1) (X 2) (rp M.r).1)^[p] (rp M.r).2) := by
  rw [sec_snd h]
  change nrm ((hop (X 0) (X 1) (X 2) ((rp M.r).1.map (xor M.f)))^[p] (rp M.r).2) = _
  cases M.f
  · rw [show (xor false) = id from funext Bool.false_xor, List.map_id]
  · rw [show (xor true) = (!·) from funext Bool.true_xor]; exact nrm_not _ _ _ _ _ _

/-- **Powers of the literal field on the literal seed.** -/
theorem moment (X : Fin 3 → ℤ) (p : ℕ) :
    ‖(fieldK fun x => (X x : ℝ))^[p] s₀‖ ^ 2 = 4 ^ p * (total fun r => nrm ((hop (X 0) (X 1) (X 2) (rp r).1)^[p] (rp r).2) : ℤ) / 8072064 := by
  rw [seed_family, iter_scale (fieldK fun x => (X x : ℝ)) (opL X) (vecG ew') (fieldK_smul _) (fieldK_vec X), norm_scale, vec_norm',
    family_norm X p sectors sectors_ok sectors_apart]
  have e : (sectors.map fun S => S.g * S.g * nrm ((hop (X 0) (X 1) (X 2) (S.as.map Prod.snd))^[p] S.t)).sum =
      total fun r => nrm ((hop (X 0) (X 1) (X 2) (rp r).1)^[p] (rp r).2) := by
    unfold sectors total; rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun M hM => congrArg (M.g * M.g * ·) (reps_norm X p hM))
  rw [e, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm p 2, pow_mul]; norm_num; ring
end

/-! ### Tables -/

/-- `vs` lists the squared lengths of `t, hop t, hop² t, …`. -/
def Good (a b c : ℤ) (pt : List Bool) : T → List ℤ → Prop
  | _, [] => True
  | t, v :: vs => nrm t = v ∧ Good a b c pt (hop a b c pt t) vs
theorem good_nil (a b c : ℤ) (pt : List Bool) (t : T) : Good a b c pt t [] := trivial
theorem good_cons (a b c : ℤ) (pt : List Bool) (t t' : T) (v : ℤ) (vs : List ℤ) (h : nrm t = v) (h' : hop a b c pt t = t') (g : Good a b c pt t' vs) :
    Good a b c pt t (v :: vs) := ⟨h, h'.symm ▸ g⟩
theorem good_last (a b c : ℤ) (pt : List Bool) (t : T) (v : ℤ) (h : nrm t = v) : Good a b c pt t [v] := ⟨h, trivial⟩
theorem good_get {a b c : ℤ} {pt : List Bool} : ∀ (vs : List ℤ) (t : T), Good a b c pt t vs → ∀ p, p < vs.length → nrm ((hop a b c pt)^[p] t) = vs.getD p 0
  | [], _, _, p, h => absurd h (Nat.not_lt_zero p)
  | _ :: _, _, g, 0, _ => g.1
  | _ :: vs, _, g, p + 1, h => good_get vs _ g.2 p (Nat.lt_of_succ_lt_succ h)

def Goods (a b c : ℤ) (n : ℕ) : List (List Bool × T) → List (List ℤ) → Prop
  | [], [] => True
  | r :: L, v :: V => (Good a b c r.1 r.2 v ∧ v.length = n) ∧ Goods a b c n L V
  | _, _ => False
theorem goods_get {a b c : ℤ} {n : ℕ} : ∀ (L : List (List Bool × T)) (V : List (List ℤ)), Goods a b c n L V → ∀ r, r < L.length → ∀ p < n,
    nrm ((hop a b c (L.getD r ([], .z)).1)^[p] (L.getD r ([], .z)).2) = (V.getD r []).getD p 0
  | [], _, _, r, h, _, _ => absurd h (Nat.not_lt_zero r)
  | _ :: _, [], g, _, _, _, _ => g.elim
  | _ :: L, v :: V, g, 0, _, p, hp => good_get v _ g.1.1 p (by rw [g.1.2]; exact hp)
  | _ :: L, v :: V, g, r + 1, h, p, hp => goods_get L V g.2 r (Nat.lt_of_succ_lt_succ h) p hp

theorem mems_rep : (mems.all fun M => Nat.ble (Nat.succ M.r) reps.length) = true := by decide +kernel
theorem total_table {a b c : ℤ} {n : ℕ} {V : List (List ℤ)} (g : Goods a b c n reps V) {p : ℕ} (hp : p < n) :
    (total fun r => nrm ((hop a b c (rp r).1)^[p] (rp r).2)) = total fun r => (V.getD r []).getD p 0 := by
  unfold total
  refine congrArg List.sum (List.map_congr_left fun M hM => congrArg (M.g * M.g * ·) ?_)
  exact goods_get reps V g M.r (Nat.le_of_ble_eq_true (List.all_eq_true.mp mems_rep M hM)) p hp

theorem goods_nil (a b c : ℤ) (n : ℕ) : Goods a b c n [] [] := trivial
theorem goods_cons (a b c : ℤ) (n : ℕ) (r : List Bool × T) (L : List (List Bool × T)) (v : List ℤ) (V : List (List ℤ)) (h : Good a b c r.1 r.2 v) (h' : v.length = n)
    (g : Goods a b c n L V) : Goods a b c n (r :: L) (v :: V) := ⟨⟨h, h'⟩, g⟩

open Lean Elab Command Meta in
/-- `point_table a b c n` adds `vals_abc` and `goods_abc : Goods a b c (n+1) reps vals_abc` in the current namespace. -/
elab "point_table" a:num b:num c:num n:num : command => liftTermElabM do
  let int (z : Int) : Expr := match z with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let rec tr (t : T) : Expr := match t with
    | .z => mkConst ``T.z
    | .l v => mkApp (mkConst ``T.l) (int v)
    | .n a b c => mkApp3 (mkConst ``T.n) (tr a) (tr b) (tr c)
  let zt := mkConst ``Int
  let lz := mkApp (mkConst ``List [.zero]) zt
  let list (t : Expr) (xs : List Expr) : Expr :=
    xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)
  let ns ← getCurrNamespace
  let (A, B, C) := ((a.getNat : Int), (b.getNat : Int), (c.getNat : Int))
  let tag := s!"{a.getNat}{b.getNat}{c.getNat}"
  let abc := #[int A, int B, int C]
  let tT := mkConst ``T
  let N := mkRawNatLit (n.getNat + 1)
  let pr := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Bool)) tT
  let mut rows : List (Expr × List Int × Name) := []
  for i in [0:reps.length] do
    let (pt, t0) := reps.getD i ([], .z)
    let pE := list (mkConst ``Bool) (pt.map fun b => mkConst (if b then ``Bool.true else ``Bool.false))
    let nm (k : Nat) (s : String) := ns ++ Name.mkSimple s!"{s}{tag}_{i}_{k}"
    let mut ts : List T := [t0]
    for _ in [0:n.getNat] do ts := (hop A B C pt (ts.headD .z)) :: ts
    let ar := ts.reverse.toArray
    for k in [0:n.getNat + 1] do
      let v : Expr := if k = 0 then mkConst (`FCP.TriangleData ++ Name.mkSimple s!"r{i}") else tr (ar.getD k .z)
      addDecl <| .defnDecl { name := nm k "t", levelParams := [], type := tT, value := v, hints := .abbrev, safety := .safe }
      let q := int (nrm (ar.getD k .z))
      addDecl <| .thmDecl { name := nm k "v", levelParams := [], type := mkApp3 (mkConst ``Eq [.succ .zero]) zt (mkApp (mkConst ``nrm) (mkConst (nm k "t"))) q, value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) zt q }
      if k > 0 then
        addDecl <| .thmDecl { name := nm k "h", levelParams := [], type := mkApp3 (mkConst ``Eq [.succ .zero]) tT (mkAppN (mkConst ``FCP.TensorTree.hop) (abc ++ #[pE, mkConst (nm (k - 1) "t")])) (mkConst (nm k "t")), value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) tT (mkConst (nm k "t")) }
    let vs := ar.toList.map nrm
    let last := n.getNat
    let mut g := mkAppN (mkConst ``good_last) (abc ++ #[pE, mkConst (nm last "t"), int (nrm (ar.getD last .z)), mkConst (nm last "v")])
    for j in [0:last] do
      let k := last - 1 - j
      g := mkAppN (mkConst ``good_cons) (abc ++ #[pE, mkConst (nm k "t"), mkConst (nm (k + 1) "t"), int (nrm (ar.getD k .z)), list zt ((vs.drop (k + 1)).map int), mkConst (nm k "v"), mkConst (nm (k + 1) "h"), g])
    let gn := ns ++ Name.mkSimple s!"g{tag}_{i}"
    addDecl <| .thmDecl { name := gn, levelParams := [], type := mkAppN (mkConst ``Good) (abc ++ #[pE, mkConst (nm 0 "t"), list zt (vs.map int)]), value := g }
    let rE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Bool)) tT pE (mkConst (`FCP.TriangleData ++ Name.mkSimple s!"r{i}"))
    rows := (rE, vs, gn) :: rows
  let mut L := mkApp (mkConst ``List.nil [.zero]) pr
  let mut V := mkApp (mkConst ``List.nil [.zero]) lz
  let mut p := mkAppN (mkConst ``goods_nil) (abc ++ #[N])
  for (rE, vs, gn) in rows do
    let vE := list zt (vs.map int)
    p := mkAppN (mkConst ``goods_cons) (abc ++ #[N, rE, L, vE, V, mkConst gn, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) N, p])
    L := mkApp3 (mkConst ``List.cons [.zero]) pr rE L
    V := mkApp3 (mkConst ``List.cons [.zero]) lz vE V
  let vn := ns ++ Name.mkSimple s!"vals_{tag}"
  addDecl <| .defnDecl { name := vn, levelParams := [], type := mkApp (mkConst ``List [.zero]) lz, value := V, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl { name := ns ++ Name.mkSimple s!"goods_{tag}", levelParams := [], type := mkAppN (mkConst ``Goods) (abc ++ #[N, mkConst ``reps, mkConst vn]), value := p }

#print axioms moment

end FCP.PointPowers
