import DirEval

/-! LOCAL CANDIDATE, not qualified. The derivatives of `Φ` at a diagonal integer point, on arrays.

`dpV X j`: integer array of `∂_(sp j, j) Φ` at `X`, written with the operators of `phiV`. **`phi_base`**: the values of `Φ` at `X ± e_j` and `e_j` give
the derivative (a cubic polynomial), and the difference is `2 dpV`, by an identity in the ring of array operators. `dy`: derivative arrays of all cores
(**`cr_dy`**), with `Φ` included. `StA.cmk`: one check for a signed combination with level-dependent coefficients. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace FCP.BlockArrays
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.DigitArrays FCP.WardDiag FCP.LineRule FCP.ReducedTrial
open FCP.TriangleGauge (sp)
open FCP.CoreShape

theorem sumV_lin (N : ℕ) (L : List (ℕ × Mat)) (a b : ℤ) (v w : ℕ → ℤ) (j : ℕ) : sumV N L (fun i => a * v i + b * w i) j = a * sumV N L v j + b * sumV N L w j := by
  have r (row : List (ℕ × ℤ)) (x y : ℕ → ℤ) : rowV row (fun i => a * x i + b * y i) = a * rowV row x + b * rowV row y := by
    unfold rowV; induction row with
    | nil => simp
    | cons e row ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; ring
  unfold sumV; induction L with
  | nil => simp
  | cons e L ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; unfold lv; rw [r]; ring
/-- One contraction as a linear map. -/
def So (k : ℕ) (a b : ℕ) : Module.End ℤ (ℕ → ℤ) where
  toFun v := sumV (nn k) (lvs (nn k) (R a b k)) v
  map_add' v w := by
    funext j; have := sumV_lin (nn k) (lvs (nn k) (R a b k)) 1 1 v w j
    simp only [one_mul] at this; exact this
  map_smul' c v := by
    funext j; have := sumV_lin (nn k) (lvs (nn k) (R a b k)) c 0 v v j
    simp only [zero_mul, add_zero] at this; exact this
def Zo (X : Fin 3 → ℤ) (k : ℕ) : Module.End ℤ (ℕ → ℤ) := X 0 • So k 0 0 + X 1 • So k 1 1 + X 2 • So k 2 2
def Ao (X : Fin 3 → ℤ) (d c : Fin 3) (k : ℕ) : Module.End ℤ (ℕ → ℤ) := X d • So k c d - X c • So k d c
theorem zo_eq {k : ℕ} (hk : k < 7) (X : Fin 3 → ℤ) (v : ℕ → ℤ) : opT (zL X) k v = Zo X k v := by
  funext j; rw [opT_eq hk]; unfold zL Zo; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]; rfl
theorem ao_eq {k : ℕ} (hk : k < 7) (X : Fin 3 → ℤ) (d c : Fin 3) (v : ℕ → ℤ) : opT (aL X d c) k v = Ao X d c k v := by
  funext j; rw [opT_eq hk]; unfold aL Ao; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_mul, ← sub_eq_add_neg]; rfl
/-- The unit point. -/
def ue (j : Fin 3) : Fin 3 → ℤ := fun a => if a = j then 1 else 0
theorem ko_eq {k : ℕ} (hk : k < 7) (j : Fin 3) (v : ℕ → ℤ) : opT (kL j) k v = Zo (ue j) k v := by
  funext i; rw [opT_eq hk]; unfold kL Zo ue; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  fin_cases j <;> simp <;> rfl
theorem uX_ue (X : Fin 3 → ℤ) (j : Fin 3) (s : ℤ) (a : Fin 3) : uX X j (X j + s) a = X a + s * ue j a := by
  unfold uX ue; by_cases h : a = j
  · subst h; simp
  · simp [h]
theorem zo_up (X : Fin 3 → ℤ) (j : Fin 3) (k : ℕ) (s : ℤ) : Zo (uX X j (X j + s)) k = Zo X k + s • Zo (ue j) k := by
  unfold Zo; rw [uX_ue, uX_ue, uX_ue]; module
theorem ao_up (X : Fin 3 → ℤ) (j : Fin 3) (d c : Fin 3) (k : ℕ) (s : ℤ) : Ao (uX X j (X j + s)) d c k = Ao X d c k + s • Ao (ue j) d c k := by
  unfold Ao; rw [uX_ue, uX_ue]; module

abbrev ss3 (X : Fin 3 → ℤ) : ℤ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
theorem ss_up (X : Fin 3 → ℤ) (j : Fin 3) (s : ℤ) : ss3 (uX X j (X j + s)) = ss3 X + 2 * s * X j + s ^ 2 := by unfold ss3 uX; fin_cases j <;> simp [Function.update] <;> ring
theorem ss_ue (j : Fin 3) : ss3 (ue j) = 1 := by unfold ss3 ue; fin_cases j <;> simp
/-- `Φ` in the ring of array operators. -/
def Po (X : Fin 3 → ℤ) (k : ℕ) : Module.End ℤ (ℕ → ℤ) :=
  (40 * ss3 X) • Zo X k - Zo X k * Zo X k * Zo X k - (sq (un 1 0 k) • (Ao X 0 1 k * Ao X 0 1 k * Zo X k) + sq (un 2 0 k) • (Ao X 0 2 k * Ao X 0 2 k * Zo X k) + sq (un 2 1 k) • (Ao X 1 2 k * Ao X 1 2 k * Zo X k))
theorem po_eq {k : ℕ} (hk : k < 7) (X : Fin 3 → ℤ) (v : ℕ → ℕ → ℤ) : phiV X v k = Po X k (v k) := by
  funext j; unfold phiV Po ss3; simp only [zo_eq hk, ao_eq hk]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- One pair of colours in the derivative. -/
def dpQ (X : Fin 3 → ℤ) (j d c : Fin 3) (k i : ℕ) : ℤ :=
  opT (aL (ue j) d c) k (opT (aL X d c) k (opT (zL X) k (seedV k))) i +
    opT (aL X d c) k (fun t => opT (aL (ue j) d c) k (opT (zL X) k (seedV k)) t + opT (aL X d c) k (opT (kL j) k (seedV k)) t) i
/-- The part without the colour squares. -/
def dpZ (X : Fin 3 → ℤ) (j : Fin 3) (k i : ℕ) : ℤ :=
  (80 * X j * opT (zL X) k (seedV k) i + 40 * ss3 X * opT (kL j) k (seedV k) i) -
    (opT (kL j) k (opT (zL X) k (opT (zL X) k (seedV k))) i + opT (zL X) k (fun t => opT (kL j) k (opT (zL X) k (seedV k)) t + opT (zL X) k (opT (kL j) k (seedV k)) t) i)
/-- The array of the derivative. -/
def dpV (X : Fin 3 → ℤ) (j : Fin 3) (k i : ℕ) : ℤ :=
  dpZ X j k i - (sq (un 1 0 k) * dpQ X j 0 1 k i + (sq (un 2 0 k) * dpQ X j 0 2 k i + sq (un 2 1 k) * dpQ X j 1 2 k i))

theorem cube_id {A : Type*} [Ring A] (x e : A) : (x + e) * (x + e) * (x + e) - (x - e) * (x - e) * (x - e) - (2 : ℤ) • (e * e * e) = (2 : ℤ) • (e * x * x + x * (e * x + x * e)) := by noncomm_ring
theorem sq_id {A : Type*} [Ring A] (x e a b : A) : (a + b) * (a + b) * (x + e) - (a - b) * (a - b) * (x - e) - (2 : ℤ) • (b * b * e) = (2 : ℤ) • (b * a * x + a * (b * x + a * e)) := by noncomm_ring
/-- **The difference.** -/
theorem dp_diff (X : Fin 3 → ℤ) (j : Fin 3) {k : ℕ} (hk : k < 7) (i : ℕ) :
    phiV (uX X j (X j + 1)) seedV k i - phiV (uX X j (X j + -1)) seedV k i - 2 * phiV (ue j) seedV k i = 2 * dpV X j k i := by
  have fa (F G : ℕ → ℤ) : (fun t => F t + G t) = F + G := rfl
  have h : Po (uX X j (X j + 1)) k - Po (uX X j (X j + -1)) k - (2 : ℤ) • Po (ue j) k =
      (2 : ℤ) • (((80 * X j) • Zo X k + (40 * ss3 X) • Zo (ue j) k - (Zo (ue j) k * Zo X k * Zo X k + Zo X k * (Zo (ue j) k * Zo X k + Zo X k * Zo (ue j) k))) -
        (sq (un 1 0 k) • (Ao (ue j) 0 1 k * Ao X 0 1 k * Zo X k + Ao X 0 1 k * (Ao (ue j) 0 1 k * Zo X k + Ao X 0 1 k * Zo (ue j) k)) +
          (sq (un 2 0 k) • (Ao (ue j) 0 2 k * Ao X 0 2 k * Zo X k + Ao X 0 2 k * (Ao (ue j) 0 2 k * Zo X k + Ao X 0 2 k * Zo (ue j) k)) +
            sq (un 2 1 k) • (Ao (ue j) 1 2 k * Ao X 1 2 k * Zo X k + Ao X 1 2 k * (Ao (ue j) 1 2 k * Zo X k + Ao X 1 2 k * Zo (ue j) k))))) := by
    have y (x e : Module.End ℤ (ℕ → ℤ)) : x + (1 : ℤ) • e = x + e ∧ x + (-1 : ℤ) • e = x - e := ⟨by module, by module⟩
    unfold Po
    rw [zo_up, zo_up, ao_up, ao_up, ao_up, ao_up, ao_up, ao_up, ss_up, ss_up, ss_ue]
    simp only [(y _ _).1, (y _ _).2]
    generalize Zo X k = x; generalize Zo (ue j) k = e
    have c := cube_id x e
    have s1 := sq_id x e (Ao X 0 1 k) (Ao (ue j) 0 1 k)
    have s2 := sq_id x e (Ao X 0 2 k) (Ao (ue j) 0 2 k)
    have s3 := sq_id x e (Ao X 1 2 k) (Ao (ue j) 1 2 k)
    generalize sq (un 1 0 k) = q1 at *; generalize sq (un 2 0 k) = q2 at *; generalize sq (un 2 1 k) = q3 at *
    generalize ss3 X = r; generalize X j = m
    generalize (x + e) * (x + e) * (x + e) = c1 at *; generalize (x - e) * (x - e) * (x - e) = c2 at *; generalize e * e * e = c3 at *
    generalize (Ao X 0 1 k + Ao (ue j) 0 1 k) * (Ao X 0 1 k + Ao (ue j) 0 1 k) * (x + e) = a1 at *; generalize (Ao X 0 1 k - Ao (ue j) 0 1 k) * (Ao X 0 1 k - Ao (ue j) 0 1 k) * (x - e) = a2 at *
    generalize (Ao X 0 2 k + Ao (ue j) 0 2 k) * (Ao X 0 2 k + Ao (ue j) 0 2 k) * (x + e) = b1 at *; generalize (Ao X 0 2 k - Ao (ue j) 0 2 k) * (Ao X 0 2 k - Ao (ue j) 0 2 k) * (x - e) = b2 at *
    generalize (Ao X 1 2 k + Ao (ue j) 1 2 k) * (Ao X 1 2 k + Ao (ue j) 1 2 k) * (x + e) = d1 at *; generalize (Ao X 1 2 k - Ao (ue j) 1 2 k) * (Ao X 1 2 k - Ao (ue j) 1 2 k) * (x - e) = d2 at *
    have c1' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp c); have a1' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp s1); have b1' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp s2); have d1' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp s3)
    rw [c1', a1', b1', d1']; module
  have t := congrFun (LinearMap.congr_fun h (seedV k)) i
  rw [po_eq hk, po_eq hk, po_eq hk]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at t
  rw [t]
  unfold dpV dpZ dpQ; simp only [zo_eq hk, ao_eq hk, ko_eq hk, fa]

theorem phi_base (X : Fin 3 → ℤ) (j : Fin 3) : dP (crC (.Phi, 0)) (sp j, j) (Lp (rX X)) = av bs rN (cN (.Phi, 0)) (dpV X j) := by
  have c := cubic (f := fun σ => crC (.Phi, 0) (Lp σ)) (cr_mon (.Phi, 0)) (rX X) j
  have l := line (cr_growth (.Phi, 0)) (rX X) j
  rw [l.unique c]
  have e (z : ℤ) (s : ℝ) (hs : rX X j + s = z) : crC (.Phi, 0) (Lp (Function.update (rX X) j (rX X j + s))) = av bs rN (cN (.Phi, 0)) (phiV (uX X j z) seedV) := by
    rw [hs, upd_rX, cr_av]; rfl
  rw [e (X j + 1) 1 (by unfold rX; push_cast; ring), e (X j + -1) (-1) (by unfold rX; push_cast; ring), e1_rX, cr_av]
  have a : ca (.Phi, 0) (fun a => if a = j then 1 else 0) = phiV (ue j) seedV := rfl
  rw [a]
  have t := av_diff (B := bs) rN (cN (.Phi, 0)) (a := fun k i => if k < 7 then phiV (uX X j (X j + 1)) seedV k i else 0) (b := fun k i => if k < 7 then phiV (uX X j (X j + -1)) seedV k i else 0)
    (e := fun k i => if k < 7 then phiV (ue j) seedV k i else 0) (d := fun k i => if k < 7 then dpV X j k i else 0) fun k i => by
      by_cases hk : k < 7
      · simp only [ite_eq_left hk]; exact dp_diff X j hk i
      · simp only [ite_eq_right hk]; rfl
  have g (v : ℕ → ℕ → ℤ) : av bs rN (cN (.Phi, 0)) (fun k i => if k < 7 then v k i else 0) = av bs rN (cN (.Phi, 0)) v := av_congr _ _ fun k hk => funext fun i => ite_eq_left hk
  rw [g, g, g, g] at t; exact t

/-- Derivative arrays, all families. -/
def dy (f : Family) (X : Fin 3 → ℤ) (j : Fin 3) : ℕ → ℕ → ℕ → ℤ
  | 0 => match f with | .Phi => dpV X j | f => dA f X j
  | p + 1 => fun k i => opT (kL j) k (ca (f, p) X k) i + opT (zL X) k (dy f X j p k) i
theorem dy_dz {f : Family} (hf : f ≠ .Phi) (X : Fin 3 → ℤ) (j : Fin 3) : ∀ p, dy f X j p = dz f X j p
  | 0 => by cases f with
    | S => rfl
    | Phi => exact absurd rfl hf
    | H3 => rfl
  | p + 1 => by unfold dy dz; rw [dy_dz hf X j p]
/-- **Derivatives of the cores.** -/
theorem cr_dy (f : Family) (X : Fin 3 → ℤ) (j : Fin 3) (p : ℕ) : dP (crC (f, p)) (sp j, j) (Lp (rX X)) = av bs rN (cN (f, p)) (dy f X j p) := by
  by_cases hf : f = .Phi
  · subst hf
    induction p with
    | zero => exact phi_base X j
    | succ p ih => rw [cr_succ, cN_succ]; exact d_step KK_arr KK_KC X j rN (cN (.Phi, p)) (cr_growth (.Phi, p)) (cr_av (.Phi, p) X) ih
  · rw [dy_dz hf]; exact cr_dz hf X j p

/-! ### Checks -/
/-- `c v + c' v'`, coefficients by level. -/
def cmC (c c' : ℕ → ℤ) (A A' R : Ar) : Bool := al7 fun k => cmk1 k (c k) (c' k) (A k) (A' k) && Nat.beq (cb k [(c k, A k), (c' k, A' k)]) (R k)
theorem StA.cmk {v v' : ℕ → ℕ → ℤ} {A A' R : Ar} {c c' : ℕ → ℤ} (h : StA v A) (h' : StA v' A') (t : cmC c c' A A' R = true) : StA (fun k i => c k * v k i + c' k * v' k i) R := fun k hk => by
  have t := al7_get t k hk; rw [Bool.and_eq_true] at t
  exact beq_st (cm1 hk (h k hk) (h' k hk) t.1) t.2
theorem StA.cg {v v' : ℕ → ℕ → ℤ} {A : Ar} (h : StA v A) (e : ∀ k < 7, ∀ i, v' k i = v k i) : StA v' A := fun k hk => rep_congr (h k hk) fun i _ => e k hk i
/-- The sum in the inner bracket. -/
theorem StA.add1 {v v' : ℕ → ℕ → ℤ} {A A' R : Ar} (h : StA v A) (h' : StA v' A') (t : cmC (fun _ => 1) (fun _ => 1) A A' R = true) : StA (fun k i => v k i + v' k i) R :=
  (h.cmk h' t).cg fun k _ i => by rw [one_mul, one_mul]
/-- The derivative step for all families. -/
theorem StA.dyS {f : Family} {X : Fin 3 → ℤ} {j : Fin 3} {p : ℕ} {K D R : Ar} (hK : StA (fun k => opT (kL j) k (ca (f, p) X k)) K) (hD : StA (dy f X j p) D) (c : dC X K D R = true) : StA (dy f X j (p + 1)) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true, Bool.and_eq_true] at t
  refine rep_congr (beq_st (cm1 hk (hK k hk) (op1 hk (hD k hk) t.1) t.2.1) t.2.2) fun i _ => ?_
  change opT (kL j) k (ca (f, p) X k) i + opT (zL X) k (dy f X j p k) i = _; ring
theorem StA.dy0 {X : Fin 3 → ℤ} {j : Fin 3} {K : Ar} (hK : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) K) : StA (dy .S X j 1) K := by rw [dy_dz (by decide)]; exact hK.d0
theorem StA.dyH {X : Fin 3 → ℤ} {j : Fin 3} {R : Ar} (c : dhC X j R = true) : StA (dy .H3 X j 0) R := by rw [dy_dz (by decide)]; exact StA.dh c
/-- One pair of colours: `u = A_e (A z)`, `w = A (A_e z + A z_e)`. -/
theorem StA.dpq {X : Fin 3 → ℤ} {j : Fin 3} {d c : Fin 3} {Z1 ZE A1 B1 C1 S1 U1 W1 R : Ar} (h1 : StA (ca (.S, 1) X) Z1) (he : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) ZE)
    (a : opC (aL X d c) Z1 A1 = true) (b : opC (aL (ue j) d c) Z1 B1 = true) (g : opC (aL X d c) ZE C1 = true) (s : cmC (fun _ => 1) (fun _ => 1) B1 C1 S1 = true)
    (u : opC (aL (ue j) d c) A1 U1 = true) (w : opC (aL X d c) S1 W1 = true) (r : cmC (fun _ => 1) (fun _ => 1) U1 W1 R = true) : StA (dpQ X j d c) R :=
  ((h1.op a).op u).add1 (((h1.op b).add1 (he.op g) s).op w) r
/-- The part without colour squares, from the stored `K_j c_1`, `K_j c_2`. -/
theorem StA.dpz {X : Fin 3 → ℤ} {j : Fin 3} {Z1 ZE K1 K2 E3 S1 W1 T1 T2 R : Ar} (h1 : StA (ca (.S, 1) X) Z1) (he : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) ZE)
    (k1 : StA (fun k => opT (kL j) k (ca (.S, 1) X k)) K1) (k2 : StA (fun k => opT (kL j) k (ca (.S, 2) X k)) K2)
    (a : opC (zL X) ZE E3 = true) (s : cmC (fun _ => 1) (fun _ => 1) K1 E3 S1 = true) (w : opC (zL X) S1 W1 = true) (t1 : cmC (fun _ => 80 * X j) (fun _ => 40 * ss3 X) Z1 ZE T1 = true)
    (t2 : cmC (fun _ => 1) (fun _ => 1) K2 W1 T2 = true) (r : cmC (fun _ => 1) (fun _ => -1) T1 T2 R = true) : StA (dpZ X j) R :=
  ((h1.cmk he t1).cmk (k2.add1 ((k1.add1 (he.op a) s).op w) t2) r).cg fun k _ i => by
    unfold dpZ; rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; rfl
theorem StA.dp0 {X : Fin 3 → ℤ} {j : Fin 3} {Z Q1 Q2 Q3 T1 T2 R : Ar} (z : StA (dpZ X j) Z) (q1 : StA (dpQ X j 0 1) Q1) (q2 : StA (dpQ X j 0 2) Q2) (q3 : StA (dpQ X j 1 2) Q3)
    (a : cmC (fun k => sq (un 2 0 k)) (fun k => sq (un 2 1 k)) Q2 Q3 T1 = true) (b : cmC (fun k => sq (un 1 0 k)) (fun _ => 1) Q1 T1 T2 = true) (r : cmC (fun _ => 1) (fun _ => -1) Z T2 R = true) : StA (dy .Phi X j 0) R :=
  (z.cmk (q1.cmk (q2.cmk q3 a) b) r).cg fun k _ i => by
    change dpV X j k i = _; unfold dpV; ring

#print axioms phi_base
#print axioms cr_dy
#print axioms StA.dpq
#print axioms StA.dpz
#print axioms StA.dp0
end
end FCP.BlockArrays
