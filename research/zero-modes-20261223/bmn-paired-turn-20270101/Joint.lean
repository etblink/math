import FockSources
namespace FCP.BMNFinite
noncomputable section
open FCP.BFSSSU2GaugeG1A FCP.BFSSFermionF1 FCP.BFSSFermionF2 OAI.BFSSQuantum
def modeIndex (m : Mode) : Fin 24 := colorModeEquiv (m.2,m.1)
def pairedD (p : Index) : Op := Real.sqrt 2 • pairedTheta p.2 p.1
def parity24 : Op := occupationParity (creator ∘ modeIndex) (annihilator ∘ modeIndex)

theorem scale_cancel (T : Op) :
    Real.sqrt 2 • (((Real.sqrt 2 / 2 : ℝ) : ℂ) • T) = T := by
  rw [← smul_assoc,Complex.real_smul, ← Complex.ofReal_mul, ← mul_div_assoc,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem paired_even (m : Mode) :
    pairedD (m.1,evenSpin m.2) = creator (modeIndex m) + annihilator (modeIndex m) := by
  have h : ∀ j : Fin 8, evenSpin j = spinPairEquiv.symm (j,0) := by decide
  change Real.sqrt 2 • pairedTheta (evenSpin m.2) m.1 = _
  rw [h,pairedTheta_even,majorana0,scale_cancel]
  rfl

theorem paired_odd (m : Mode) :
    pairedD (m.1,oddSpin m.2) = Complex.I • (creator (modeIndex m) - annihilator (modeIndex m)) := by
  have h : ∀ j : Fin 8, oddSpin j = spinPairEquiv.symm (j,1) := by decide
  change Real.sqrt 2 • pairedTheta (oddSpin m.2) m.1 = _
  rw [h,pairedTheta_odd,majorana1,scale_cancel]
  simp [modeIndex,star_smul,creator_adjoint,sub_eq_add_neg]
  exact neg_smul Complex.I (annihilator (modeIndex m))

theorem paired_volume : volume pairedD = parity24 := by
  apply volume_occupation pairedD (creator ∘ modeIndex) (annihilator ∘ modeIndex)
  · exact fun m => creator_sq _
  · exact fun m => annihilator_sq _
  · intro m
    rw [add_comm]
    exact creator_annihilator_car _
  · exact paired_even
  · exact paired_odd

theorem paired_turn (M : AlgebraData 2) (ht : M.theta = pairedTheta)
    (i j : Fin 9) (h : i < j) : sourceSpin M i j (2*Real.pi) = parity24 := by
  have hd : sourceMajorana M = pairedD := by
    funext p
    simp only [sourceMajorana,normal,theta,ht,pairedD]
  rw [sourceSpin_full M i j h,hd,paired_volume]

#print axioms paired_even
#print axioms paired_odd
#print axioms paired_volume
#print axioms paired_turn
end
end FCP.BMNFinite
namespace FCP.BMNFinite
noncomputable section
open FCP.BFSSFermionF1 OAI.BFSSQuantum OAI.Laughlin.Fock OAI.ContinuumCoulomb.HubbardGlobal
def ket (S : Finset (Fin 24)) : Fermion 2 :=
  fockBFSSUnitary (fockCoordinates 23 (fockBasis 23 S))

theorem number_ket (i : Fin 24) (S : Finset (Fin 24)) :
    creator i (annihilator i (ket S)) = if i ∈ S then ket S else 0 := by
  have aux (T : FockCoordinateSpace 23 →L[ℂ] FockCoordinateSpace 23) (x : FockCoordinateSpace 23) :
      onBFSS T (fockBFSSUnitary x) = fockBFSSUnitary (T x) := by
    change fockBFSSUnitary (T (fockBFSSUnitary.symm (fockBFSSUnitary x))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  unfold creator annihilator ket
  rw [aux,aux,fockOperator_coordinates,fockOperator_coordinates]
  have h : create i (annihilate i (fockBasis 23 S)) = _ := number_basis i S
  rw [h]
  split <;> simp

def zOp (i : Fin 24) := modeZ (creator i) (annihilator i)
theorem z_ket (i : Fin 24) (S : Finset (Fin 24)) :
    zOp i (ket S) = (if i ∈ S then (-1 : ℂ) else 1) • ket S := by
  change ket S - (2 : ℂ) • creator i (annihilator i (ket S)) = _
  rw [number_ket]
  split <;> simp [two_smul]

theorem word_ket (L : List (Fin 24)) (S : Finset (Fin 24)) :
    word zOp L (ket S) = ((L.map fun i => if i ∈ S then (-1 : ℂ) else 1).prod) • ket S := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [word_cons, mul_apply_eq_comp]
    rw [ih,map_smul,z_ket,smul_smul,mul_comm (_ : ℂ) (_ : ℂ),List.map_cons,List.prod_cons]

theorem parity_ket (S : Finset (Fin 24)) :
    parity24 (ket S) = ((-1 : ℂ)^S.card) • ket S := by
  have h : (modeList.map modeIndex).Perm (List.finRange 24) := by decide
  have hw : parity24 = word zOp (modeList.map modeIndex) := by
    unfold word
    rw [List.map_map]
    rfl
  rw [hw,word_ket,(h.map _).prod_eq]
  let f := fun i : Fin 24 => if i ∈ S then (-1 : ℂ) else 1
  have hf : ((List.finRange 24).map f).prod = ∏ i : Fin 24, f i := by
    rw [← List.prod_toFinset _ (List.nodup_finRange 24)]
    simp
  rw [hf]
  simp [f]
#print axioms number_ket
#print axioms parity_ket
end
end FCP.BMNFinite

namespace FCP.BMNFinite
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A
theorem turn_ket (M : AlgebraData 2) (ht : M.theta = pairedTheta)
    (i j : Fin 9) (h : i < j) (S : Finset (Fin 24)) :
    sourceSpin M i j (2*Real.pi) (ket S) = ((-1 : ℂ)^S.card) • ket S := by
  rw [paired_turn M ht i j h, parity_ket]
#print axioms turn_ket
end FCP.BMNFinite
