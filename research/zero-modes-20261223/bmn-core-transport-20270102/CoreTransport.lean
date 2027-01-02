import RealBridge
namespace FCP.BMNMassCov
variable {I C X F V : Type*} [Fintype I] [DecidableEq I] [Fintype C]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V]
theorem core_transport (g : Axis → Matrix I I ℝ) (S : Matrix I I ℝ) (t : ℝ)
    (U : Module.End ℝ V) (q : C → I → Module.End ℝ V)
    (x : X → Axis → C → ℝ) (P : X → X) (ev : X → F →ₗ[ℝ] V)
    (W : Module.End ℝ F) (M Q : I → Module.End ℝ F)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S)
    (hq : ∀ c b, U * q c b = column S (q c) b * U)
    (hp : ∀ y i c, x (P y) i c = pullCoord (rotation t) (fun k => x y k c) i)
    (hw : ∀ y f, ev y (W f) = U (ev (P y) f))
    (hm : ∀ a y f, ev y (M a f) = massColumn g (x y) q a (ev y f))
    (he : ∀ f h, (∀ y, ev y f = ev y h) → f = h)
    (hQ : ∀ a f, W (Q a f) = ∑ n, S n a • Q n (W f))
    (r : ℝ) (a : I) (f : F) :
    W (Q a f + r • M a f) = ∑ n, S n a • (Q n (W f) + r • M n (W f)) := by
  have H : W (M a f) = ∑ n, S n a • M n (W f) := by
    apply he
    intro y
    have hx : x (P y) = _ := funext fun i => funext fun c => hp y i c
    have h := congrArg (fun L : Module.End ℝ V => L (ev (P y) f))
      (source_style_mass_column g S q U t (x y) a hg hq)
    rw [hw, hm, hx, map_sum]
    simp only [map_smul, hm, hw, Module.End.mul_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at h ⊢
    exact h
  rw [map_add, map_smul, hQ, H, Finset.smul_sum]
  simp only [smul_add, Finset.sum_add_distrib, smul_comm r]
#print axioms core_transport
end FCP.BMNMassCov
