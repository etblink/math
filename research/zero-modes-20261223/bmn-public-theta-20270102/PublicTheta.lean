import CoreTransport
namespace FCP.BMNMassCov
variable {I C X F V : Type*} [Fintype I] [DecidableEq I] [Fintype C]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V]
theorem public_theta_transport (g : Axis → Matrix I I ℝ) (S : Matrix I I ℝ) (t : ℝ)
    (U : V →ₗ[ℝ] V) (q : C → I → F → F)
    (x : X → Axis → C → ℝ) (P : X → X) (ev : X → F →ₗ[ℝ] V)
    (W : Module.End ℝ F) (M Q : I → F → F)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S)
    (hq : ∀ c b f, W (q c b f) = ∑ n, S n b • q c n (W f))
    (hp : ∀ y i c, x (P y) i c = pullCoord (rotation t) (fun k => x y k c) i)
    (hw : ∀ y f, ev y (W f) = U (ev (P y) f))
    (hm : ∀ a y f, ev y (M a f) = ∑ c, ∑ b,
      massMatrix g (fun i => x y i c) b a • ev y (q c b f))
    (he : ∀ f h, (∀ y, ev y f = ev y h) → f = h)
    (hQ : ∀ a f, W (Q a f) = ∑ n, S n a • Q n (W f))
    (r : ℝ) (a : I) (f : F) :
    W (Q a f + r • M a f) = ∑ n, S n a • (Q n (W f) + r • M n (W f)) := by
  have H : W (M a f) = ∑ n, S n a • M n (W f) := by
    apply he
    intro y
    rw [hw, hm, map_sum, map_sum]
    have ht (c : C) (b : I) : U (ev (P y) (q c b f)) = ∑ n, S n b • ev y (q c n (W f)) := by
      rw [← hw, hq, map_sum]
      simp only [map_smul]
    simp only [map_sum, map_smul, ht, hm, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun n b => S n a • (massMatrix g (fun i => x y i c) b n • ev y (q c b (W f))))]
    apply Finset.sum_congr rfl
    intro b _
    have h := congrArg (fun L : Matrix I I ℝ => L b a)
      (plane_mass_intertwine g S t (fun i => x y i c) hg)
    change (S * massMatrix g _) b a = (massMatrix g _ * S) b a at h
    simp only [Matrix.mul_apply] at h
    simp only [smul_smul, ← Finset.sum_smul, hp]
    congr 1
    simpa only [mul_comm] using h
  rw [map_add, map_smul, hQ, H, Finset.smul_sum]
  simp only [smul_add, Finset.sum_add_distrib, smul_comm r]
#print axioms public_theta_transport
end FCP.BMNMassCov
