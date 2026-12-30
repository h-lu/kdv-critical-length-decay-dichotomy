module

public import KdvSolution.Proof.AngularFlow

/-!
# Continuous dependence at every fixed positive and negative time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x y : ℝ → E} {a b t : ℝ} {s u : Set ℝ}

omit [FiniteDimensional ℝ E] in
theorem fixed_cont {X : ℝ → E → E} {B S : Set E} {K : NNReal} (ht : 0 ≤ t)
    (hl : LipschitzOnWith K f B)
    (hd : ∀ z ∈ S, Tracks f (fun s => X s z) (Icc 0 t))
    (h0 : ∀ z ∈ S, X 0 z = z)
    (hb : ∀ z ∈ S, ∀ s ∈ Icc (0:ℝ) t, X s z ∈ B) : ContinuousOn (X t) S := by
  suffices LipschitzOnWith ⟨Real.exp ((K:ℝ)*t),(Real.exp_pos _).le⟩ (X t) S from
    this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he := (hd _ hx).bound (hd _ hy) hl (fun _ hs => hb _ hx _ hs)
    (fun _ hs => hb _ hy _ hs) (right_mem_Icc.mpr ht)
  rw [h0 _ hx,h0 _ hy,sub_zero,mul_comm (dist x y)] at he
  exact he

namespace NormalForm
variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}
variable {x y : Z N}

theorem Φ_cont_ball (hs : 0 ≤ s) (r : ℝ) : ContinuousOn (q.Φ s) (Metric.closedBall 0 r) := by
  obtain ⟨K,hK⟩ := ball_lipschitz q.k₃_smooth r
  apply fixed_cont hs hK (fun x _ => (q.Φ_path x).mono Icc_subset_Ici_self) (fun _ _ => q.Φ_zero _)
  intro z hz t ht
  rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
  exact (q.Φ_norm ht.1 z).trans hz

theorem Φ_cont (hs : 0 ≤ s) : Continuous (q.Φ s) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (q.Φ_cont_ball hs (‖z‖+1)).continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball,dist_zero_right]; linarith))

theorem Ψ_cont_sphere (s : ℝ) : ContinuousOn (q.Ψ s) (sphereM N) := by
  have hb (z) (hz : z ∈ sphereM N) (s : ℝ) : q.Ψ s z ∈ Metric.closedBall (0:Z N) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,q.Ψ_norm,sphere_norm.mp hz]
  rcases le_total 0 s with h|h
  · obtain ⟨K,hK⟩ := ball_lipschitz q.tangent_smooth 1
    exact fixed_cont h hK (fun z _ t _ => (q.Ψ_deriv z t).hasDerivWithinAt) (fun _ _ => q.Ψ_zero _)
      (fun z hz t _ => hb z hz t)
  obtain ⟨K,hK⟩ := ball_lipschitz q.tangent_smooth.neg 1
  have hh := fixed_cont (X:=fun t => q.Ψ (-t)) (S:=sphereM N) (neg_nonneg.mpr h) hK
    (fun z _ t _ => by
      have hd := ((q.Ψ_deriv z (-t)).scomp t (hasDerivAt_id' t).neg).hasDerivWithinAt
        (s:=Icc 0 (-s))
      rw [neg_one_smul] at hd
      exact hd)
    (fun z _ => by rw [neg_zero,q.Ψ_zero]) (fun z hz t _ => hb z hz (-t))
  simpa only [neg_neg] using hh
end NormalForm

end Kdv.Proof
