module

public import KdvSolution.Proof.Seed

/-!
# Uniform lower inclusion by finite input cutoff and phase choice
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)
variable {n j m : ℕ} {X M : ℝ}

open Kdv.Proof.Envelope
variable {g} {P : ℕ} {Y lo hi : ℝ}

theorem seed_orbit (p : WindowScale P m j Y)
    (he : Extrema q.m lo hi) (hT : 0 < T) (hM : 4/(lo*T) ≤ M) (hz : z ∈ K q.Φ) :
    ∃ x : Z N, q.Φ 1 x = Real.sqrt (1-(j:ℝ)/m) • z ∧
      ∀ β : ℝ, 4*j*‖(Real.sqrt (m*T))⁻¹ • R β x‖^2 ≤ M := by
  obtain ⟨x,hx,h⟩ := (q.input_cutoff he p.fraction).1 (mem_image_of_mem _ hz)
  change x ∈ Metric.closedBall 0 (Real.sqrt ((1-(j:ℝ)/m)/(lo*(j/m)))) at hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have hm := p.m_pos
  have hl := he.1
  have hj := p.cutoff
  have hs := sub_pos.mpr p.fraction.2
  have hn := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Real.sq_sqrt (by positivity)] at hn
  have h₁ := ((le_div_iff₀ (by positivity)).mp hn).trans
    (sub_le_self _ p.fraction.1.le)
  refine ⟨x,h,fun β => ?_⟩
  rw [seed_norm hT hm,norm_rotate q.crit]
  apply le_trans _ hM
  field_simp at h₁ ⊢
  linarith

theorem Propagation.lower (h : g.Propagation M P) (he : Extrema q.m lo hi)
    (hM : 4/(lo*T) ≤ M) (p : WindowScale P m j Y) (hs : s ∈ Icc 0 T)
    (hr : r ∈ Ioc 0 g.ε) (hj : M/r^2 ≤ j) (hz : z ∈ K q.Φ) :
    ∃ u : State N, ‖u‖ ≤ r ∧ dist (Real.sqrt (m*T+s) • q.U u (m*T+s)) (z:State N) ≤
      (g.factorK M P + 4*q.radius)/Y := by
  have ht := g.hT
  have hm := p.m_pos
  have hl := he.1
  have hM' : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨x,hx,hz'⟩ := seed_orbit p he ht hM hz
  let f := fun β => Kdv.W q.m ((Real.sqrt (m*T))⁻¹ • R β x)
  have hf : Continuous f := (continuous_iff_continuousAt.mpr
    (fun b => (q.W_analytic b).continuousAt)).comp
      ((continuous_const (y:=(Real.sqrt (m*T))⁻¹)).smul (R_smooth x).continuous)
  have h₀ : f T = f 0 := by
    unfold f
    rw [good_return q.crit g.good,rotate_zero q.crit]
  have h₁ (β : ℝ) : ‖f β‖ ≤ g.ε :=
    (g.seed hr hM' p.base hj (hz' β)).1.trans hr.2
  obtain ⟨β,hβ⟩ := g.fix_phase m s f hf h₀ h₁
  obtain ⟨hb,ha⟩ := h.from_seed hr hM' p.one p.base (Nat.cast_le.mpr p.le) hj
    (by linarith [p.large]) p.below p.power hs _ (hz' β)
  rw [smul_inv_smul₀ (by positivity),q.Φ_rotate β zero_le_one,hx,hβ] at ha
  refine ⟨f β,hb,?_⟩
  rw [dist_eq_norm,add_div]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply add_le_add ha
  rw [norm_sub_rev,radial_difference p.root.2.1]
  have hp := p.pos
  exact (mul_le_mul p.root.2.2 (q.norm_K he hz) (norm_nonneg _) (by positivity)).trans
    (by rw [div_mul_eq_mul_div]; gcongr <;> linarith [(q.optimal g.test).1])

end Kdv.Proof.NormalForm.Regime
