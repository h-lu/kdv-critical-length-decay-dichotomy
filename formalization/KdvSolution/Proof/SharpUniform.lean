module

public import KdvSolution.Proof.Reached

/-!
# Power Hausdorff rate and convergence of the uniform supremum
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

theorem Propagation.both (h : g.Propagation M P) (he : Extrema q.m lo hi)
    (hb : 256 ≤ M) (hM : 4/(lo*T) ≤ M) (hr : r ∈ Ioc 0 g.ε)
    (p : WindowScale P m j Y) (hs : s ∈ Icc 0 T) (hj : M/r^2 ≤ j) :
    let t := m*T+s
    let C := (g.factorK M P + 4*q.radius)/Y
    Metric.hausdorffDist (rescaled q.U r t) (limitSet q.Φ) ≤ C ∧
      |Real.sqrt t * worst q.U r t - q.radius| ≤ C := by
  have ht := g.hT
  have hc := g.factorK_pos (show 0 < M by linarith) P
  have hp := p.pos
  have hk := (q.optimal g.test).1
  have hs' := hs.1
  apply match_sets he hr.1.le (by positivity) (by positivity)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact h.upper he hb p hs (hx.trans hr.2)
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,hd⟩ := h.lower he hM p hs hr hj hz
  exact ⟨_,⟨_,⟨x,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx),rfl⟩,rfl⟩,
    (dist_comm _ _).le.trans hd⟩

theorem Propagation.rate (h : g.Propagation M P) (he : Extrema q.m lo hi)
    (hb : 256 ≤ M) (hM : 4/(lo*T) ≤ M) (hr : r ∈ Ioc 0 g.ε) :
    ∀ᶠ t in atTop,
      Metric.hausdorffDist (rescaled q.U r t) (limitSet q.Φ) ≤
        (g.factorK M P+4*q.radius)*t^(-Kdv.Proof.Envelope.exponent P) ∧
      |Real.sqrt t * worst q.U r t - q.radius| ≤
        (g.factorK M P+4*q.radius)/t^Kdv.Proof.Envelope.exponent P := by
  filter_upwards [Kdv.Proof.Envelope.windows g.hT P (M/r^2)] with t ht
  obtain ⟨ht,j,hj,hp⟩ := ht
  obtain ⟨h₁,h₂⟩ := time_cell g.hT ht.le
  have hs : t-⌊t/T⌋₊*T ∈ Icc (0:ℝ) T := ⟨by linarith,by linarith⟩
  have hh := h.both he hb hM hr hp hs hj
  dsimp only at hh
  rw [add_sub_cancel] at hh
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
  exact hh

theorem envelope (g : q.Regime T) : Kdv.Envelope q.U q.Φ q.radius := by
  obtain ⟨lo,hi,he,-⟩ := q.extrema g.test
  let M := max 256 (4/(lo*T))
  have hp : 0 < M := by unfold M; positivity
  obtain ⟨P,h⟩ := g.propagation hp
  have hc := g.factorK_pos hp P
  have hk := (q.optimal g.test).1
  obtain ⟨y,hy,_⟩ := (limit_max he).1
  refine ⟨⟨y,hy⟩,limit_compact he,Kdv.Proof.Envelope.exponent P,exponent_pos P,g.factorK M P+4*q.radius,
    by positivity,g.ε,g.pos,fun r hr => ⟨fun _ ht => q.reached_bound hr.1.le ht,?_,?_⟩⟩
  · exact (h.rate he (le_max_left _ _) (le_max_right _ _) hr).mono fun _ hh => hh.1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((h.rate he (le_max_left _ _) (le_max_right _ _) hr).mono fun _ hh => hh.2)
    ((tendsto_rpow_atTop (exponent_pos P)).const_div_atTop _)

end Kdv.Proof.NormalForm.Regime
