module

public import KdvSolution.Proof.EnvelopeUpper

/-!
# Small lifted center data and comparison with the time-one cubic value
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

theorem lift_small (g : q.Regime T) (hz : ‖z‖ ≤ g.ε) :
    ‖Kdv.W q.m z‖ ≤ 2*‖z‖ := by
  have hc := g.positive
  have h : g.C*‖z‖ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hz hc.le,g.close]
  have hh := g.rem z (by linarith [g.eps])
  rw [q.W_eq]
  apply (norm_add_le _ _).trans
  change ‖z‖ + ‖q.remW z‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg z)]

theorem seed (g : q.Regime T) (hr : r ∈ Ioc 0 g.ε) (hm : 0 < M)
    (hx : 8 ≤ X) (he : M/r^2 ≤ X) (hz : 4*X*‖z‖^2 ≤ M) :
    ‖Kdv.W q.m z‖ ≤ r ∧ g.Weighted (Kdv.W q.m z) X M ∧
      g.rot (Kdv.W q.m z) 0 = z := by
  have hp : 0 < X := by linarith
  have hr' := hr.1
  have h₁ : 2*‖z‖ ≤ r := by
    apply le_of_sq_le_sq _ hr'.le
    apply le_of_mul_le_mul_left _ hp
    linarith [(div_le_iff₀ (by positivity : 0 < r^2)).mp he]
  have h₂ := g.lift_small (z:=z) (by linarith [hr.2,norm_nonneg z])
  have h₃ := h₂.trans h₁
  have h₄ := h₃.trans hr.2
  obtain ⟨hc,hw⟩ := g.read h₄ (z:=z) (w:=0) (by rw [norm_zero]; linarith [hr.2,g.chart.gap])
    (by simp [Decomposes])
  refine ⟨h₃,⟨h₄,hx,hm,?_,by rw [hw,norm_zero,mul_zero]; exact hm.le⟩,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hp.le]
  rw [g.rot_zero,hc]

theorem Propagation.from_seed (h : g.Propagation M P) (hr : r ∈ Ioc 0 g.ε)
    (hM : 0 < M) (hm : 1 ≤ m) (hx : 8 ≤ X) (hxm : X ≤ m) (he : M/r^2 ≤ X)
    (hy : 1 ≤ Y) (hf : (m:ℝ) ≤ X*Y) (hpow : Y^(P+3) ≤ Real.sqrt m)
    (hs : s ∈ Icc 0 T) (z : Z N) (hz : 4*X*‖z‖^2 ≤ M) :
    let u := Kdv.W q.m z
    ‖u‖ ≤ r ∧
      ‖Real.sqrt (m*T+s) • q.U u (m*T+s) -
        (R (s+g.θ u m) (q.Φ 1 (Real.sqrt (m*T) • z)):State N)‖ ≤ g.factorK M P/Y := by
  obtain ⟨hb,p,ha⟩ := g.seed hr hM hx he hz
  have ht := g.hT
  have hh := h.window p (Nat.zero_le _) hm hxm hy
    (by simpa only [Nat.cast_zero,zero_add]) hpow hs
  refine ⟨hb,?_⟩
  rw [compareAt,Nat.cast_zero,sub_zero,ha] at hh
  rw [q.Φ_scale zero_le_one,Real.sq_sqrt (by positivity),mul_one]
  exact hh

theorem seed_norm {x : Z N} (hT : 0 < T) (hm : 0 < (m:ℝ)) :
    ‖(Real.sqrt (m*T))⁻¹ • x‖^2 = ‖x‖^2/(m*T) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_eq_div]

end Kdv.Proof.NormalForm.Regime
