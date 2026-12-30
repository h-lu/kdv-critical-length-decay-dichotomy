module

public import KdvSolution.Proof.PowerWindow

/-!
# Upper inclusion at the actual observation time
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

theorem Weighted.enlarge {M' : ℝ} (p : g.Weighted u X M) (hm : M ≤ M') :
    g.Weighted u X M' :=
  ⟨p.small,p.base,p.pos.trans_le hm,p.norm.trans hm,p.stable.trans hm⟩

theorem rotated_in_K (p : WindowScale P m j Y) (v : Z N) (b : ℝ)
    (ht : 0 < T) (q : NormalForm N) :
    Real.sqrt (1-(j:ℝ)/m) • (R b (Real.sqrt (m*T) • q.Φ (((m:ℝ)-j)*T) v)) ∈ K q.Φ := by
  have hm := p.m_pos
  have hj := sub_pos.mpr p.fraction.2
  have hd : 0 ≤ ((m:ℝ)-j)*T :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr p.le)) ht.le
  let r := Real.sqrt (1-(j:ℝ)/m)*Real.sqrt (m*T)
  have he : r^2*1 = ((m:ℝ)-j)*T := by
    unfold r
    rw [mul_pow,Real.sq_sqrt hj.le,Real.sq_sqrt (by positivity)]
    field_simp
  apply subset_closure
  refine ⟨r • R b v,?_⟩
  rw [q.Φ_scale zero_le_one,he,q.Φ_rotate b hd,R_smul q.crit,smul_smul]

theorem radial_difference {r : ℝ} (hr : r ≤ 1) (z : Z N) :
    ‖(z:State N) - ((r • z:Z N):State N)‖ = (1-r)*‖z‖ := by
  rw [← Submodule.coe_sub]
  change ‖z-r • z‖ = _
  have he : z-r • z = (1-r) • z := by module
  rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr)]

theorem Propagation.upper (h : g.Propagation M P) (he : Extrema q.m lo hi)
    (hM : 256 ≤ M) (p : WindowScale P m j Y) (hs : s ∈ Icc 0 T) (hu : ‖u‖ ≤ g.ε) :
    ∃ y ∈ limitSet q.Φ, dist (Real.sqrt (m*T+s) • q.U u (m*T+s)) y ≤
      (g.factorK M P + 4*q.radius)/Y := by
  have hb : (m:ℝ) ≤ ((j:ℝ)+8)*Y := p.below.trans (mul_le_mul_of_nonneg_right
    (by linarith) p.pos.le)
  have hw := h.window ((g.weight_all hu).enlarge hM) p.le p.one p.lower
    (by linarith [p.large]) hb p.power hs
  let z := R (s+g.θ u m) (Real.sqrt (m*T) • g.compareAt u j m)
  let r := Real.sqrt (1-(j:ℝ)/m)
  have hz : r • z ∈ K q.Φ :=
    rotated_in_K p (g.rot u j) (s+g.θ u m) g.hT q
  have hz' := q.norm_K he hz
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ r from Real.sqrt_nonneg _)] at hz'
  obtain ⟨hl,hh,hd⟩ := p.root
  have hu' : ‖z‖ ≤ 2*q.radius := by
    change 1/2 ≤ r at hl
    linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg z)]
  refine ⟨_,⟨_,hz,rfl⟩,?_⟩
  rw [dist_eq_norm,add_div]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z:State N) _).trans
  apply add_le_add hw
  rw [radial_difference hh]
  exact (mul_le_mul hd hu' (norm_nonneg _) (by have := p.pos; positivity)).trans_eq (by ring)

end Kdv.Proof.NormalForm.Regime
