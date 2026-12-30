module

public import KdvSolution.Proof.AlgebraicApprox
public import KdvSolution.Vaughan.VaughanEstimate

/-!
# Power saving in all three terms of the Vaughan bound
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction

variable {x : ℝ} {d k q : ℕ}

def saving (d : ℕ) : ℝ := 1/(4*(d:ℝ))

lemma saving_pos (hd : 0 < d) : 0 < saving d := by unfold saving; positivity

lemma saving_le (hd : 0 < d) : saving d ≤ 1/4 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold saving
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma lower_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v) (hd : 0 < d)
    (h : u ≤ v^d) : u ^ saving d ≤ Real.sqrt v := by
  have hd' : (0:ℝ) < d := by positivity
  apply (Real.rpow_le_rpow hu h (saving_pos hd).le).trans
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ v),Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hv
  unfold saving
  field_simp
  linarith

lemma saving_product {u c : ℝ} (hu : 1 ≤ u) (hd : 0 < d) (hc : c ≤ 8/5) :
    u ^ c ≤ u^2 / u^saving d := by
  have hu' : 0 < u := by linarith
  rw [le_div_iff₀ (by positivity),← Real.rpow_add hu',← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hu
  push_cast
  linarith [saving_le hd]

lemma envelope_bound {u v : ℝ} (hd : 0 < d) (hv : 1 ≤ v) (hvu : v ≤ u) (h : u ≤ v^d) :
    approximationEnvelope (u^2) v ≤ 3*(u^2/u^saving d) := by
  have hu := hv.trans hvu
  have hp : 0 < u := by linarith
  have h1 : u^2 / Real.sqrt v ≤ u^2/u^saving d := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (lower_sqrt hp.le hv hd h)
  have h2 : (u^2)^(4/5:ℝ) ≤ u^2/u^saving d := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hp.le,Real.rpow_natCast]
    exact saving_product hu hd (by norm_num)
  have h3 : Real.sqrt (u^2*v) ≤ u^2/u^saving d := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvu (sq_nonneg u))).trans
    rw [← pow_succ,Real.sqrt_eq_rpow,← Real.rpow_natCast _ 3,← Real.rpow_mul hp.le]
    exact saving_product hu hd (by norm_num)
  unfold approximationEnvelope
  linarith

lemma norm_bound (hk : 0 < k) (hd : 0 < d) (hq : 0 < q) (hqk : q ≤ k)
    (hdq : (k:ℝ) ≤ (q:ℝ)^d) :
    16200 * Real.log ((k:ℝ)^2)^4 * approximationEnvelope ((k:ℝ)^2) q / (k:ℝ)^2 ≤
      777600 * (Real.log (k:ℝ)^4 / (k:ℝ)^saving d) := by
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (envelope_bound hd
    (by exact_mod_cast hq : (1:ℝ) ≤ q) (by exact_mod_cast hqk) hdq) (by positivity))
    (by positivity : 0 ≤ (k:ℝ)^2)).trans
  rw [Real.log_pow]
  push_cast
  exact le_of_eq (by field_simp; ring)

lemma sq_atTop : Tendsto (fun k : ℕ => k^2) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_self_pow (by decide) k) tendsto_id

lemma log_limit (hd : 0 < d) :
    Tendsto (fun k : ℕ => 777600 * (Real.log (k:ℝ)^4 / (k:ℝ)^saving d)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (4:ℕ) (saving_pos hd)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 777600
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero] using h

lemma mangoldt_small (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    Tendsto (fun k : ℕ =>
      weightedSum (Finset.Ioc 0 (k^2)) (fun n => VaughanBilinear.phase (x*n)) Λ / (k:ℂ)^2)
      atTop (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := denom_growth hx ha
  refine squeeze_zero_norm' ?_ (log_limit hd)
  filter_upwards [h,sq_atTop.eventually eventually_vonMangoldt_sum_log_bound,
    eventually_gt_atTop 0] with k h hs hk
  obtain ⟨a,q,hq,hc,he,hkq,hqk⟩ := h
  have ht := hs x a q hq hc he (hkq.trans (Nat.le_self_pow (by decide) _))
  push_cast at ht
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans (norm_bound hk hd hq hkq hqk)

end Kdv.Proof.Bases
