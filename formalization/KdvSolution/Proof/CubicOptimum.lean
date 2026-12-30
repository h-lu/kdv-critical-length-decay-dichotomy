module

public import KdvSolution.Proof.CubicBounds

/-!
# The positive optimal radius and exact time rescaling of the full image
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}

def radius : ℝ := sSup (Set.range fun a => ‖q.Φ 1 a‖)

theorem unit_sup (he : Extrema q.m lo hi) :
    IsLUB (Set.range fun a => ‖q.Φ 1 a‖) q.radius := by
  refine isLUB_csSup (range_nonempty _) ⟨(Real.sqrt (lo*1))⁻¹,?_⟩
  rintro _ ⟨a,rfl⟩
  exact q.Φ_upper he zero_lt_one a

theorem radius_pos (he : Extrema q.m lo hi) : 0 < q.radius := by
  obtain ⟨a,ha⟩ := sphere_exists q.crit
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [sphere_norm.mp ha]; norm_num)
  exact (norm_pos_iff.mpr (q.Φ_ne hn zero_le_one)).trans_le
    ((q.unit_sup he).1 (mem_range_self a))

theorem optimal (test : DoubleTest N) : Optimum q.Φ q.radius := by
  obtain ⟨_,_,he,_⟩ := q.extrema test
  exact ⟨q.radius_pos he,q.unit_sup he⟩

theorem radius_bounds (he : Extrema q.m lo hi) :
    q.radius ∈ Icc (Real.sqrt hi)⁻¹ (Real.sqrt lo)⁻¹ := by
  have hu := q.unit_sup he
  have hh := he.1.trans_le he.2.1
  constructor
  · obtain ⟨x,hx⟩ := sphere_exists q.crit
    have hb (r : ℝ) (hr : 0 < r) : 1 / (r + hi) ≤ q.radius ^ 2 := by
      let a := (Real.sqrt r)⁻¹ • x
      have ha : ‖a‖ = (Real.sqrt r)⁻¹ := by
        unfold a
        rw [norm_smul,sphere_norm.mp hx,mul_one,Real.norm_of_nonneg (by positivity)]
      have hn : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; positivity)
      have h := (q.Φ_bounds he hn zero_le_one).1
      rw [ha,inv_pow,Real.sq_sqrt hr.le,inv_inv,mul_one] at h
      exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (hu.1 (mem_range_self _)) _)
    have ht : Tendsto (fun r => 1 / (r + hi)) (𝓝[>] (0:ℝ)) (𝓝 (1/hi)) := by
      simpa only [ContinuousWithinAt,zero_add] using
        (show ContinuousAt (fun r : ℝ => 1 / (r + hi)) 0 from
          continuousAt_const.div (continuousAt_id.add continuousAt_const)
            (by simpa only [id_eq,zero_add] using hh.ne')).continuousWithinAt (s:=Ioi 0)
    have hl := le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun r hr => hb r hr)
    apply le_of_sq_le_sq _ (q.radius_pos he).le
    rwa [inv_pow,Real.sq_sqrt hh.le,← one_div]
  apply hu.2
  rintro _ ⟨a,rfl⟩
  simpa only [mul_one] using q.Φ_upper he zero_lt_one a

theorem scaled_image (hs : 0 < s) :
    Set.range (fun a => ‖q.Φ s a‖) =
    (fun r => (Real.sqrt s)⁻¹ * r) '' Set.range (fun a => ‖q.Φ 1 a‖) := by
  have h := Real.sqrt_pos.mpr hs
  have he (a : Z N) : (Real.sqrt s)⁻¹ * ‖q.Φ 1 (Real.sqrt s • a)‖ = ‖q.Φ s a‖ := by
    rw [q.Φ_scale zero_le_one,Real.sq_sqrt hs.le,mul_one,norm_smul,
      Real.norm_of_nonneg h.le,inv_mul_cancel_left₀ h.ne']
  ext r
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,mem_range_self _,he a⟩
  rintro ⟨_,⟨a,rfl⟩,rfl⟩
  refine ⟨(Real.sqrt s)⁻¹ • a,?_⟩
  simpa only [smul_inv_smul₀ h.ne'] using (he ((Real.sqrt s)⁻¹ • a)).symm

theorem Φ_sup (test : DoubleTest N) (hs : 0 < s) :
    IsLUB (Set.range (fun a => ‖q.Φ s a‖)) (q.radius / Real.sqrt s) := by
  rw [q.scaled_image hs,div_eq_inv_mul]
  exact IsLUB.mul_left (by positivity) (q.optimal test).2


end Kdv.Proof.NormalForm
