module

public import KdvSolution.Proof.TimeBand

/-!
# Exact trace averages and mean squares of the grouped bands
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ}

abbrev positiveSums (N : ℕ) := (sums N).filter (fun σ => 0 < σ)

theorem mixed_band (N : ℕ) : BandData N (positive N) (freq N) where
  pos _ := frequency_pos
  harm _ ha := freq_harmonic (Finset.mem_filter.mp ha).1
  inj _ ha _ hb := freq_inj N (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1

theorem sum_band (N : ℕ) : BandData N (positiveSums N) id where
  pos _ ha := (Finset.mem_filter.mp ha).2
  harm _ ha := sum_harmonic (Finset.mem_filter.mp ha).1
  inj := injOn_id _

theorem band_identity (h : Critical N) (z : Z N) :
    (∫ t, band (positive N) (freq N) (mixedSignal z) t *
      band (positiveSums N) id (signal z) t ∂interval (period N)) = 0 := by
  apply (mixed_band N).orthogonal (sum_band N) h
  intro a ha σ _ he
  change freq N a = σ at he
  subst σ
  have ha' : freq N a ∈ Ω N := Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
  rw [signal,zero_response (.inr ha'),zero_div,zero_mul]

theorem average_sum {T : ℝ} {f g : ℝ → ℝ} (ht : 0 < T) (c : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : (∫ t, f t ∂interval T) = 0) (hg0 : (∫ t, g t ∂interval T) = 0) :
    (∫ t, c + 2 * f t + 2 * g t ∂interval T) / T = c := by
  rw [integral_add,integral_add,integral_const_mul,integral_const_mul,hf0,hg0,int_const ht.le,
    smul_eq_mul]
  · field_simp
    ring
  all_goals apply cont_int; fun_prop

theorem average_sq {T : ℝ} {f g : ℝ → ℝ} (ht : 0 < T) (c A B : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : (∫ t, f t ∂interval T) = 0) (hg0 : (∫ t, g t ∂interval T) = 0)
    (hfg : (∫ t, f t * g t ∂interval T) = 0)
    (hf2 : (∫ t, f t ^ 2 ∂interval T) = T / 2 * A)
    (hg2 : (∫ t, g t ^ 2 ∂interval T) = T / 2 * B) :
    (∫ t, (c + 2 * f t + 2 * g t) ^ 2 ∂interval T) / T = c^2 + 2*A + 2*B := by
  have he (t : ℝ) : (c + 2 * f t + 2 * g t) ^ 2 =
      c^2 + (4*c)*f t + (4*c)*g t + 8*(f t * g t) + 4*f t ^ 2 + 4*g t ^ 2 := by ring
  simp_rw [he]
  rw [integral_add,integral_add,integral_add,integral_add,integral_add,
    int_const ht.le,smul_eq_mul]
  · simp only [integral_const_mul,hf0,hg0,hfg,hf2,hg2]
    field_simp
    ring
  all_goals apply cont_int; fun_prop

theorem NormalForm.average (q : NormalForm N) (z : Z N) :
    (∫ t, G q.m z t ∂interval (period N)) / period N = -(len N * c z ^ 2) / 2 := by
  simp_rw [q.harmonics_eq]
  exact average_sum (period_pos q.crit) _
    (band_cont _ _ _) (band_cont _ _ _)
    ((mixed_band N).mean q.crit (mixedSignal z)) ((sum_band N).mean q.crit (signal z))

theorem mixed_norm (z : Z N) {a : Pair} (ha : a ∈ positive N) :
    2 * ‖mixedSignal z a‖^2 = b N a * X z * Y z a := by
  have hd := disc_pos (Finset.mem_filter.mp ha).1
  rw [mixedSignal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_pow,div_pow,mul_pow,Real.sq_sqrt hd.le,b,X,Y]
  ring

theorem NormalForm.parseval (q : NormalForm N) (z : Z N) : D q.m z = quartic z := by
  have he := average_sq (period_pos q.crit) (-(len N * c z ^ 2) / 2) _ _
    (band_cont _ _ _) (band_cont _ _ _)
    ((mixed_band N).mean q.crit (mixedSignal z)) ((sum_band N).mean q.crit (signal z))
    (band_identity q.crit z) ((mixed_band N).square q.crit _) ((sum_band N).square q.crit _)
  have hm : (2:ℝ) * ∑ a ∈ positive N, ‖mixedSignal z a‖^2 =
      ∑ a ∈ positive N, b N a * X z * Y z a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ ha => mixed_norm z ha
  have hs : (-(len N * c z ^ 2) / 2)^2 = X z ^ 2 / ((9 : ℕ) : ℝ) := by
    rw [X]
    norm_num
    ring
  rw [hm,hs] at he
  simp_rw [D,q.harmonics_eq]
  exact he

end Kdv.Proof
