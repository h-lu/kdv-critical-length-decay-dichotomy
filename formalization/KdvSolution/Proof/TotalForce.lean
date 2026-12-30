module

public import KdvSolution.Proof.SpatialExpansion

/-!
# The forcing after the proposed common rotation has been removed
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem crossForce_eq (h : Critical N) (z : Z N) (x : ℝ) :
    crossForce z x =
      -(c z:ℂ) * statShape x * oscSeries z 1 x -
      (c z:ℂ) * (Real.sin x:ℂ) * oscSeries z 0 x -
      (3/2:ℂ) * c z * stateFn (AM z) x := by
  rw [stateFn,c_AM h,Complex.ofReal_zero,zero_mul,zero_add]
  simp only [crossForce,oscSeries,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [amp_AM ha,mixedForce]
  ring

theorem fullForce_eq (h : Critical N) (z : Z N) (x : ℝ) :
    fullForce z x = -(stateFn z x * derivFn z x) -
      (3/2:ℂ) * c z * stateFn (AM z) x := by
  rw [fullForce,crossForce_eq h,oscForce_eq,statForce,stateFn,stateFn,derivFn]
  ring

theorem fullForce_ae (q : NormalForm N) (z : Z N) :
    ∀ᵐ x ∂interval (len N), (((q.F₂ z - (rotationDrift z:State N)) x):ℂ) = fullForce z x := by
  filter_upwards [Lp.coeFn_sub (q.F₂ z) (rotationDrift z:State N),
    F₂_ae q z,stateFn_ae q.crit (AM z),Lp.coeFn_smul (3/2*c z : ℝ) (AM z:State N)]
    with x hs hf hm hx
  rw [hs,Pi.sub_apply,Complex.ofReal_sub,hf,fullForce_eq q.crit,rotationDrift,
    Submodule.coe_smul_of_tower,hx,Pi.smul_apply,smul_eq_mul]
  push_cast
  rw [hm]

theorem drift_rotation (h : Critical N) (z : Z N) (t : ℝ) :
    rotationDrift (R t z) = R t (rotationDrift z) := by
  rw [rotationDrift,rotationDrift,c_rotate h,AM_commute h,R_smul h]

def statTerm (z : Z N) : ℂ := (c z:ℂ)^2 * (-(len N:ℂ)/2)
def crossTerm (z : Z N) :=
  ∑ a ∈ signed N, (c z:ℂ) * amplitude z a * mixedTrace N a
def oscTerm (z : Z N) :=
  ∑ ij ∈ interactions N, amplitude z ij.1 * amplitude z ij.2 * pairTrace N ij.1 ij.2
def fullTerm (z : Z N) := statTerm z + crossTerm z + oscTerm z

theorem stat_periodic (h : Critical N) (z : Z N) :
    PeriodicForcing N (fun t x => (c (R t z):ℂ)^2 * statForce x)
      (fun t => statTerm (R t z)) := by
  simp only [statTerm,c_rotate h]
  by_cases hs : Stationary N
  · simpa only [osc_zero,mul_one] using (steady_driven h hs).mode h
      (show HarmonicAt N 0 from osc_zero _) ((c z:ℂ)^2)
  simp only [c_zero_of hs,Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul]
  exact PeriodicForcing.zero h

theorem cross_periodic (h : Critical N) (z : Z N) :
    PeriodicForcing N (fun t => crossForce (R t z)) (fun t => crossTerm (R t z)) := by
  apply PeriodicForcing.sum h
    (fun a t x => (c (R t z):ℂ) * amplitude (R t z) a * mixedForce N a x)
    (fun a t => (c (R t z):ℂ) * amplitude (R t z) a * mixedTrace N a) (s:=signed N)
  intro a ha
  simp only [c_rotate h,amp_R ha]
  by_cases hs : Stationary N
  · simpa only [mul_assoc] using (mixed_driven hs ha).mode h
      (freq_harmonic (Finset.mem_filter.mp ha).1) ((c z:ℂ)*amplitude z a)
  simp only [c_zero_of hs,Complex.ofReal_zero,zero_mul]
  exact PeriodicForcing.zero h

theorem osc_periodic (h : Critical N) (z : Z N) :
    PeriodicForcing N (fun t => oscForce (R t z)) (fun t => oscTerm (R t z)) := by
  apply PeriodicForcing.sum h
    (fun ij t x => amplitude (R t z) ij.1 * amplitude (R t z) ij.2 * pairForce N ij.1 ij.2 x)
    (fun ij t => amplitude (R t z) ij.1 * amplitude (R t z) ij.2 * pairTrace N ij.1 ij.2)
    (s:=interactions N)
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  have he (t : ℝ) : amplitude (R t z) a * amplitude (R t z) b =
      amplitude z a * amplitude z b * osc (freq N a + freq N b) t := by
    rw [amp_R ha,amp_R hb,osc_add]
    ring
  simp only [he]
  exact (pair_driven ha hb).mode h (sum_harmonic (sum_mem ha hb)) _

theorem periodic_total (h : Critical N) (z : Z N) :
    PeriodicForcing N (fun t => fullForce (R t z)) (fun t => fullTerm (R t z)) :=
  PeriodicForcing.add h (PeriodicForcing.add h (stat_periodic h z) (cross_periodic h z))
    (osc_periodic h z)

end Kdv.Proof
