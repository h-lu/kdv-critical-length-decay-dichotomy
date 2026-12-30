module

public import KdvSpec

/-!
# Open-interval Bochner integrals, primitives and triangular Fubini
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance intervalFinite (L : ℝ) : IsFiniteMeasure (interval L) := by
  unfold interval
  infer_instance

theorem ae_open (L : ℝ) : ∀ᵐ t ∂interval L, t ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
theorem ae_closed (L : ℝ) : ∀ᵐ t ∂interval L, t ∈ Icc 0 L :=
  (ae_open L).mono fun _ hx => Ioo_subset_Icc_self hx

theorem small_interval (h : t ≤ L) : interval t ≤ interval L :=
  Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl

theorem interval_ioc (L : ℝ) : interval L = volume.restrict (Ioc 0 L) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

theorem interval_icc (L : ℝ) : interval L = volume.restrict (Icc 0 L) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

omit [NormedSpace ℝ E] in
theorem integral_closed {f : ℝ → E} (h : ContinuousOn f (Icc 0 L)) :
    Integrable f (interval L) := by
  rw [interval_icc]
  exact h.integrableOn_compact isCompact_Icc

theorem as_intervalIntegral (h : 0 ≤ t) (f : ℝ → E) :
    (∫ x, f x ∂interval t) = ∫ x in (0:ℝ)..t, f x := by
  rw [interval_ioc,intervalIntegral.integral_of_le h]

omit [NormedSpace ℝ E] in
theorem intervalIntegrable_iff (h : 0 ≤ L) (f : ℝ → E) :
    Integrable f (interval L) ↔ IntervalIntegrable f volume 0 L := by
  rw [interval_ioc,intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  rfl

theorem interval_split {f : ℝ → E} (hf : Integrable f (interval L)) (ht : t ∈ Icc 0 L) :
    (∫ x, f x ∂interval t) + (∫ x in Ioo t L, f x) = ∫ x, f x ∂interval L := by
  have h0 := (intervalIntegrable_iff (ht.1.trans ht.2) _).mp hf
  rw [as_intervalIntegral ht.1,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.2,as_intervalIntegral (ht.1.trans ht.2)]
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact (intervalIntegrable_iff ht.1 _).mp (hf.mono_measure (small_interval ht.2))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)).mp h0).mono_set
      (Ioc_subset_Ioc_left ht.1)

theorem primitive_cont {f : ℝ → E} (hf : Integrable f (interval L)) (hL : 0 ≤ L) :
    ContinuousOn (fun t => ∫ x, f x ∂interval t) (Icc 0 L) := by
  have hh : IntegrableOn f (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    rwa [interval_icc] at hf
  have h := intervalIntegral.continuousOn_primitive_interval hh
  rw [uIcc_of_le hL] at h
  exact h.congr fun _ ht => as_intervalIntegral ht.1 f

theorem integral_0 (f : ℝ → E) : (∫ x, f x ∂interval 0) = 0 := by simp [interval]

theorem triangle {f : ℝ → ℝ → E}
    (hf : Integrable (Function.uncurry f) ((interval L).prod (interval L))) :
    (∫ x, (∫ y, f x y ∂interval x) ∂interval L) =
      ∫ y, (∫ x in Ioo y L, f x y) ∂interval L := by
  let k : ℝ → ℝ → E := fun x y => if y < x then f x y else 0
  have hk : Integrable (Function.uncurry k) ((interval L).prod (interval L)) := by
    exact hf.indicator (show MeasurableSet {p : ℝ × ℝ | p.2 < p.1} from
      measurableSet_lt measurable_snd measurable_fst)
  refine Eq.trans ?_ ((integral_integral_swap hk).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_closed L] with x hx
    change _ = ∫ y, (Iio x).indicator (f x) y ∂interval L
    rw [integral_indicator measurableSet_Iio,interval,interval,Measure.restrict_restrict
      measurableSet_Iio]
    have h : Iio x ∩ Ioo 0 L = Ioo 0 x := by
      ext y; simp; grind
    rw [h]
  · apply integral_congr_ae
    filter_upwards [ae_closed L] with y hy
    change (∫ x, (Ioi y).indicator (fun x => f x y) x ∂interval L) = _
    rw [integral_indicator measurableSet_Ioi,interval,Measure.restrict_restrict measurableSet_Ioi]
    have h : Ioi y ∩ Ioo 0 L = Ioo y L := by
      ext x; simp; grind
    rw [h]

end Kdv.Proof
