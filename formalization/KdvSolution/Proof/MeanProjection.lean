module

public import KdvSolution.Proof.PeriodInverse
public import KdvSolution.Proof.HomIntegral
public import KdvSolution.Proof.HomDerivative

/-!
# Averaging over a period and exact resonant normalization
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

theorem circle_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hp : Function.Periodic f T) (t : ℝ) :
    (∫ s in (0:ℝ)..T, f (s+t)) = ∫ s in (0:ℝ)..T, f s := by
  rw [intervalIntegral.integral_comp_add_right f t,zero_add,add_comm T]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

theorem circle_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hp : Function.Periodic f T) :
    (∫ s in (0:ℝ)..T, f (-s)) = ∫ s in (0:ℝ)..T, f s := by
  rw [intervalIntegral.integral_comp_neg f,neg_zero]
  simpa only [neg_add_cancel,zero_add] using hp.intervalIntegral_add_eq (-T) 0

theorem circle_multiple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hp : Function.Periodic f T) (hf : Continuous f) (n : ℕ) :
    (∫ s in (0:ℝ)..(n*T), f s) = (n:ℝ) • ∫ s in (0:ℝ)..T, f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_smul,one_smul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (n*T)) (hf.intervalIntegrable _ _),ih,
      hp.intervalIntegral_add_eq _ 0,zero_add]

def conjugated (F : Z N → State N) (z : Z N) (s : ℝ) :=
  R s (P N (F (R (-s) z)))

theorem R_comp_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {z : X → Z N}
    (ht : Continuous t) (hz : Continuous z) : Continuous (fun x => R (t x) (z x)) := by
  have hc := (R_joint N).comp (ht.prodMk hz)
  simp only [Function.comp_def] at hc
  exact hc

theorem conj_cont (hF : Continuous F) (z : Z N) : Continuous (conjugated F z) := by
  have hc : Continuous (fun t : ℝ => P N (F (R (-t) z))) :=
    (P N).continuous.comp (hF.comp ((R_smooth z).continuous.comp continuous_neg))
  exact R_comp_cont continuous_id' hc

theorem conj_periodic (h : Critical N) (F : Z N → State N) (z : Z N) :
    Function.Periodic (conjugated F z) (period N) := by
  intro s
  have hp : Function.Periodic (fun t => R t z) (period N) := fun t => rotate_period h t z
  simp only [conjugated,rotate_period h,show -(s + period N) = -s - period N by ring,
    show R (-s-period N) z = R (-s) z from hp.sub_eq (-s)]

theorem mean_eq (h : Critical N) (F : Z N → State N) (z : Z N) :
    meanProjection F z = (period N)⁻¹ • ∫ s in (0:ℝ)..period N, conjugated F z s := by
  rw [meanProjection,dilate,as_intervalIntegral (period_pos h).le,
    ← circle_reflect (conj_periodic h F z)]
  simp only [conjugated,neg_neg]

theorem conj_rotate (h : Critical N) (F : Z N → State N) (z : Z N) (s t : ℝ) :
    conjugated F (R t z) s = R t (conjugated F z (s + -t)) := by
  unfold conjugated
  rw [← rotate_add h,← rotate_add h t,show t + (s + -t) = s by ring,
    show -(s + -t) = -s+t by ring]

theorem mean_rotate (h : Critical N) (hF : Continuous F) (t : ℝ) (z : Z N) :
    meanProjection F (R t z) = R t (meanProjection F z) := by
  rw [mean_eq h,mean_eq h,R_smul h]
  have hc : Continuous (fun s => conjugated F z (s + -t)) :=
    (conj_cont hF z).comp (continuous_id.add continuous_const)
  simp only [conj_rotate h F z]
  change _ • (∫ s in (0:ℝ)..period N, rotation h t (conjugated F z (s + -t))) = _
  rw [(rotation h t).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    circle_shift (conj_periodic h F z)]
  rfl

theorem mean_sub (h : Critical N) (hF : Continuous F) (hG : Continuous G) (z : Z N) :
    meanProjection (fun x => F x - G x) z = meanProjection F z - meanProjection G z := by
  rw [mean_eq h,mean_eq h,mean_eq h]
  have he : conjugated (fun x => F x - G x) z = fun s => conjugated F z s - conjugated G z s := by
    funext s
    unfold conjugated
    rw [map_sub]
    exact map_sub (rotation h s) _ _
  rw [he,intervalIntegral.integral_sub ((conj_cont hF z).intervalIntegrable _ _)
    ((conj_cont hG z).intervalIntegrable _ _),smul_sub]

theorem mean_fix (h : Critical N) {K : Z N → Z N}
    (he : ∀ t z, K (R t z) = R t (K z)) (z : Z N) :
    meanProjection (fun y => (K y:State N)) z = K z := by
  rw [mean_eq h]
  simp only [conjugated,P_self,he,← rotate_add h,add_neg_cancel,rotate_zero h,
    intervalIntegral.integral_const,sub_zero]
  exact inv_smul_smul₀ (period_pos h).ne' _

theorem mean_hom (h : Critical N) (hF : Homogeneous k F) :
    Homogeneous k (meanProjection F) := by
  have hr : Continuous (fun p : ℝ × Z N => R (-p.1) p.2) :=
    R_comp_cont continuous_fst.neg continuous_snd
  have hl : Continuous (fun p : ℝ × State N => R p.1 (P N p.2)) :=
    R_comp_cont continuous_fst ((P N).continuous.comp continuous_snd)
  rw [show meanProjection F = fun z => _ from funext (mean_eq h F)]
  exact (hF.integrated 0 (period N) (fun s => rotation h (-s))
    (fun s => (rotation h s).comp (P N)) hr hl).smul _

end Kdv.Proof
