module

public import KdvSolution.Proof.CubicCancellation
public import KdvSolution.Proof.LinearData

/-!
# The causal quadratic forcing map on H × L¹(0,T;H)
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T B : ℝ} (hL : 0 < L) (hT : 0 < T)

def velocity : Data L T →L[ℝ] Lp (H L ℝ) 2 (interval T) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (run hL hT))

def nonlinear : Data L T →L[ℝ] Data L T →L[ℝ] Force L T :=
  ((flux hL).holderL (interval T) 2 2 1).bilinearComp (velocity hL hT) (velocity hL hT)

theorem velocity_spec (p : Data L T) : InX T (evolved hL p) (velocity hL hT p) :=
  (run_spec hL hT p).space

theorem nonlinear_ae (p q : Data L T) :
    ⇑(nonlinear hL hT p q) =ᵐ[interval T]
      fun t => flux hL ((velocity hL hT p) t) ((velocity hL hT q) t) :=
  (flux hL).coeFn_holder (r := 1) (velocity hL hT p) (velocity hL hT q)

theorem nonlinear_values (p q : Data L T) :
    ∀ᵐ t ∂interval T, ∀ᵐ s ∂interval L,
      (nonlinear hL hT p q) t s = -(evolved hL p t s * velocity hL hT q t s) := by
  filter_upwards [nonlinear_ae hL hT p q,(velocity_spec hL hT p).2.2.2] with t ht he
  rw [ht]
  exact flux_ae hL he _

theorem nonlinear_estimate (p q : Data L T) {ε : ℝ} (he : 0 < ε) :
    ‖nonlinear hL hT p q‖ ≤
    (ε * ‖velocity hL hT p‖ + ε⁻¹ * (√T * (2*‖p‖))) * ‖velocity hL hT q‖ := by
  let u := evolved hL p
  let v := velocity hL hT p
  let w := velocity hL hT q
  have hu := (velocity_spec hL hT p).2.1
  have hv := Lp.memLp v
  have hw := Lp.memLp w
  have hu' : ‖hu.toLp _‖ ≤ √T * (2*‖p‖) :=
    pack_bound hu (by positivity) hT.le (sup_bound hT.le (evolved_cont hL p) (evolved_bound hL p))
  have h1 : (∫ t, ‖v t‖ * ‖w t‖ ∂interval T) ≤ ‖v‖ * ‖w‖ := by
    simpa using product_norm_bound hv hw
  have h2 : (∫ t, ‖u t‖ * ‖w t‖ ∂interval T) ≤ √T * (2*‖p‖) * ‖w‖ := by
    have h := product_norm_bound hu hw
    rw [Lp.toLp_coeFn] at h
    exact h.trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
  have hi : Integrable (fun t => ε * (‖v t‖ * ‖w t‖)) (interval T) :=
    (hv.norm.integrable_mul hw.norm).const_mul _
  have hj : Integrable (fun t => ε⁻¹ * (‖u t‖ * ‖w t‖)) (interval T) :=
    (hu.norm.integrable_mul hw.norm).const_mul _
  rw [L1.norm_eq_integral_norm]
  refine (integral_mono_ae (L1.integrable_coeFn _).norm (hi.add hj) ?_).trans ?_
  · filter_upwards [nonlinear_ae hL hT p q,(velocity_spec hL hT p).2.2.2] with t ht hz
    rw [ht,Pi.add_apply,← mul_assoc,← mul_assoc,← add_mul]
    exact flux_interpolate hL hz he _
  · simp only [Pi.add_apply,integral_add hi hj,integral_const_mul,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 he.le)
      (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h2) (inv_pos.mpr he).le)

def dBound (L : ℝ) := 2 * √(4*L+1)

theorem op_bound (ht : T ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ‖nonlinear hL hT‖ ≤ (ε * dBound L + ε⁻¹ * (2 * √T)) * dBound L := by
  have hd : 0 < dBound L := by unfold dBound; positivity
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro p q
  have hv : ‖velocity hL hT p‖ ≤ dBound L * ‖p‖ := run_dx hL hT p ht
  have hw : ‖velocity hL hT q‖ ≤ dBound L * ‖q‖ := run_dx hL hT q ht
  apply (nonlinear_estimate hL hT p q he).trans
  apply (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left hv he.le) _)
    hw (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end Kdv.Proof
