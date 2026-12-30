module

public import KdvSolution.Proof.StableIntegral
public import KdvSolution.Proof.CenterIntegral

/-!
# Solving the homological equation with the resonant component removed
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

def prior (h : Critical N) (T : ℝ) (F : Z N → State N) (z : Z N) :=
  stableIntegral h T F z + (centerIntegral F z : State N)

def corrector (h : Critical N) (T : ℝ) (F : Z N → State N) (z : Z N) :=
  prior h T F z - (meanProjection (prior h T F) z : State N)

theorem prior_hom (h : Critical N) (T : ℝ) (hF : Homogeneous k F) : Homogeneous k (prior h T F) :=
  (stableIntegral_hom h T hF).add ((centerIntegral_hom h hF).post (M N).subtypeL)

theorem corrector_hom (h : Critical N) (T : ℝ) (hF : Homogeneous k F) :
    Homogeneous k (corrector h T F) :=
  (prior_hom h T hF).sub ((mean_hom h (prior_hom h T hF)).post (M N).subtypeL)

theorem corrector_mean (h : Critical N) (T : ℝ) (hF : Homogeneous k F) (z : Z N) :
    meanProjection (corrector h T F) z = 0 := by
  have hc := prior_hom h T hF
  unfold corrector
  rw [mean_sub (G:=fun x => (meanProjection (prior h T F) x:State N)) h hc.cont ((mean_hom h hc).post (M N).subtypeL).cont,
    mean_fix h (mean_rotate h hc.cont),sub_self]

theorem mean_deriv (h : Critical N) (hF : Continuous F) (z : Z N) :
    HasDerivWithinAt (fun s => semi h s (meanProjection F (R (-s) z) : State N)) 0 (Ici 0) 0 := by
  have he (s : ℝ) (hs : 0 ≤ s) :
      semi h s (meanProjection F (R (-s) z):State N) = (meanProjection F z : State N) := by
    rw [S_mode h hs,mean_rotate h hF,← rotate_add h,add_neg_cancel,rotate_zero h]
  exact (hasDerivWithinAt_const _ _ _).congr (fun s hs => he s hs) (he 0 le_rfl)

def rhs (F G : Z N → State N) (z : Z N) :=
  fderiv ℝ G z (AM z) - F z + (meanProjection F z : State N)

theorem corrector_graph (h : Critical N) (hg : GoodPeriod N T)
    (hF : Homogeneous k F) (z : Z N) :
    Forward (corrector h T F z) (rhs F (corrector h T F) z) := by
  have hd := ((stableIntegral_deriv h hg hF.cont z).add
    (centerIntegral_deriv h hF.cont z)).sub (mean_deriv h (prior_hom h T hF).cont z)
  have he : HasDerivWithinAt (fun s => semi h s (corrector h T F (R (-s) z)))
      (-F z + (meanProjection F z : State N)) (Ici 0) 0 := by
    have he' : -(Q N (F z) : State N) +
        (-(P N (F z) : State N) + (meanProjection F z : State N)) - 0 =
        -F z + (meanProjection F z : State N) := by
      rw [sub_zero,← add_assoc,← neg_add_rev,PQ]
    rw [he'] at hd
    simpa only [corrector,prior,map_sub,map_add,Pi.sub_def,Pi.add_def] using hd
  simpa only [rhs,sub_eq_add_neg,add_assoc] using
    transport_deriv h (corrector_hom h T hF).diff z he

theorem rhs_hom (h : Critical N) (hk : 0 < k) (hF : Homogeneous (k+1) F)
    (hG : Homogeneous (k+1) G) : Homogeneous (k+1) (rhs F G) :=
  (((hG.derivative hk).apply (Homogeneous.linear (generatorM h))).sub hF).add
    ((mean_hom h hF).post (M N).subtypeL)

end Kdv.Proof
