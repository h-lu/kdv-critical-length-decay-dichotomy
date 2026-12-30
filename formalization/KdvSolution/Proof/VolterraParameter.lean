module

public import KdvSolution.Proof.VolterraInverse

/-!
# An analytic linear integral equation and its first variation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


open ContinuousLinearMap
section
variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  (A : U → E →L[ℝ] E) (B : U →L[ℝ] E →L[ℝ] E)
  (b : E)

def solve (u : U) := Ring.inverse (1-A u) b

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem solve_iff (u : U) (hu : IsUnit (1-A u)) (x : E) :
    x = solve A b u ↔ x = b + A u x := by
  rw [← sub_eq_iff_eq_add]
  change x = Ring.inverse (1-A u) b ↔ (1-A u) x = b
  constructor
  · rintro rfl
    change ((1-A u) * Ring.inverse (1-A u)) b = b
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  · intro h
    rw [← h]
    change x = (Ring.inverse (1-A u)*(1-A u)) x
    rw [Ring.inverse_mul_cancel _ hu]
    rfl

variable [CompleteSpace E]

theorem solve_analytic (u : U) (hu : IsUnit (1-A u)) (he : ∀ v, A v = A 0 + B v) :
    AnalyticAt ℝ (solve A b) u := by
  have ha : AnalyticAt ℝ A u :=
    (analyticAt_const.add (B.analyticAt u)).congr (.of_forall fun v => (he v).symm)
  have hh : AnalyticAt ℝ Ring.inverse (1-A u) := analyticAt_inverse hu.unit
  have hj : AnalyticAt ℝ (fun x => 1-A x) u := analyticAt_const.sub ha
  exact ((apply ℝ E b).analyticAt _).comp (hh.comp (f:=fun x => 1-A x) hj)

theorem variation (u : U) (hu : ∀ v, IsUnit (1-A v)) (he : ∀ v, A v = A 0 + B v)
    (w : U) :
    fderiv ℝ (solve A b) u w =
      B w (solve A b u) + A u (fderiv ℝ (solve A b) u w) := by
  have ha : HasFDerivAt A B u :=
    (B.hasFDerivAt.const_add (A 0)).congr_of_eventuallyEq (.of_forall he)
  have hd := (solve_analytic A B b u (hu u) he).differentiableAt.hasFDerivAt
  have h := (ha.clm_apply hd).const_add b
  have hh := h.congr_of_eventuallyEq (f₁:=solve A b)
    (.of_forall fun v => (solve_iff A b v (hu v) _).mp rfl)
  exact (congrArg (fun l : U →L[ℝ] E => l w) (hd.unique hh)).trans (add_comm _ _)
end

variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)

def constant (L c : ℝ) : H L ℝ := (memLp_const c).toLp (fun _ => c)
theorem constant_ae (L c : ℝ) : ⇑(constant L c) =ᵐ[interval L] (fun _ => c) :=
  (memLp_const c).coeFn_toLp

def pot (u : H L ℝ) := constant L (-1/4) + (-1/6:ℝ) • u
theorem pot_ae (u : H L ℝ) : ⇑(pot u) =ᵐ[interval L] (fun x => -(1/4 + u x/6)) := by
  filter_upwards [Lp.coeFn_add (constant L (-1/4)) ((-1/6:ℝ) • u),
    Lp.coeFn_smul (-1/6:ℝ) u,constant_ae L (-1/4)] with x hx hy hz
  rw [pot,hx,Pi.add_apply,hy,Pi.smul_apply,hz,smul_eq_mul]
  ring

def A (hL : 0 < L) (u : H L ℝ) := coupled hL (constant L 1) (pot u)
def B (hL : 0 < L) : H L ℝ →L[ℝ] PairPath L →L[ℝ] PairPath L :=
  (compL ℝ (PairPath L) (Path L) (PairPath L) (inr ℝ _ _)).comp
    ((V hL).bilinearComp ((-1/6:ℝ) • ContinuousLinearMap.id ℝ _) (fst ℝ _ _))

theorem pencil (u : H L ℝ) : A hL u = A hL 0 + B hL u := by
  apply ContinuousLinearMap.ext
  intro x
  change (V hL _ x.2,V hL (pot u) x.1) =
    (V hL _ x.2,V hL (pot 0) x.1) + (0,V hL ((-1/6:ℝ) • u) x.1)
  simp only [pot,smul_zero,add_zero,map_add,add_apply,Prod.mk_add_mk]

end Kdv.Proof.SturmTheory
