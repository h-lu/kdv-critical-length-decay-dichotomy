module

public import KdvSolution.Proof.ModelIVP
public import KdvSolution.Proof.PathToMild
public import KdvSolution.Proof.Dependence

/-!
# Lifting the center IVP into the generator domain and linear solution space
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)
variable {T r C A : ℝ} {z : Z N} {w : Stable N} {y : ℝ → Z N}

def totalForce (z : Z N) := q.forceW z + q.defect z

theorem AW_cont : Continuous q.AW := by
  have h₂ := (rhs_hom q.crit (k:=1) (by decide) q.f₂ q.h₂).cont
  have h₃ := (rhs_hom q.crit (k:=2) (by decide) q.f₃ q.h₃).cont
  exact (((M N).subtypeL.comp (generatorM q.crit)).continuous.add h₂).add h₃

theorem velocity_cont : Continuous q.velocityW :=
  (q.lin.cont.add q.dx₂.cont).add q.dx₃.cont

theorem trace_cont : Continuous q.traceW := q.t₂.cont.add q.t₃.cont

theorem force_cont : Continuous q.totalForce := by
  have hd : Continuous q.defect := (q.hom₄.cont.add q.hom₅.cont).add q.hom₆.cont
  have hf : Continuous q.forceW :=
    ((flux q.length).continuous.comp q.velocity_cont).clm_apply q.velocity_cont
  exact hf.add hd

theorem field_eq (z : Z N) :
    fderiv ℝ (Kdv.W q.m) z (q.field z) = q.AW z + q.totalForce z := by
  rw [totalForce,← q.cancels]
  abel

variable {q}

theorem CenterPath.lift (h : q.CenterPath T A z y) :
    DomainPath T (fun t => Kdv.W q.m (y t)) (fun t => q.AW (y t))
      (fun t => q.totalForce (y t)) (fun t => q.velocityW (y t)) (fun t => q.traceW (y t)) := by
  have ha := q.AW_cont.comp_continuousOn h.cont
  have hf := q.force_cont.comp_continuousOn h.cont
  refine ⟨ha,q.velocity_cont.comp_continuousOn h.cont,q.trace_cont.comp_continuousOn h.cont,
    integral_closed hf,primitive_of_within ?_ (ha.add hf),fun t _ => q.jetW _⟩
  intro t ht
  rw [← q.field_eq]
  exact (q.W_analytic (y t)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t (h.dv ht)

theorem CenterPath.linear (h : q.CenterPath T A z y) :
    LinearOn q.length T (Kdv.W q.m z) (fun t => Kdv.W q.m (y t)) (fun t => q.velocityW (y t))
      (fun t => q.totalForce (y t)) (fun t => q.traceW (y t)) := by
  have hh := h.lift.linear q.length
  rw [h.solves.1] at hh
  exact hh

def CenterPath.data (h : q.CenterPath T A z y) : Data (len N) T :=
  (Kdv.W q.m z,h.lift.forcing.toL1 _)

theorem CenterPath.record (h : q.CenterPath T A z y) (hT : 0 < T) :
    (∀ s : Icc (0:ℝ) T, (run q.length hT h.data).1 s = Kdv.W q.m (y s)) ∧
    ⇑(run q.length hT h.data).2.1 =ᵐ[interval T] (fun t => q.velocityW (y t)) ∧
    ⇑(run q.length hT h.data).2.2 =ᵐ[interval T] (fun t => q.traceW (y t)) := by
  have he := (run_spec q.length hT h.data).unique hT h.linear h.lift.forcing.coeFn_toL1
  exact ⟨fun s => he.1 s.2,he.2⟩

theorem CenterPath.discrepancy (h : q.CenterPath T A z y) (hT : 0 < T) :
    ⇑(h.data.2 - nonlinear q.length hT h.data h.data) =ᵐ[interval T]
      (fun t => q.defect (y t)) := by
  have hv : ⇑(velocity q.length hT h.data) =ᵐ[interval T] (fun t => q.velocityW (y t)) :=
    (h.record hT).2.1
  filter_upwards [Lp.coeFn_sub h.data.2 (nonlinear q.length hT h.data h.data),
    h.lift.forcing.coeFn_toL1,nonlinear_ae q.length hT h.data h.data,hv] with s h1 h2 h3 h4
  rw [h1,Pi.sub_apply,h3,h4]
  change (h.lift.forcing.toL1 _) s - _ = _
  rw [h2,totalForce,forceW,add_sub_cancel_left]

end Kdv.Proof.NormalForm
