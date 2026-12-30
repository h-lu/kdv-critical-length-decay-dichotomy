module

public import KdvSolution.Proof.Chart

/-!
# Explicit polynomial remainders after third-order cancellation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

def field (z : Z N) := AM z + q.m.K₂ z + q.m.K₃ z

def velocityW (z : Z N) := q.v₁ z + q.v₂ z + q.v₃ z

def AW (z : Z N) : State N :=
  (AM z:State N) + rhs q.F₂ q.m.H₂ z + rhs q.F₃ q.m.H₃ z

def traceW (z : Z N) := q.m.τ₂ z + q.m.τ₃ z

def forceW (z : Z N) := flux q.length (q.velocityW z) (q.velocityW z)

theorem jetW (z : Z N) : KJet (Kdv.W q.m z) (q.AW z) (q.velocityW z) (q.traceW z) := by
  simpa only [Kdv.W,AW,velocityW,traceW,zero_add] using ((q.j₁ z).add (q.j₂ z)).add (q.j₃ z)

theorem forceW_spec (z : Z N) :
    Bilinear (Kdv.W q.m z) (Kdv.W q.m z) (q.forceW z) := by
  have hv := (zero_iff_edge q.length.le).mpr (q.jetW z).1
  simpa only [forceW,symFlux_self] using produces q.length hv hv

theorem DW (z v : Z N) :
    fderiv ℝ (Kdv.W q.m) z v =
      (v:State N) + fderiv ℝ q.m.H₂ z v + fderiv ℝ q.m.H₃ z v := by
  have he : HasFDerivAt (Kdv.W q.m)
      ((M N).subtypeL + fderiv ℝ q.m.H₂ z + fderiv ℝ q.m.H₃ z) z :=
    ((M N).subtypeL.hasFDerivAt.add (q.h₂.diff z).hasFDerivAt).add (q.h₃.diff z).hasFDerivAt
  rw [he.fderiv]
  rfl

def E₄ (z : Z N) :=
  fderiv ℝ q.m.H₂ z (q.m.K₃ z) + fderiv ℝ q.m.H₃ z (q.m.K₂ z) -
    (2:ℝ) • symFlux q.length (q.v₁ z) (q.v₃ z) - symFlux q.length (q.v₂ z) (q.v₂ z)
def E₅ (z : Z N) := fderiv ℝ q.m.H₃ z (q.m.K₃ z) -
    (2:ℝ) • symFlux q.length (q.v₂ z) (q.v₃ z)
def E₆ (z : Z N) := -symFlux q.length (q.v₃ z) (q.v₃ z)

def defect (z : Z N) := q.E₄ z + q.E₅ z + q.E₆ z

theorem hom₄ : Homogeneous 4 q.E₄ :=
  ((((q.h₂.derivative (k:=1) (by decide)).apply q.k₃).add
    ((q.h₃.derivative (k:=2) (by decide)).apply q.k₂)).sub
    ((q.lin.bilin q.dx₃ (symFlux q.length)).smul 2)).sub (q.dx₂.bilin q.dx₂ (symFlux q.length))

theorem hom₅ : Homogeneous 5 q.E₅ :=
  ((q.h₃.derivative (k:=2) (by decide)).apply q.k₃).sub
    ((q.dx₂.bilin q.dx₃ (symFlux q.length)).smul 2)

theorem hom₆ : Homogeneous 6 q.E₆ := by
  unfold E₆
  simpa only [neg_one_smul] using (q.dx₃.bilin q.dx₃ (symFlux q.length)).smul (-1)

theorem cancels (z : Z N) :
    fderiv ℝ (Kdv.W q.m) z (q.field z) - q.AW z - q.forceW z = q.defect z := by
  rw [q.DW,forceW,← symFlux_self,AW,rhs,rhs,← q.k₂_eq,← q.k₃_eq,q.eq₂,q.eq₃]
  simp only [field,velocityW,defect,E₄,E₅,E₆,map_add,add_apply,Submodule.coe_add,
    two_smul,symFlux_comm q.length (q.v₂ z) (q.v₁ z),symFlux_comm q.length (q.v₃ z) (q.v₁ z),
    symFlux_comm q.length (q.v₃ z) (q.v₂ z)]
  abel

end Kdv.Proof.NormalForm
