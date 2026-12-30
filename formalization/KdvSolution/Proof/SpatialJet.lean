module

public import KdvSolution.Proof.ModalDiscriminant
public import KdvSolution.Proof.Classical

/-!
# Calculus for smooth spatial jets in the quadratic forced equations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


structure SpatialJet where
  u : ℝ → ℂ
  v : ℝ → ℂ
  w : ℝ → ℂ
  r : ℝ → ℂ
  du : ∀ t, HasDerivAt u (v t) t
  dv : ∀ t, HasDerivAt v (w t) t
  dw : ∀ t, HasDerivAt w (r t) t
  cr : Continuous r

namespace SpatialJet
variable (X Y : SpatialJet)

theorem cu : Continuous X.u := continuous_iff_continuousAt.mpr fun x => (X.du x).continuousAt
theorem cv : Continuous X.v := continuous_iff_continuousAt.mpr fun x => (X.dv x).continuousAt
theorem cw : Continuous X.w := continuous_iff_continuousAt.mpr fun x => (X.dw x).continuousAt

def act (s : ℝ) (x : ℝ) := X.r x + X.v x - Complex.I*s*X.u x

def add : SpatialJet where
  u := fun t => X.u t + Y.u t
  v := fun t => X.v t + Y.v t
  w := fun t => X.w t + Y.w t
  r := fun t => X.r t + Y.r t
  du t := (X.du t).add (Y.du t)
  dv t := (X.dv t).add (Y.dv t)
  dw t := (X.dw t).add (Y.dw t)
  cr := X.cr.add Y.cr

def scale (c : ℂ) : SpatialJet where
  u := fun t => c * X.u t
  v := fun t => c * X.v t
  w := fun t => c * X.w t
  r := fun t => c * X.r t
  du t := (X.du t).const_mul c
  dv t := (X.dv t).const_mul c
  dw t := (X.dw t).const_mul c
  cr := continuous_const.mul X.cr

def mul : SpatialJet where
  u := fun t => X.u t * Y.u t
  v := fun t => X.v t * Y.u t + X.u t * Y.v t
  w := fun t => X.w t * Y.u t + X.v t * Y.v t + (X.v t * Y.v t + X.u t * Y.w t)
  r := fun t => X.r t * Y.u t + 3*X.w t * Y.v t + 3*X.v t * Y.w t + X.u t * Y.r t
  du t := (X.du t).mul (Y.du t)
  dv t := ((X.dv t).mul (Y.du t)).add ((X.du t).mul (Y.dv t))
  dw t := by
    have h := ((X.dv t).mul (Y.dv t))
    exact ((((X.dw t).mul (Y.du t)).add h).add
      (h.add ((X.du t).mul (Y.dw t)))).congr_deriv (by ring)
  cr := by
    have hXcu := X.cu
    have hXcv := X.cv
    have hXcw := X.cw
    have hXcr := X.cr
    have hYcu := Y.cu
    have hYcv := Y.cv
    have hYcw := Y.cw
    have hYcr := Y.cr
    fun_prop

theorem add_act (s x : ℝ) : (X.add Y).act s x = X.act s x + Y.act s x := by
  simp only [act,add]
  ring

theorem scale_act (c : ℂ) (s x : ℝ) : (X.scale c).act s x = c * X.act s x := by
  simp only [act,scale]
  ring

theorem mul_act (p q x : ℝ) :
    (X.mul Y).act (p+q) x = X.act p x * Y.u x + X.u x * Y.act q x +
      3 * (X.w x * Y.v x + X.v x * Y.w x) := by
  simp only [act,mul,Complex.ofReal_add]
  ring

def line (L : ℝ) : SpatialJet where
  u := fun t => (t:ℂ) - L
  v := fun _ => 1
  w := fun _ => 0
  r := fun _ => 0
  du t := (hasDerivWithinAt_univ.mp (ofReal_deriv t _)).sub_const _
  dv _ := hasDerivAt_const _ _
  dw _ := hasDerivAt_const _ _
  cr := continuous_const

def sine : SpatialJet where
  u := fun t => (Real.sin t:ℂ)
  v := fun t => (Real.cos t:ℂ)
  w := fun t => -(Real.sin t:ℂ)
  r := fun t => -(Real.cos t:ℂ)
  du t := (Real.hasDerivAt_sin t).ofReal_comp
  dv t := by simpa using (Real.hasDerivAt_cos t).ofReal_comp
  dw t := (Real.hasDerivAt_sin t).ofReal_comp.neg
  cr := by fun_prop
end SpatialJet

end Kdv.Proof
