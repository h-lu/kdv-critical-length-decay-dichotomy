module

public import KdvSolution.Proof.StableDecay

/-!
# Real-linear maps, smooth rotations and infinitesimal generator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

def standing (N : ℕ) : Z N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := c
      map_add' := by
        intro x y
        simp only [c,Submodule.coe_add,inner_add_left]
        split <;> ring
      map_smul' := by
        intro r x
        simp only [c,Submodule.coe_smul_of_tower,real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
        split <;> ring }

def oscillating (N : ℕ) (a : Pair) : Z N →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => amplitude x a
      map_add' := by
        intro x y
        simp only [amplitude,Submodule.coe_add,inner_add_left,Complex.ofReal_add]
        ring
      map_smul' := by
        intro r x
        simp only [amplitude,Submodule.coe_smul_of_tower,real_inner_smul_left,RingHom.id_apply,
          Complex.ofReal_mul,Complex.real_smul]
        ring }

def planeMap (N : ℕ) (a : Pair) : ℂ →L[ℝ] State N :=
  (2 • Complex.reCLM).smulRight (cosMode N a) -
  (2 • Complex.imCLM).smulRight (sinMode N a)

theorem planeMap_apply (N : ℕ) (a : Pair) (u : ℂ) :
    planeMap N a u = planeVector N a u := by
  simp [planeMap,planeVector,two_smul,two_mul]

def rotation (h : Critical N) (t : ℝ) : Z N →L[ℝ] Z N :=
  LinearMap.toContinuousLinearMap
    { toFun := R t
      map_add' := by
        intro x y
        apply coord_ext h
        · change standing N (R t (x+y)) = standing N (R t x + R t y)
          rw [map_add]
          change c _ = c _ + c _
          rw [c_rotate h,c_rotate h,c_rotate h]
          exact map_add (standing N) _ _
        intro a ha
        change oscillating N a (R t (x+y)) = oscillating N a (R t x + R t y)
        rw [map_add]
        change amplitude _ a = amplitude _ a + amplitude _ a
        rw [amp_rotate ha,amp_rotate ha,amp_rotate ha]
        rw [show amplitude (x+y) a = _ from map_add (oscillating N a) x y,mul_add]
        rfl
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply]
        apply coord_ext h
        · rw [c_rotate h,show c (r • x) = r • c x from map_smul (standing N) r x,
            show c (r • R t x) = r • c (R t x) from map_smul (standing N) r (R t x),c_rotate h]
        intro a ha
        rw [amp_rotate ha,show amplitude (r • x) a = r • amplitude x a from
          map_smul (oscillating N a) r x,show amplitude (r • R t x) a = r • amplitude (R t x) a
          from map_smul (oscillating N a) r (R t x),amp_rotate ha,mul_smul_comm] }

theorem R_add (h : Critical N) (t : ℝ) (x y : Z N) : R t (x+y) = R t x + R t y :=
  map_add (rotation h t) x y

theorem R_smul (h : Critical N) (t c : ℝ) (x : Z N) : R t (c • x) = c • R t x :=
  map_smul (rotation h t) c x

theorem R_smooth (z : Z N) : Differentiable ℝ (fun t => R t z) := by
  unfold R synthesize planeVector
  fun_prop

theorem R_joint (N : ℕ) : Continuous (fun p : ℝ × Z N => R p.1 p.2) := by
  unfold R synthesize
  simp only [← planeMap_apply,show c = fun x : Z N => standing N x from rfl,
    show @amplitude N = fun x a => oscillating N a x from rfl]
  fun_prop

end Kdv.Proof
