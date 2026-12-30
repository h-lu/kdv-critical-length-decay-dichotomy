module

public import KdvSolution.Proof.ObjectiveRadius

/-!
# Constant dissipation on unit spheres in dimensions one and two
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a : Pair} {z : Z N} {p x y t : ℝ}

theorem modal_stationary (h : Critical N) (h0 : positive N = ∅) (z : Z N) :
    ‖z‖^2 = X z := by simpa only [h0,Finset.sum_empty,add_zero] using modal_energy h z

theorem X_absent (hs : ¬Stationary N) (z : Z N) : X z = 0 := by simp [X,c_zero_of hs]

namespace NormalForm

variable (m : NormalForm N)

theorem constant_radius (test : DoubleTest N) {d : ℝ}
    (hd : ∀ z ∈ sphereM N, D m.m z = d) :
    m.radius = (Real.sqrt d)⁻¹ := by
  obtain ⟨lo,hi,he,_⟩ := m.extrema test
  obtain ⟨x,hx,rfl⟩ := he.2.2.1.1
  obtain ⟨y,hy,rfl⟩ := he.2.2.2.1
  have h := m.radius_bounds he
  rw [hd x hx,hd y hy] at h
  exact h.2.antisymm h.1

theorem radius_one (test : DoubleTest N) (hd : dim N = 1) : m.radius = 3 := by
  have h0 := (dim_one hd).2
  have hs : signed N = ∅ := by simp [signed_union,h0]
  have h (z : Z N) (hz : z ∈ sphereM N) : D m.m z = 1/9 := by
    have he := modal_stationary m.crit h0 z
    rw [sphere_norm.mp hz,one_pow] at he
    simp [m.parseval,quartic,h0,← he,sums,interactions,hs]
  rw [m.constant_radius test h]
  have h1 : Real.sqrt (1/9) = (3:ℝ)⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [h1,inv_inv]

theorem radius_two (test : DoubleTest N) (hs : ¬Stationary N) (ha : positive N = {a}) :
    m.radius = oscillatory N a := by
  apply m.constant_radius test (d:=δ N a)
  intro z hz
  have hm := only_support ha z
  have he := plane_energy (only_mode ha) hm
  rw [sphere_norm.mp hz,one_pow,X_absent hs,zero_add] at he
  rw [m.D_plane (only_mode ha) hm,X_absent hs,← he]
  ring

end NormalForm

end Kdv.Proof
