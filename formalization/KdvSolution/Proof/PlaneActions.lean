module

public import KdvSolution.Proof.PlaneInvariant
public import KdvSolution.Proof.StationaryCubic

/-!
# Unscaled and rescaled action equations with the right derivative at zero
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a i : Pair} {z v : Z N} {t : ℝ}

variable {s : Set ℝ} {u : ℝ → Z N}

theorem X_deriv (hu : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun x => X (u x)) (3*len N*c (u t)*c v) s t := by
  have h : HasDerivWithinAt (fun x => c (u x)) (c v) s t :=
    (standing N).hasFDerivAt.comp_hasDerivWithinAt t hu
  simp only [X,sq]
  apply ((h.fun_mul h).const_mul (3*len N/2)).congr_deriv
  ring

theorem Y_deriv (ha : a ∈ positive N) (hp : ∀ x ∈ s, OnPlane a (u x)) (ht : t ∈ s)
    (hu : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun x => Y (u x) a)
      (2*inner ℝ (u t) v - 3*len N*c (u t)*c v) s t := by
  apply (hu.norm_sq.sub (X_deriv hu)).congr_of_mem _ ht
  intro x hx
  simp only [Pi.sub_apply,plane_energy ha (hp x hx),add_sub_cancel_left]

namespace NormalForm
variable (q : NormalForm N)

theorem c_k₃ (z : Z N) : c (q.m.K₃ z) = -(len N/12) * c z^3 := by
  by_cases hs : Stationary N
  · exact q.stationary_cubic hs z
  simp [c_zero_of hs]

theorem c_F (z : Z N) : c (F q.m z) = c z/2 - len N/12 * c z^3 := by
  have h : standing N (F q.m z) =
      (1/2:ℝ)*standing N z + standing N (q.m.K₃ z) := by
    rw [F,Kdv.dilate,map_add,map_smul,smul_eq_mul]
  change c (F q.m z) = (1/2:ℝ)*c z + c (q.m.K₃ z) at h
  rw [h,q.c_k₃]
  ring

theorem Φ_X (z : Z N) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => X (q.Φ s z)) (-(X (q.Φ t z)^2)/9) (Ici 0) t := by
  apply (X_deriv (q.Φ_path z t ht)).congr_deriv
  rw [q.c_k₃,X]
  ring

theorem D_plane (ha : a ∈ positive N) (hz : OnPlane a z) :
    D q.m z = X z^2/9 + b N a*X z*Y z a + δ N a*Y z a^2 :=
  (q.parseval z).trans (plane_quartic q.crit ha hz)

theorem Φ_Y (ha : a ∈ positive N) (h : separated N a) (hz : OnPlane a z) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Y (q.Φ s z) a)
      (-(b N a*X (q.Φ t z)*Y (q.Φ t z) a) - δ N a*Y (q.Φ t z) a^2) (Ici 0) t := by
  have hp (s : ℝ) (hs : s ∈ Ici (0:ℝ)) := q.Φ_plane ha h hz (show 0 ≤ s from hs)
  apply (Y_deriv ha hp ht (q.Φ_path z t ht)).congr_deriv
  dsimp only
  rw [q.radial,q.D_plane ha (hp t ht),q.c_k₃,X]
  ring

theorem line_F (z : Z N) :
    HasDerivAt (fun s : ℝ => z + s • F q.m z) (F q.m z) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (F q.m z)).const_add z

theorem F_X (z : Z N) :
    HasDerivAt (fun s : ℝ => X (z + s • F q.m z)) (X z*(1-X z/9)) 0 := by
  apply hasDerivWithinAt_univ.mp
  apply (X_deriv (q.line_F z).hasDerivWithinAt).congr_deriv
  simp only [zero_smul,add_zero,q.c_F,X]
  ring

theorem F_radial (z : Z N) :
    2*inner ℝ z (F q.m z) = ‖z‖^2 - D q.m z := by
  rw [show F q.m z = (1/2:ℝ) • z + q.m.K₃ z from rfl,inner_add_right]
  erw [real_inner_smul_right z,real_inner_self_eq_norm_sq]
  linarith [q.radial z]

theorem F_Y (ha : a ∈ positive N) (h : separated N a) (hz : OnPlane a z) :
    HasDerivAt (fun s : ℝ => Y (z+s • F q.m z) a)
      (Y z a*(1-b N a*X z-δ N a*Y z a)) 0 := by
  have hp (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : OnPlane a (z+s • F q.m z) :=
    (modalPlane N a).add_mem hz ((modalPlane N a).smul_mem s (q.F_plane ha h hz))
  apply hasDerivWithinAt_univ.mp
  apply (Y_deriv ha hp (mem_univ _) (q.line_F z).hasDerivWithinAt).congr_deriv
  simp only [zero_smul,add_zero,q.F_radial,q.c_F,q.D_plane ha hz,plane_energy ha hz,X]
  ring

end NormalForm

end Kdv.Proof
