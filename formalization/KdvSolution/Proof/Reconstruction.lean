module

public import KdvSolution.Proof.Coordinates

/-!
# The normalized rotations and Pythagoras formula (2.9)
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

def turn (N : ℕ) (a : Pair) (t : ℝ) := Complex.exp (-Complex.I * freq N a * t)

theorem plane_cos (ha : a ∈ positive N) (hb : b ∈ positive N) (u : ℂ) :
    ⟪planeVector N a u,cosMode N b⟫_ℝ = if a=b then 6*len N*u.re else 0 := by
  rw [planeVector,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    cos_inner_cos ha hb,sin_inner_cos ha hb]
  split <;> ring

theorem plane_sin (ha : a ∈ positive N) (hb : b ∈ positive N) (u : ℂ) :
    ⟪planeVector N a u,sinMode N b⟫_ℝ = if a=b then -(6*len N*u.im) else 0 := by
  rw [planeVector,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    cos_inner_sin ha hb,sin_inner_sin ha hb]
  split <;> ring

theorem plane_phi (hs : Stationary N) (ha : a ∈ positive N) (u : ℂ) :
    ⟪planeVector N a u,φ N⟫_ℝ = 0 := by
  rw [real_inner_comm,planeVector,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    phi_cos hs ha,phi_sin hs ha]
  ring

theorem c_rotate (h : Critical N) (t : ℝ) (z : Z N) : c (R t z) = c z := by
  by_cases hs : Stationary N
  · have hh := c_phi hs (R t z)
    rw [coe_R,synthesize,inner_add_left,real_inner_smul_left,phi_self hs,sum_inner,
      Finset.sum_eq_zero (fun a ha => plane_phi hs ha _),add_zero,mul_comm (c z)] at hh
    have := len_pos h
    exact (mul_left_cancel₀ (show 3*len N/2 ≠ 0 by positivity) hh).symm
  rw [c_zero_of hs,c_zero_of hs]

theorem amp_rotate (ha : a ∈ positive N) (t : ℝ) (z : Z N) :
    amplitude (R t z) a = turn N a t * amplitude z a := by
  have h : Critical N := ⟨a,pos_pair ha⟩
  have ec : ⟪c z • φ N,cosMode N a⟫_ℝ = 0 := by
    by_cases hs : Stationary N
    · rw [real_inner_smul_left,phi_cos hs ha,mul_zero]
    rw [c_zero_of hs,zero_smul,inner_zero_left]
  have es : ⟪c z • φ N,sinMode N a⟫_ℝ = 0 := by
    by_cases hs : Stationary N
    · rw [real_inner_smul_left,phi_sin hs ha,mul_zero]
    rw [c_zero_of hs,zero_smul,inner_zero_left]
  have hl : (6:ℝ)*len N ≠ 0 := mul_ne_zero (by norm_num) (len_pos h).ne'
  apply Complex.ext
  · apply mul_left_cancel₀ hl
    rw [← amp_cos h,coe_R,synthesize,inner_add_left,ec,zero_add,sum_inner,
      Finset.sum_eq_single_of_mem a ha,plane_cos ha ha,ite_eq_left rfl]
    · rfl
    · intro i hi hne; rw [plane_cos hi ha,ite_eq_right hne]
  · apply mul_left_cancel₀ hl
    apply neg_injective
    rw [← amp_sin h,coe_R,synthesize,inner_add_left,es,zero_add,sum_inner,
      Finset.sum_eq_single_of_mem a ha,plane_sin ha ha,ite_eq_left rfl]
    · rfl
    · intro i hi hne; rw [plane_sin hi ha,ite_eq_right hne]

theorem rotate_zero (h : Critical N) (z : Z N) : R 0 z = z := by
  apply coord_ext h (c_rotate h _ _)
  intro a ha
  rw [amp_rotate ha]; simp [turn]

theorem synth_zero (h : Critical N) (z : Z N) : synthesize 0 z = (z:State N) := by
  rw [← coe_R,rotate_zero h]

theorem rotate_add (h : Critical N) (s t : ℝ) (z : Z N) :
    R (s+t) z = R s (R t z) := by
  apply coord_ext h
  · simp only [c_rotate h]
  · intro a ha
    rw [amp_rotate ha,amp_rotate ha,amp_rotate ha]
    simp only [turn,Complex.ofReal_add,mul_add,Complex.exp_add,mul_assoc]

theorem modal_energy (h : Critical N) (z : Z N) :
    ‖z‖^2 = X z + ∑ a ∈ positive N, Y z a := by
  have ht : ⟪(z:State N),synthesize 0 z⟫_ℝ = ‖z‖^2 := by
    rw [synth_zero h,real_inner_self_eq_norm_sq]; rfl
  rw [← ht,synthesize,inner_add_right,inner_sum]
  congr 1
  · rw [real_inner_smul_right,X]
    by_cases hs : Stationary N
    · rw [c_phi hs]; ring
    · rw [c_zero_of hs]; ring
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,planeVector,
    inner_sub_right,real_inner_smul_right,amp_cos h,amp_sin h,Y,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem norm_rotate (h : Critical N) (t : ℝ) (z : Z N) : ‖R t z‖ = ‖z‖ := by
  have he : ‖R t z‖^2 = ‖z‖^2 := by
    rw [modal_energy h,modal_energy h z,X,X,c_rotate h]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [Y,Y,amp_rotate ha,norm_mul]
    have hm : ‖turn N a t‖ = 1 := by
      rw [turn,Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
    rw [hm,one_mul]
  nlinarith [norm_nonneg (R t z),norm_nonneg z]

theorem period_pos (h : Critical N) : 0 < period N := by
  have := rho_pos h
  unfold period; positivity

theorem rotate_period (h : Critical N) (t : ℝ) (z : Z N) :
    R (t+period N) z = R t z := by
  suffices R (period N) z = z by rw [rotate_add h,this]
  apply coord_ext h (c_rotate h _ _)
  intro a ha
  rw [amp_rotate ha,turn,period]
  have he : (ρ N:ℂ)^3 * freq N a = numerator a := by exact_mod_cast scale_freq h a
  rw [show -Complex.I*freq N a*((2*π*ρ N^3:ℝ):ℂ) =
      ((-numerator a:ℤ):ℂ)*(2*π*Complex.I) by push_cast; rw [← he]; ring,
      Complex.exp_int_mul_two_pi_mul_I,one_mul]

end Kdv.Proof
