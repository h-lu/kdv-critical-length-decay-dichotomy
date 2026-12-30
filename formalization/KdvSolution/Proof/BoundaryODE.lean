module

public import KdvSolution.Proof.Indices

/-!
# Scalar first integrals for the third-order boundary value problem
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L σ : ℝ} {a b : ℂ} {u v w : ℝ → ℂ}

/-- Spatial equations without the endpoint data. -/
def System (L σ : ℝ) (u v w : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x ∧
    HasDerivWithinAt v (w x) (Icc 0 L) x ∧
    HasDerivWithinAt w (Complex.I * σ * u x - v x) (Icc 0 L) x

/-- Homogeneous boundary map on the ODE solution space. -/
def ZeroBC (L σ : ℝ) : Prop := ∀ u v w, System L σ u v w →
  u 0 = 0 → u L = 0 → v L = 0 → ∀ x ∈ Icc 0 L, u x = 0 ∧ v x = 0 ∧ w x = 0

theorem ofReal_deriv (x : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun t : ℝ => (t:ℂ)) 1 s x := by
  simpa using (hasDerivAt_id' x).hasDerivWithinAt (s := s) |>.ofReal_comp

theorem exp_deriv (a : ℂ) (x : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun t : ℝ => Complex.exp (a*t)) (a*Complex.exp (a*x)) s x := by
  exact ((ofReal_deriv x s).const_mul a).cexp.congr_deriv (by ring)

theorem scalar_solution (hL : 0 < L)
    (h : ∀ x ∈ Icc 0 L, HasDerivWithinAt u (a*u x) (Icc 0 L) x) :
    ∀ x ∈ Icc 0 L, u x = Complex.exp (a*x)*u 0 := by
  let f := fun t : ℝ => Complex.exp (-a*t)*u t
  have hd (x) (hx : x ∈ Icc 0 L) : HasDerivWithinAt f 0 (Icc 0 L) x := by
    exact ((exp_deriv (-a) x _).mul (h x hx)).congr_deriv (by ring)
  have hd' (x) (hx : x ∈ Icc 0 L) : fderivWithin ℝ f (Icc 0 L) x = 0 := by
    rw [(hd x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL x hx)]
    simp
  intro x hx
  have hf := (convex_Icc (0:ℝ) L).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hd t ht).differentiableWithinAt) hd' hx (left_mem_Icc.mpr hL.le)
  simp only [f,neg_mul,Complex.exp_neg,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    inv_one,one_mul] at hf
  rw [← hf,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

theorem System.sub {u' v' w' : ℝ → ℂ} (h : System L σ u v w) (h' : System L σ u' v' w') :
    System L σ (u-u') (v-v') (w-w') := by
  intro x hx
  obtain ⟨h0,h1,h2⟩ := h x hx
  obtain ⟨h0',h1',h2'⟩ := h' x hx
  exact ⟨h0.sub h0',h1.sub h1',(h2.sub h2').congr_deriv (by simp only [Pi.sub_apply]; ring)⟩

/-- Left eigenvector of the companion system at the exponent a. -/
def moment (a : ℂ) (u v w : ℝ → ℂ) (x : ℝ) := w x + a*v x + (a^2+1)*u x

theorem System.moment_deriv (h : System L σ u v w)
    (ha : a^3+a = Complex.I*σ) (x : ℝ) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (moment a u v w) (a*moment a u v w x) (Icc 0 L) x := by
  obtain ⟨h0,h1,h2⟩ := h x hx
  refine ((h2.add (h1.const_mul a)).add (h0.const_mul (a^2+1))).congr_deriv ?_
  unfold moment
  linear_combination -u x * ha

theorem System.conserved (h : System L σ u v w) (hL : 0 < L)
    (ha : a^3+a = Complex.I*σ) :
    ∀ x ∈ Icc 0 L, moment a u v w x = Complex.exp (a*x)*moment a u v w 0 :=
  scalar_solution hL (h.moment_deriv ha)

/-- The generalized left eigenvector at a repeated root.
The linear factor in x supplies the missing independent equation. -/
theorem System.repeated (h : System L σ u v w) (hL : 0 < L)
    (ha : a^3+a = Complex.I*σ) (hd : 3*a^2+1 = 0) :
    ∀ x ∈ Icc 0 L, v x + 2*a*u x - (x:ℂ)*moment a u v w x =
      Complex.exp (a*x)*(v 0 + 2*a*u 0) := by
  let f := fun x : ℝ => v x + 2*a*u x - (x:ℂ)*moment a u v w x
  have hf (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivWithinAt f (a*f x) (Icc 0 L) x := by
    obtain ⟨hu,hv,-⟩ := h x hx
    refine ((hv.add (hu.const_mul (2*a))).sub ((ofReal_deriv x _).mul
      (h.moment_deriv ha x hx))).congr_deriv ?_
    unfold f moment
    linear_combination -u x * hd
  simpa only [f,Complex.ofReal_zero,zero_mul,sub_zero] using scalar_solution hL hf

theorem System.endpoint (h : System L σ u v w) (hL : 0 < L) (ha : a^3+a = Complex.I*σ)
    (u0 : u 0 = 0) (uL : u L = 0) (vL : v L = 0) :
    w L = Complex.exp (a*L)*(w 0+a*v 0) := by
  simpa only [moment,uL,u0,vL,mul_zero,add_zero] using
    h.conserved hL ha L (right_mem_Icc.mpr hL.le)

theorem System.zero_initial (h : System L σ u v w) (hL : 0 < L)
    (ha : a^3+a = Complex.I*σ) (hb : b^3+b = Complex.I*σ) (hab : a ≠ b)
    (u0 : u 0 = 0) (v0 : v 0 = 0) (w0 : w 0 = 0) :
    ∀ x ∈ Icc 0 L, u x = 0 ∧ v x = 0 ∧ w x = 0 := by
  have m {z : ℂ} (hz : z^3+z = Complex.I*σ) (x) (hx : x ∈ Icc 0 L) :
      w x + z*v x + (z^2+1)*u x = 0 := by
    simpa [moment,u0,v0,w0] using h.conserved hL hz x hx
  have s (x) (hx : x ∈ Icc 0 L) : v x = -(a+b)*u x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination m ha x hx - m hb x hx
  intro x hx
  have hu : u x = 0 := by
    rw [scalar_solution hL (a := -(a+b)) (u := u) (fun t ht =>
      (h t ht).1.congr_deriv (s t ht)) x hx,u0,mul_zero]
  have hv : v x = 0 := by rw [s x hx,hu,mul_zero]
  exact ⟨hu,hv,by simpa [hu,hv] using m ha x hx⟩

theorem unique_boundary {N : ℕ} {α : ℂ} (hz : ZeroBC (len N) σ)
    (h : Boundary N σ α u v w) : UniqueBoundary N σ α (v 0) := by
  refine ⟨u,v,w,h,rfl,?_⟩
  intro u' v' w' h'
  have hu : System (len N) σ u v w := h.2.2.2
  have hu' : System (len N) σ u' v' w' := h'.2.2.2
  have he := hz _ _ _ (hu'.sub hu) (by simp [h.1,h'.1]) (by simp [h.2.1,h'.2.1])
    (by simp [h.2.2.1,h'.2.2.1])
  exact ⟨fun x hx => sub_eq_zero.mp (he x hx).1,
    fun x hx => sub_eq_zero.mp (he x hx).2.1,fun x hx => sub_eq_zero.mp (he x hx).2.2⟩

end Kdv.Proof
