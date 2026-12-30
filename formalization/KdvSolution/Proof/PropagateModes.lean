module

public import KdvSolution.Proof.PointSpectrum
public import KdvSolution.Proof.ScalarMap

/-!
# Identifying the actual semigroup with the modal rotations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p t : ℝ} {N : ℕ} {a : Pair}

theorem Tone.propagate (hL : 0 < L) {u : H L ℂ} (h : Tone p u) (ht : 0 ≤ t) :
    (maximal hL ℂ).S t u = Complex.exp (-Complex.I*p*t) • u := by
  let e := fun s : ℝ => Complex.exp (-Complex.I*p*s)
  symm
  apply (maximal hL ℂ).unique_solution (f:=fun s => e s • u)
    (g:=fun s => e s • ((-Complex.I*p) • u)) h (by simp [e]) ht
    (by unfold e; fun_prop)
  · intro s hs
    apply ((exp_deriv (-Complex.I*p) s _).smul_const u).congr_deriv
    rw [smul_smul,mul_comm]
  exact fun s _ => (maximal hL ℂ).smul (e s) h

theorem cos_as_real (N : ℕ) (a : Pair) : realPart (len N) (psiH N a) = cosMode N a := by
  unfold cosMode
  apply Lp.ext
  refine EventuallyEq.trans ?_ (sampled_ae _).symm
  filter_upwards [realPart_ae (psiH N a),psiH_ae N a] with t ht he
  rw [ht,he]

theorem sin_as_imag (N : ℕ) (a : Pair) : imagPart (len N) (psiH N a) = sinMode N a := by
  unfold sinMode
  apply Lp.ext
  refine EventuallyEq.trans ?_ (sampled_ae _).symm
  filter_upwards [imagPart_ae (psiH N a),psiH_ae N a] with t ht he
  rw [ht,he]

theorem plane_real (N : ℕ) (a : Pair) (d : ℂ) :
    planeVector N a d = (2:ℝ) • realPart (len N) (d • psiH N a) := by
  rw [planeVector,← cos_as_real,← sin_as_imag]
  let x := psiH N a
  let r := realPart (len N)
  let m := imagPart (len N)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((2*d.re) • r x) ((2*d.im) • m x),
    Lp.coeFn_smul (2*d.re) (r x),Lp.coeFn_smul (2*d.im) (m x),realPart_ae x,imagPart_ae x,
    Lp.coeFn_smul (2:ℝ) (r (d•x)),realPart_ae (d•x),Lp.coeFn_smul d x]
    with s h1 h2 h3 h4 h5 h6 h7 h8
  change ((2*d.re) • r x - (2*d.im) • m x) s = ((2:ℝ) • r (d•x)) s
  rw [h1,Pi.sub_apply,h2,h3,h6,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [r,m,h4,h5,h7,h8,Pi.smul_apply,smul_eq_mul,Complex.mul_re]
  ring

abbrev semi (h : Critical N) := (maximal (len_pos h) ℝ).S

theorem S_plane (h : Critical N) (ha : a ∈ positive N) (ht : 0 ≤ t) (d : ℂ) :
    semi h t (planeVector N a d) = planeVector N a (turn N a t*d) := by
  rw [plane_real,plane_real,map_smul]
  congr 1
  rw [semi,realPart,S_post (len_pos h) Complex.reCLM ht,map_smul,
    (psi_tone (pos_pair ha)).propagate (len_pos h) ht,smul_smul,mul_comm d]
  rfl

theorem S_phi (h : Critical N) (hs : Stationary N) (ht : 0 ≤ t) : semi h t (φ N) = φ N := by
  obtain ⟨n,hn⟩ := stationary_pair hs
  have hf : freq N (n,n) = 0 := by simp [freq,numerator]
  have he : semi h t (cosMode N (n,n)) = cosMode N (n,n) := by
    rw [← cos_as_real,semi,realPart,S_post (len_pos h) Complex.reCLM ht,
      (psi_tone hn).propagate (len_pos h) ht,hf]
    simp
  rw [diagonal_cos hn,map_smul] at he
  exact smul_right_injective (State N) (show (-2:ℝ) ≠ 0 by norm_num) he

theorem S_mode (h : Critical N) (ht : 0 ≤ t) (z : Z N) :
    semi h t (z:State N) = (R t z : State N) := by
  have h0 : semi h t (c z • φ N) = c z • φ N := by
    by_cases hs : Stationary N
    · rw [map_smul,S_phi h hs ht]
    rw [c_zero_of hs,zero_smul,map_zero]
  rw [coe_R,← synth_zero h z,synthesize,synthesize,map_add,map_sum,h0]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  simpa only [turn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] using S_plane h ha ht
    (amplitude z a)

end Kdv.Proof
