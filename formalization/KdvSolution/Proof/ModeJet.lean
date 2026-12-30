module

public import KdvSolution.Proof.Waves
public import KdvSolution.Proof.Modes

/-!
# The modal functions, all boundary values and Green's identity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

def rate (N : ℕ) (a : Pair) (j : Fin 3) := Complex.I * (wave N a j:ℂ)
def jet (N : ℕ) (a : Pair) (n : ℕ) := series (rate N a) (fun j => (weight N a j:ℂ)) n

theorem rate_eq (N : ℕ) (a : Pair) (j : Fin 3) :
    rate N a j = exponent N (raw a j) := by
  rw [rate,as_wave,exponent]
  push_cast
  ring

theorem rate_end (ha : a ∈ pairs N) (i : Fin 3) :
    Complex.exp (rate N a i * len N) = phase N (freq N a) := by
  have h : Critical N := ⟨a,ha⟩
  rw [rate_eq,exponent_endpoint h]
  exact exp_of_integral_residue (residue (raw_root ha i)) (scale_freq h a)

theorem jet_deriv (N : ℕ) (a : Pair) (n : ℕ) (x : ℝ) :
    HasDerivAt (jet N a n) (jet N a (n+1) x) x :=
  hasDerivWithinAt_univ.mp (series_deriv _ _ _ _ _)

theorem jet_cont (N : ℕ) (a : Pair) (n : ℕ) : Continuous (jet N a n) :=
  continuous_iff_continuousAt.mpr fun x => (jet_deriv N a n x).continuousAt

theorem jet_base (N : ℕ) (a : Pair) : jet N a 0 = ψ N a := by
  funext x
  simp [jet,series,ψ,rate]

theorem psi_cont (N : ℕ) (a : Pair) : Continuous (ψ N a) := by
  rw [← jet_base]
  exact jet_cont _ _ _

theorem jet_end (ha : a ∈ pairs N) (n : ℕ) :
    jet N a n (len N) = jet N a n 0 * phase N (freq N a) := by
  simp only [jet,series,rate_end ha,mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    Finset.sum_mul]

theorem jet_initial (N : ℕ) (a : Pair) : jet N a 0 0 = 0 ∧ jet N a 1 0 = 0 := by
  constructor
  · simpa [jet,series] using (congrArg Complex.ofReal (weight_zero N a))
  · have he := congrArg Complex.ofReal (weight_wave_zero N a)
    push_cast at he
    simp only [jet,series_initial,pow_one,rate]
    simp_rw [← mul_assoc, mul_comm _ Complex.I,mul_assoc,← Finset.mul_sum,he,mul_zero]

theorem jet_ends (ha : a ∈ pairs N) :
    jet N a 0 (len N) = 0 ∧ jet N a 1 (len N) = 0 := by
  rw [jet_end ha,jet_end ha,(jet_initial N a).1,(jet_initial N a).2,zero_mul]
  exact ⟨rfl,rfl⟩

theorem rate_root (ha : a ∈ pairs N) (i : Fin 3) :
    rate N a i ^ 3 + rate N a i = Complex.I * freq N a := by
  have he := congrArg Complex.ofReal (wave_cubic ha i)
  push_cast at he
  rw [rate,mul_pow,pow_succ Complex.I 2,Complex.I_sq,← he]
  ring

theorem jet_third (ha : a ∈ pairs N) (x : ℝ) :
    HasDerivAt (jet N a 2) (Complex.I * freq N a * jet N a 0 x - jet N a 1 x) x := by
  apply (jet_deriv N a 2 x).congr_deriv
  simp only [jet,series,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← rate_root ha i]
  ring

theorem int_eq_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → E} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) : (∫ x, g x ∂interval L) = f L - f 0 := by
  rw [interval,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hg.intervalIntegrable _ _)

theorem mode_pair_zero (ha : a ∈ pairs N) (hb : b ∈ pairs N)
    (hne : freq N a + freq N b ≠ 0) :
    (∫ x, ψ N a x * ψ N b x ∂interval (len N)) = 0 := by
  let f (x : ℝ) :=
    jet N a 2 x * jet N b 0 x - jet N a 1 x * jet N b 1 x +
      jet N a 0 x * jet N b 2 x + jet N a 0 x * jet N b 0 x
  let k := Complex.I * ((freq N a:ℂ) + freq N b)
  have hne' : k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hne)
  have hf (x : ℝ) : HasDerivAt f (k * (jet N a 0 x * jet N b 0 x)) x := by
    have ha0 := jet_deriv N a 0 x
    have hb0 := jet_deriv N b 0 x
    have hd := ((((jet_third ha x).fun_mul hb0).fun_sub
      ((jet_deriv N a 1 x).fun_mul (jet_deriv N b 1 x))).fun_add
      (ha0.fun_mul (jet_third hb x))).fun_add (ha0.fun_mul hb0)
    apply hd.congr_deriv
    dsimp [k]
    ring
  have h := int_eq_sub (len_pos (N:=N) ⟨a,ha⟩).le hf
    (continuous_const.mul ((jet_cont _ _ _).mul (jet_cont _ _ _)))
  rw [integral_const_mul] at h
  simp only [f,(jet_ends ha).1,(jet_ends ha).2,(jet_ends hb).1,
    (jet_initial N a).1,(jet_initial N a).2,(jet_initial N b).1,
    zero_mul,mul_zero,sub_zero,add_zero] at h
  rw [← jet_base,← jet_base N b]
  exact (mul_eq_zero.mp h).resolve_left hne'

end Kdv.Proof
