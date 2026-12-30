module

public import KdvSolution.Proof.VolterraMass

/-!
# Invertibility of the coupled first-order integral equation for arbitrary L² coefficients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)
open ContinuousLinearMap

def coupled (p u : H L ℝ) : PairPath L →L[ℝ] PairPath L :=
  ((V hL p).comp (snd ℝ _ _)).prod ((V hL u).comp (fst ℝ _ _))

theorem V_mass_bound {d : ℝ → ℝ} (hi : Integrable d (interval L))
    (hd : ∀ s, 0 ≤ d s) (hu : ∀ s, ‖u s‖ ≤ d s)
    {C : ℝ} {n : ℕ} {y : Path L}
    (hy : ∀ s : Icc (0:ℝ) L, ‖y s‖ ≤ C * mass d s ^ n) (t : Icc (0:ℝ) L) :
    ‖V hL u y t‖ ≤ C * (mass d t ^ (n+1) / (n+1)) := by
  rw [V_apply,← mass_power hi n t.2,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((wave_int u y).mono_measure (small_interval t.2.2)).norm
    (((mass_integrable hi n).mono_measure (small_interval t.2.2)).const_mul C)
  filter_upwards [ae_closed (t:ℝ)] with s hs
  have h : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans t.2.2⟩
  rw [read_apply y h,norm_mul,mul_left_comm C]
  exact mul_le_mul (hu s) (hy ⟨s,h⟩) (norm_nonneg _) (hd s)

def major (p u : H L ℝ) (x : ℝ) := ‖p x‖ + ‖u x‖
theorem major_int (p u : H L ℝ) : Integrable (major p u) (interval L) :=
  (int2 p).norm.add (int2 u).norm
theorem major_nn (p u : H L ℝ) (x : ℝ) : 0 ≤ major p u x := by unfold major; positivity

theorem coupled_power (p u : H L ℝ) (y : PairPath L) (n : ℕ) (t : Icc (0:ℝ) L) :
    ‖((coupled hL p u ^ n) y).1 t‖ ≤ ‖y‖ / (n.factorial:ℝ) * mass (major p u) t ^ n ∧
    ‖((coupled hL p u ^ n) y).2 t‖ ≤ ‖y‖ / (n.factorial:ℝ) * mass (major p u) t ^ n := by
  induction n generalizing t with
  | zero =>
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    rw [Prod.norm_def]
    exact ⟨(y.1.norm_coe_le_norm t).trans (le_max_left _ _),
      (y.2.norm_coe_le_norm t).trans (le_max_right _ _)⟩
  | succ n ih =>
    rw [pow_succ']
    have he : ‖y‖ / ((n+1).factorial:ℝ) * mass (major p u) t ^ (n+1) =
        ‖y‖ / (n.factorial:ℝ) * (mass (major p u) t ^ (n+1)/(n+1)) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_mul_eq_div_div]
      ring
    rw [he]
    exact ⟨V_mass_bound hL (major_int p u) (major_nn p u)
      (fun s => le_add_of_nonneg_right (norm_nonneg (u s))) (fun s => (ih s).2) t,
      V_mass_bound hL (major_int p u) (major_nn p u)
      (fun s => le_add_of_nonneg_left (norm_nonneg (p s))) (fun s => (ih s).1) t⟩

theorem map_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {R : ℝ} (h : ∀ n : ℕ, ‖A^n‖ ≤ R^n/(n.factorial:ℝ)) :
    IsUnit (1-A) := op_unit A h

theorem coupled_unit (p u : H L ℝ) : IsUnit (1-coupled hL p u) := by
  let R := mass (major p u) L
  have hr : 0 ≤ R := mass_nonneg (major_nn p u) L
  apply map_unit (coupled hL p u) (R:=R)
  intro n
  apply opNorm_le_bound _ (by positivity)
  intro y
  have hh (t : Icc (0:ℝ) L) :
      ‖y‖ / (n.factorial:ℝ) * mass (major p u) t ^ n ≤ R^n/(n.factorial:ℝ)*‖y‖ := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mass_nonneg (major_nn p u) _) (mass_mono (major_int p u) (major_nn p u) t.2) n)
        (by positivity : 0 ≤ ‖y‖ / (n.factorial:ℝ))).trans_eq
    unfold R
    ring
  rw [Prod.norm_def]
  exact max_le ((ContinuousMap.norm_le _ (by positivity)).mpr
    (fun t => (coupled_power hL p u y n t).1.trans (hh t)))
    ((ContinuousMap.norm_le _ (by positivity)).mpr
      (fun t => (coupled_power hL p u y n t).2.trans (hh t)))

end Kdv.Proof.SturmTheory
