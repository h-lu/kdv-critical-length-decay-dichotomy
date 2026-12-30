module

public import KdvSolution.Proof.PhaseBoxes
public import KdvSolution.Proof.Nonsplit

/-!
# A bounded scaling of both determinants in (4.4)
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


variable {N : ℕ} {σ : ℝ} {a x : Fin 3 → ℂ}

/-- In a split cubic even the repeated root has the required residue. -/
theorem split_det (h : Critical N) (hs : σ ∈ sums N) (ha : RootList N σ a)
    (hc : SplitsAt N σ) :
    detD a (fun i => (rootPhase N σ a 1 i)⁻¹) = 0 := by
  obtain ⟨b,hb,hc⟩ := split_at_integer h hs hc
  obtain ⟨u,v,w,h1,h2,h3,hu,hv,hw⟩ := split_integer hc
  have h1' : (u:ℂ)+v+w=0 := by exact_mod_cast h1
  have h2' : (u:ℂ)*v+u*w+v*w= -3*N := by exact_mod_cast h2
  have h3' : (u:ℂ)*v*w = -(b:ℂ) := by exact_mod_cast h3
  have hb' : (ρ N:ℂ)^3 * σ = b := by exact_mod_cast hb
  have hx (i : Fin 3) : rootPhase N σ a 1 i = 1 := by
    have hq : (a i-u)*(a i-v)*(a i-w) = 0 := by
      linear_combination roots_eq ha i - (a i)^2*h1' + a i*h2' - h3' - hb'
    simp only [mul_eq_zero,sub_eq_zero] at hq
    rw [rootPhase,pow_one,div_eq_iff (phase_ne _ _),one_mul]
    rcases hq with (he | he) | he
    · rw [he,exp_of_integral_residue hu hb]
    · rw [he,exp_of_integral_residue hv hb]
    · rw [he,exp_of_integral_residue hw hb]
  simp only [detD_three,hx,inv_one]
  ring

def xp (r : Cert) := expo (angle (left r) r.i)
def yp (r : Cert) := expo (angle (mid r) r.j)
def top (r : Cert) :=
  let a := left r
  let b := mid r
  let c := last r
  let p := xp r
  let q := yp r
  let y := prod p q
  plus (plus
    (prod (prod a (diff c b)) (plus (prod p y) q))
    (prod (prod b (diff a c)) (plus (prod q y) p)))
    (prod (prod c (diff b a)) (plus one (prod y y)))

def bot (r : Cert) :=
  let p := xp r
  let q := yp r
  let y := prod p q
  plus (plus (prod (diff (last r) (mid r)) q)
    (prod (diff (left r) (last r)) p))
    (prod (diff (mid r) (left r)) (prod y y))

theorem coverage {r : Cert}
    (h0 : Covers (left r) (a 0)) (h1 : Covers (mid r) (a 1)) (h2 : Covers (last r) (a 2))
    (hp : Covers (xp r) (x 0)) (hq : Covers (yp r) (x 1)) (he : ∏ i, x i = 1) :
    Covers (top r) (detB a x * (x 0 * x 1)) ∧
    Covers (bot r) (detD a (fun i => (x i)⁻¹) * (x 0 * x 1)) := by
  rw [Fin.prod_univ_three] at he
  have hne : x 0 * x 1 ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hp' := left_ne_zero_of_mul hne
  have hq' := right_ne_zero_of_mul hne
  have hz : x 2 = (x 0 * x 1)⁻¹ := eq_inv_of_mul_eq_one_right he
  have hy := hp.prod hq
  constructor
  · have ht := (((h0.prod (h2.diff h1)).prod ((hp.prod hy).plus hq)).plus
      ((h1.prod (h0.diff h2)).prod ((hq.prod hy).plus hp))).plus
      ((h2.prod (h1.diff h0)).prod (covers_one.plus (hy.prod hy)))
    rw [detB_three,hz,inv_inv]
    unfold top
    convert ht using 1
    field_simp
  · have ht := (((h2.diff h1).prod hq).plus ((h0.diff h2).prod hp)).plus
      ((h1.diff h0).prod (hy.prod hy))
    rw [detD_three,hz,inv_inv]
    unfold bot
    convert ht using 1
    field_simp

theorem ratio_eq (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0) (ha : RootList N σ a)
    (hns : ¬SplitsAt N σ) {c : ℂ} :
    ‖detB a (rootPhase N σ a 1) * c‖^2 = (3:ℝ)*N * ‖Γ N σ‖^2 *
      ‖detD a (fun i => (rootPhase N σ a 1 i)⁻¹) * c‖^2 := by
  have he := (nonsplit_solution h hs hn ha hns).2
  have hd := (dets_ne h hs hn ha hns rfl).1
  have hr := rho_pos h
  simp only [he,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,← rho_sq N]
  have ht := norm_ne_zero_iff.mpr hd
  generalize ‖detD a (fun i => (rootPhase N σ a 1 i)⁻¹)‖ = q at ht ⊢
  field_simp

end Kdv.Proof.Ball
