module

public import KdvSolution.Proof.StationaryProducts
public import KdvSolution.Proof.ModelUnique

/-!
# Finite superposition of true forced modes on a time period
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

abbrev osc (p s : ℝ) : ℂ := Complex.exp (-Complex.I * p * s)

def HarmonicAt (N : ℕ) (p : ℝ) : Prop := osc p (period N) = 1

theorem osc_add (p q s : ℝ) : osc (p+q) s = osc p s * osc q s := by
  simp only [osc,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem osc_zero (s : ℝ) : osc 0 s = 1 := by simp [osc]

theorem osc_conj (p s : ℝ) : conj (osc p s) = osc (-p) s := by
  rw [osc,osc,← Complex.exp_conj]
  simp

theorem osc_deriv (p s : ℝ) :
    HasDerivAt (osc p) ((-Complex.I*p)*osc p s) s := hasDerivWithinAt_univ.mp (exp_deriv _ _ _)

theorem HarmonicAt.add {q : ℝ} (hp : HarmonicAt N p) (hq : HarmonicAt N q) :
    HarmonicAt N (p+q) := by
  unfold HarmonicAt at *
  rw [osc_add,hp,hq,one_mul]

theorem HarmonicAt.neg (hp : HarmonicAt N p) : HarmonicAt N (-p) := by
  change osc p _ = 1 at hp
  rw [HarmonicAt,← osc_conj,hp,map_one]

theorem HarmonicAt.periodic (hp : HarmonicAt N p) : Function.Periodic (osc p) (period N) := by
  intro t
  change osc p _ = 1 at hp
  simp only [osc,Complex.ofReal_add,mul_add,Complex.exp_add]
  unfold osc at hp
  rw [hp,mul_one]

theorem freq_harmonic (ha : a ∈ pairs N) : HarmonicAt N (freq N a) := by
  have he : (ρ N:ℂ)^3 * freq N a = numerator a := by
    exact_mod_cast scale_freq (N:=N) ⟨a,ha⟩ a
  rw [HarmonicAt,osc,period,← Complex.exp_int_mul_two_pi_mul_I (-numerator a)]
  push_cast
  rw [← he]
  congr 1
  ring

theorem sum_harmonic (hs : σ ∈ sums N) : HarmonicAt N σ := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact (freq_harmonic (Finset.mem_filter.mp ha).1).add
    (freq_harmonic (Finset.mem_filter.mp hb).1)

/-- Spatial forcing and scalar left trace of a periodic complex solution.
The value and the time derivative live in the actual complex L² space. -/
def PeriodicForcing (N : ℕ) (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∃ u : ℝ → H (len N) ℂ, Function.Periodic u (period N) ∧ ∀ t,
    ∃ v b : H (len N) ℂ, HasDerivAt u v t ∧ ⇑b =ᵐ[interval (len N)] f t ∧
      Graph (u t) (v - b) (g t)

theorem Driven.mode {f : ℝ → ℂ} {g : ℂ} (h : Critical N) (hp : HarmonicAt N p) (d : Driven (len N) p f g)
    (a : ℂ) : PeriodicForcing N (fun t x => a*osc p t*f x) (fun t => a*osc p t*g) := by
  obtain ⟨u,b,hb,hg⟩ := d
  refine ⟨fun t => (a*osc p t) • u,fun t => by simp only [hp.periodic t],?_⟩
  intro t
  let d := a * osc p t
  refine ⟨d • ((-Complex.I*p) • u),d • b,?_,?_,?_⟩
  · exact (((osc_deriv p t).const_mul a).smul_const u).congr_deriv
      (by unfold d; rw [smul_smul]; congr 1; ring)
  · filter_upwards [Lp.coeFn_smul d b,hb] with x hx he
    rw [hx,Pi.smul_apply,smul_eq_mul,he]
  · have hh := hg.smul (len_pos h).le d
    rw [smul_sub,smul_eq_mul] at hh
    exact hh

namespace PeriodicForcing
variable {f f' : ℝ → ℝ → ℂ} {g g' : ℝ → ℂ}

theorem zero (h : Critical N) : PeriodicForcing N (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0,fun _ => rfl,fun t => ⟨0,0,hasDerivAt_const _ _,Lp.coeFn_zero _ _ _,?_⟩⟩
  rw [sub_zero]
  have hh := (mode_graph h 0)
  have hh' := graph_post (len_pos h) Complex.ofRealCLM hh
  have hz : AM (0:Z N) = 0 := map_zero (generatorM h)
  simpa [hz] using hh'

theorem add (h : Critical N) (hf : PeriodicForcing N f g) (hf' : PeriodicForcing N f' g') :
    PeriodicForcing N (fun t x => f t x + f' t x) (fun t => g t + g' t) := by
  obtain ⟨u,hu,ha⟩ := hf
  obtain ⟨r,hr,hb⟩ := hf'
  refine ⟨fun t => u t + r t,fun t => by simp only [hu t,hr t],fun t => ?_⟩
  obtain ⟨v,b,hv,hb₁,hg⟩ := ha t
  obtain ⟨w,c,hw,hb₂,hg'⟩ := hb t
  refine ⟨v+w,b+c,hv.add hw,?_,?_⟩
  · filter_upwards [Lp.coeFn_add b c,hb₁,hb₂] with x h1 h2 h3
    rw [h1,Pi.add_apply,h2,h3]
  rw [show v+w-(b+c) = v-b+(w-c) by abel]
  exact hg.add (len_pos h).le hg'

theorem sum {ι : Type} (h : Critical N) {s : Finset ι}
    (f : ι → ℝ → ℝ → ℂ) (g : ι → ℝ → ℂ) (hs : ∀ i ∈ s, PeriodicForcing N (f i) (g i)) :
    PeriodicForcing N (fun t x => ∑ i ∈ s, f i t x) (fun t => ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero h
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add h (hs i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

end PeriodicForcing

end Kdv.Proof
