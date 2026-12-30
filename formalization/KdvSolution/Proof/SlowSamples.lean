module

public import KdvSolution.Proof.MeanLimits

/-!
# Sample coordinates, slow positivity and the hypothesis of the mean comparison
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)

theorem scaled (hu : ‖u‖ ≤ g.ε) (ht : 0 ≤ t) :
    Real.sqrt t*‖q.U u t‖ ≤ g.upperK := by
  linarith [mul_le_mul_of_nonneg_left (g.upper hu ht) (Real.sqrt_nonneg t),
    mul_le_mul_of_nonneg_left (scale_sqrt_upper ht ‖u‖) g.upperK_pos.le]

def zn (u : State N) (n : ℕ) := g.zc (q.U u (n*T))
def wn (u : State N) (n : ℕ) := g.wc (q.U u (n*T))

theorem sample_decomp (hu : ‖u‖ ≤ g.ε) (n : ℕ) :
    ‖g.zn u n‖ + ‖g.wn u n‖ < g.r ∧ Decomposes q.m (q.U u (n*T)) (g.zn u n) (g.wn u n) := by
  have ht := g.hT
  have h := g.in_ball hu (show 0 ≤ (n:ℝ)*T by positivity)
  exact ⟨g.small h,g.decomp h⟩

theorem sample_upper (hu : ‖u‖ ≤ g.ε) {n : ℕ} (hn : 1 ≤ n) :
    ‖q.U u (n*T)‖ ≤ g.upperK/Real.sqrt T/Real.sqrt n := by
  have ht := g.hT
  have hh := g.scaled hu (show 0 ≤ (n:ℝ)*T by positivity)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_mul (by positivity)] at hh
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith

namespace Tracking
variable {g} (d : g.Tracking) {n : ℕ} {lo hi : ℝ}

theorem gap_pos (hu : ‖u‖ ≤ d.radius) (hf : ¬Fast (q.U u)) :
    0 < gap d.γ u := (gap_nn _ _).lt_of_ne
  (Ne.symm (fun h => hf ((d.iff_fast hu).mp (gap_zero.mp h))))

theorem norm_pos (hu : ‖u‖ ≤ d.radius) (hf : ¬Fast (q.U u)) (ht : 0 ≤ t) :
    0 < ‖q.U u t‖ := by
  have hr := d.gap_pos hu hf
  have hc := d.lowerK_pos
  apply lt_of_lt_of_le _ (d.lower hu ht)
  unfold scale
  positivity

theorem nonzero (hu : ‖u‖ ≤ d.radius) (hf : ¬Fast (q.U u)) (hn : d.stop u ≤ n) :
    g.zn u n ≠ 0 := by
  have hp := g.hT
  have hl := (d.zone.move (d.stays hu n) (d.ready hu (d.gap_pos hu hf) hn)).2.2.2
  exact norm_pos_iff.mp ((half_pos (d.norm_pos hu hf (by positivity))).trans_le hl)

theorem estimates (he : Extrema q.m lo hi) (hu : ‖u‖ ≤ d.radius) (hf : ¬Fast (q.U u)) :
    RecordMean.Estimates T lo hi (d.stop u+1) (fun t => ‖q.U u t‖^2)
      (fun n => D q.m (unitDir (g.zn u n))) := by
  have hp := g.hT
  refine ⟨hp,he.1,he.2.1,by omega,fun t ht => pow_pos (d.norm_pos hu hf ht) _,
    fun s hs t ht => pow_le_pow_left₀ (norm_nonneg _) (flow_antitone _ _ hs ht) _,
    fun n hn => D_dir he (d.nonzero hu hf (by omega)),?_⟩
  obtain ⟨C,hC,h⟩ := g.increment he d.zone.ap
  have hk := g.upperK_pos
  refine ⟨C*(g.upperK/Real.sqrt T),by positivity,fun n hn => ?_⟩
  have hr := d.ready (n:=n) hu (d.gap_pos hu hf) (by omega)
  obtain ⟨_,hy,_,hz⟩ := d.zone.move (d.stays hu n) hr
  rw [g.U_succ,mul_div_assoc]
  exact (h _ ((d.stays hu n).trans d.zone.sub) (d.norm_pos hu hf (by positivity)) hr hz hy).trans
    (mul_le_mul_of_nonneg_left (g.sample_upper (hu.trans d.radius_eps) (by omega)) hC.le)

theorem individual (he : Extrema q.m lo hi) (hu : ‖u‖ ≤ d.radius) (hf : ¬Fast (q.U u)) :
    IndividualMean q.m T g.r lo hi (q.U u) := by
  have p := d.estimates he hu hf
  exact ⟨g.zn u,g.wn u,d.stop u+1,g.sample_decomp (hu.trans d.radius_eps),
    fun _ hn => d.nonzero hu hf (by omega),p.continuous,p.convergence,p.extrema⟩

end Tracking

end Kdv.Proof.NormalForm.Regime
