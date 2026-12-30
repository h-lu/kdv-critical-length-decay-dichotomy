module

public import KdvSolution.Proof.PlaneLimit
public import KdvSolution.Proof.SelectionLimit
public import KdvSolution.Proof.SmallRadii
public import KdvSolution.Proof.FastDichotomy

/-!
# Classification of a slow orbit conditional on the stationary energy limit
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N n : ℕ} {a : Pair} {T ε r x y s : ℝ} {u : State N} {q : NormalForm N}
  {g : q.Regime T}

theorem Equilibrium.level {N : ℕ} {a : Pair} (he : Equilibrium N a x y) (hd : 0 < δ N a) :
    (x,y) ∈ levels N a := by
  rcases he.stationary with rfl|rfl
  · left
    have hy : 0 < y := by simpa using he.active
    have hh := (mul_eq_zero.mp he.plane).resolve_left hy.ne'
    rw [mem_singleton_iff,Prod.mk.injEq]
    exact ⟨rfl,(eq_div_iff hd.ne').mpr (by linarith)⟩
  have hs := he.exists_axis.resolve_left (by norm_num)
  right
  rw [ite_eq_left hs]
  rcases mul_eq_zero.mp he.plane with h|h
  · exact .inl (by rw [h])
  right
  rw [mem_singleton_iff,Prod.mk.injEq]
  exact ⟨rfl,(eq_div_iff hd.ne').mpr (by linarith)⟩

theorem slow_positive {f : ℝ → State N} (hf : SlowRates f) (h : NormLimit f s) : 0 < s := by
  obtain ⟨a,ha,_,_,he⟩ := hf
  exact ha.trans_le (ge_of_tendsto h (he.mono fun _ h => h.1.1))

theorem not_fast_of_pos {L : ℝ} {f : ℝ → H L ℝ} (hp : 0 < s) (h : NormLimit f s) :
    ¬Fast f := fun hf => hp.ne' (tendsto_nhds_unique h (fast_tends hf))

namespace NormalForm.Regime

theorem Tracking.zero_iff (d : g.Tracking) (hu : ‖u‖ ≤ d.radius) :
    NormLimit (q.U u) 0 ↔ Fast (q.U u) := by
  refine ⟨fun h => ?_,fast_tends⟩
  by_contra hf
  exact lt_irrefl _ (slow_positive (d.slow hu (mt (d.iff_fast hu).mp hf)) h)

theorem sample_X_limit (g : q.Regime T) (hu : ‖u‖ ≤ g.ε)
    (h : Tendsto (fun t => t * X (P N (q.U u t))) atTop (𝓝 x)) :
    Tendsto (fun n => X (g.vn u n)) atTop (𝓝 x) := by
  have he := transfer_back (Shadow.level g hu).stationary h
  apply (he.comp (tendsto_natCast_atTop_atTop.atTop_mul_const g.hT)).congr
  intro j
  simp only [Function.comp_def,mul_div_cancel_right₀ _ g.hT.ne',Nat.floor_natCast]

theorem single_orbit (g : q.Regime T) (ha : Kdv.positive N = {a})
    (hu : ‖u‖ ≤ g.ε) (hf : SlowRates (q.U u)) (hx : x = 0 ∨ x = 9)
    (hs : x = 0 ∨ Stationary N)
    (h : Tendsto (fun t => t * X (P N (q.U u t))) atTop (𝓝 x)) :
    ∃ y, (x,y) ∈ levels N a ∧ ModalLimit (q.U u) a x y := by
  have hp := only_mode ha
  have hd := delta_pos q.crit g.test hp
  obtain ⟨C,B,H,p⟩ := g.euler_data hu
  have he := g.sample_X_limit hu h
  obtain ⟨y,hy,hl,h0⟩ := plane_limit ha hd hx p he
  have hn := (Shadow.level g hu).limits hp (fun _ => only_support ha _)
    (he.comp (RecordMean.floor_top g.hT)) (hl.comp (RecordMean.floor_top g.hT))
  have hpos := Real.sqrt_pos.mp (slow_positive hf hn.2.2.2)
  exact ⟨y,Equilibrium.level ⟨hx,hs,h0,hy,hpos⟩ hd,hn⟩

theorem stationary_orbit (g : q.Regime T) (ha : Kdv.positive N = ∅)
    (hu : ‖u‖ ≤ g.ε) (hf : SlowRates (q.U u)) (hx : x = 0 ∨ x = 9)
    (h : Tendsto (fun t => t * X (P N (q.U u t))) atTop (𝓝 x)) :
    NormLimit (q.U u) 3 := by
  have he := Shadow.level g hu
  have hv := (transfer_back he.stationary h).sqrt
  have hl : NormLimit (q.U u) (Real.sqrt x) := by
    apply transfer_limit he.norm
    apply hv.congr
    intro t
    rw [← modal_stationary q.crit ha,Real.sqrt_sq (norm_nonneg _)]
  rcases hx with rfl|rfl
  · exact (lt_irrefl _ (by simpa using slow_positive hf hl : (0:ℝ)<0)).elim
  norm_num at hl
  exact hl

end NormalForm.Regime

end Kdv.Proof
