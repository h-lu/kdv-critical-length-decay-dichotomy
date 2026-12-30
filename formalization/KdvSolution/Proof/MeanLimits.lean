module

public import KdvSolution.Proof.MeanTime

/-!
# Limits of the individual coefficient and its truncated directional means
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.RecordMean.Estimates


variable {T t l h : ℝ} {j n : ℕ} {e : ℝ → ℝ} {a : ℕ → ℝ}
variable (p : Estimates T l h j e a)
include p

theorem sandwich :
    ∃ f g : ℝ → ℝ, Tendsto f atTop (𝓝 h⁻¹) ∧ Tendsto g atTop (𝓝 l⁻¹) ∧
      (∀ᶠ t in atTop, f t ≤ t*e t) ∧ ∀ᶠ t in atTop, t*e t ≤ g t := by
  obtain ⟨C,-,hc⟩ := p.continuous
  have ht := p.time
  have hl := p.lo
  have hh := p.lo.trans_le p.hi
  have hm := floor_top ht
  have hv := hm.eventually (eventually_ge_atTop j)
  have hC := Real.tendsto_sqrt_atTop.const_div_atTop C
  have hJ := (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop ((j:ℝ)*l)
  have h₁ := (tendsto_const_nhds (x:=h)).add hC
  have h₂ := ((tendsto_const_nhds (x:=l)).sub hJ).sub hC
  rw [add_zero] at h₁
  rw [sub_zero,sub_zero] at h₂
  refine ⟨_,_,h₁.inv₀ hh.ne',h₂.inv₀ hl.ne',?_,?_⟩
  · filter_upwards [hc,hv] with t he hj
    have h₃ := p.avg_bounds hj
    rw [inv_le_comm₀ (by linarith [(abs_le.mp he.2).2,h₃.2.1,inv_pos.mpr he.1]) he.1]
    linarith [(abs_le.mp he.2).2,h₃.2.1]
  filter_upwards [hc,hv,h₂.eventually (eventually_gt_nhds hl)] with t he hj hq
  rw [le_inv_comm₀ he.1 hq]
  change (0:ℝ) < l-j*l/⌊t/T⌋₊ - C/Real.sqrt t at hq
  change l-j*l/⌊t/T⌋₊ - C/Real.sqrt t ≤ _
  linarith [(abs_le.mp he.2).1,(p.avg_bounds hj).1]

theorem extrema :
    liminf (fun t => t*e t) atTop ∈ Icc h⁻¹ l⁻¹ ∧
      limsup (fun t => t*e t) atTop ∈ Icc h⁻¹ l⁻¹ := by
  obtain ⟨f,g,hf,hg,hl,hu⟩ := p.sandwich
  have hb := isBoundedUnder_of_eventually_ge
    (((hf.eventually (eventually_gt_nhds (inv_pos.mpr (p.lo.trans_le p.hi)))).and hl).mono
      (fun _ h => h.1.le.trans h.2))
  have ht := isBoundedUnder_of_eventually_le
    ((hu.and (hg.eventually (eventually_lt_nhds (lt_add_one l⁻¹)))).mono
      (fun _ h => h.1.trans h.2.le))
  have h₁ := liminf_le_liminf hl hf.isBoundedUnder_ge ht.isCoboundedUnder_ge
  have h₂ := limsup_le_limsup hu hb.isCoboundedUnder_le hg.isBoundedUnder_le
  rw [hf.liminf_eq] at h₁
  rw [hg.limsup_eq] at h₂
  have h₃ := liminf_le_limsup ht hb
  exact ⟨⟨h₁,h₃.trans h₂⟩,h₁.trans h₃,h₂⟩

theorem convergence :
    (∃ b, Tendsto (fun t => t*e t) atTop (𝓝 b)) ↔
      ∃ c, Tendsto (avg a j) atTop (𝓝 c) := by
  obtain ⟨C,-,hc⟩ := p.continuous
  have ht := p.time
  have h₀ : Tendsto (fun t => (t*e t)⁻¹ - avg a j ⌊t/T⌋₊) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hc.mono fun _ h => h.2) (Real.tendsto_sqrt_atTop.const_div_atTop C)
  constructor
  · rintro ⟨b,hb⟩
    have h := p.extrema.1.1
    rw [hb.liminf_eq] at h
    have hb' : 0 < b := (inv_pos.mpr (p.lo.trans_le p.hi)).trans_le h
    have h₁ := ((hb.inv₀ hb'.ne').sub h₀).comp (sample_top ht)
    rw [sub_zero] at h₁
    refine ⟨_,h₁.congr fun n => ?_⟩
    simp only [Function.comp_apply,sub_sub_cancel,mul_div_cancel_right₀ _ ht.ne',Nat.floor_natCast]
  rintro ⟨c,hs⟩
  have h₁ := hs.comp (floor_top ht)
  have h₂ : Tendsto (fun t => (t*e t)⁻¹) atTop (𝓝 c) := by
    have h := h₀.add h₁
    rw [zero_add] at h
    exact h.congr (fun t => sub_add_cancel _ _)
  have h₃ := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((j:ℝ)*l)
  have hl := (tendsto_const_nhds (x:=l)).sub h₃
  rw [sub_zero] at hl
  have h₄ : l ≤ c := le_of_tendsto_of_tendsto hl hs
    ((eventually_ge_atTop j).mono fun _ hn => (p.avg_bounds hn).1)
  exact ⟨_,(h₂.inv₀ (p.lo.trans_le h₄).ne').congr (fun _ => inv_inv _)⟩

end Kdv.Proof.RecordMean.Estimates
