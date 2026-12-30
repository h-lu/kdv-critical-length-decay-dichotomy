module

public import KdvSolution.Proof.RotationSecant

/-!
# The exact stationary part of the resonant cubic field
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


open SturmTheory
variable {N n : ℕ} (q : NormalForm N) {r s t : ℝ}

theorem gap_cont (n : ℕ) (z : Z N) :
    Continuous (fun p : ℝ × ℝ × Z N => q.gap n z p.1 p.2.1 p.2.2) := by
  have ha : Continuous (fderiv ℝ (q.pull n)) := continuous_iff_continuousAt.mpr
    fun u => (q.pull_analytic n u).fderiv.continuousAt
  have hb : Continuous (fderiv ℝ (ell q.length n)) := continuous_iff_continuousAt.mpr
    fun u => (ell_analytic q.length n u).fderiv.continuousAt
  have hw : Continuous (Kdv.W q.m) := continuous_iff_continuousAt.mpr
    fun u => (q.W_analytic u).continuousAt
  have h4 := q.hom₄.cont
  have h5 := q.hom₅.cont
  have h6 := q.hom₆.cont
  have hk := q.k₃.cont
  have h2 := q.t₂.cont
  have h3 := q.t₃.cont
  unfold gap scaledDefect
  fun_prop

theorem gap_zero (hs : Stationary N) (he : len N = 2*π*n) (z : Z N) (t : ℝ) :
    q.gap n z 0 0 (R t z) = c (q.m.K₃ z) := by
  simp only [gap,scaledDefect,zero_smul,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),add_zero,map_zero,zero_mul,sub_zero,
    q.Dpull_zero hs he,q.k₃_rotate,c_rotate q.crit]
  ring

theorem stationary_cubic (hs : Stationary N) (z : Z N) :
    c (q.m.K₃ z) = -(len N / 12) * c z ^ 3 := by
  obtain ⟨n,hn,hN⟩ := stationary_iff.mp hs
  have he : len N = 2*π*n := diagonal_len (diagonal_mem.mpr ⟨hn,hN⟩)
  obtain ⟨r,_,hr,hr0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t ht s hsr hg using fun i => q.gap_point he z (hr i)
  obtain ⟨u,_,m,hm,hu⟩ := isCompact_Icc.tendsto_subseq ht
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun i => (hsr i).1.le) (fun i => (hsr i).2.le) hr0
  have hy : Tendsto (fun i => R (t (m i)) z) atTop (𝓝 (R u z)) :=
    ((R_smooth z).continuous.tendsto u).comp hu
  have h := ((q.gap_cont n z).tendsto (0,0,R u z)).comp
    ((hr0.comp hm.tendsto_atTop).prodMk_nhds ((hs0.comp hm.tendsto_atTop).prodMk_nhds hy))
  rw [← q.gap_zero hs he z u]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (hg (m i)).symm)

end Kdv.Proof.NormalForm
