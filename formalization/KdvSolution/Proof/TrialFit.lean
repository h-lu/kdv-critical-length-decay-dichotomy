module

public import KdvSolution.Proof.TrialSequence
public import KdvSolution.Proof.RotationResidual
public import KdvSolution.Proof.LogPath

/-!
# Consistency of the exact PDE time map for prescribed rotating data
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
variable {n j m : ℕ} {X M : ℝ}
variable {H B : ℝ} {x : Z N} {d : ℝ × Stable N}
open ProfileLift Variation
variable {A : Z N →L[ℝ] Z N} {h : Z N} {ν : ℝ}

structure Fits (ε : ℝ) (m : ℕ) (X : ℕ → Z N) : Prop where
  positive : 1 ≤ m
  inside : ∃ H, ∀ j, g.Inside H ε (m+j) (X j) (g.guide m X j)
  next : ∀ j, X (j+1) = g.output (m+j) (X j) (g.guide m X j)

theorem fit {ι : Type} [Fintype ι]
    (p : Frame (fderiv ℝ (F q.m) h - A) ι)
    (ha : Symmetry q.m A) (hh : F q.m h = A h) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ v ∈ box ι, g.Fits ε m (fun j => trial A h p.ν T (m+j) (p.proj (v j))) := by
  let M := ‖h‖ + ‖p.proj‖
  obtain ⟨H,hH,B,hB,C,hC⟩ := g.allowed_late (show 0 ≤ M by unfold M; positivity) hε
  have hd := q.F_smooth.differentiable (by norm_num) h
  have hv := read_approx (show Skew A from ha.1) hd hh ha.2 g.hT p.νmem
    (norm_nonneg p.proj) p.tol_pos C
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i, Split (p.μ i) p.α (n:ℝ)⁻¹ :=
    eventually_all.mpr fun i => hstep.eventually (split_small p.pos (p.gap i))
  have ht := trial_bound (show Skew A from ha.1) p.νmem.1 h T ‖p.proj‖
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hC.and (hv.and (hs.and ht))))
  have late (j : ℕ) := hm (m+j) (Nat.le_add_right _ _)
  let U (v : ℕ → ι → ℂ) (j : ℕ) := trial A h p.ν T (m+j) (p.proj (v j))
  have hc (j : ℕ) : ContinuousOn (fun v => U v j) (box ι) :=
    ((trial_cont _ _ _ _ _).comp (p.proj.continuous.comp (continuous_apply j))).continuousOn
  have hp (j : ℕ) (v : ℕ → ι → ℂ) (h : v ∈ box ι) : ‖p.proj (v j)‖ ≤ ‖p.proj‖ :=
    (p.proj.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_box.mp h j))
  have hu (j : ℕ) (v) (h : v ∈ box ι) : ‖U v j‖ ≤ M :=
    (late j).2.2.2.2 _ (hp j v h)
  have hO := g.guide_output hB (fun j => (late j).2.1) hc hu
  let Y (j : ℕ) (v : ℕ → ι → ℂ) :=
    readout A h p.ν T (m+j+1) (g.output (m+j) (U v j) (g.guide m (U v) j))
  have cy (j : ℕ) : ContinuousOn (Y j) (box ι) :=
    (readout_cont _ _ _ _ _).comp_continuousOn (hO j).1
  have hy (j : ℕ) (v) (h : v ∈ box ι) :
      ‖Y j v - p.euler ((m+j:ℕ):ℝ)⁻¹ (p.proj (v j))‖ ≤ p.tolerance * ((m+j:ℕ):ℝ)⁻¹ :=
    (late j).2.2.1 _ (hp j v h) _ ((hO j).2 v h).2
  have hr (j : ℕ) : 0 < ((m+j:ℕ):ℝ)⁻¹ := by
    have : 0 < ((m+j:ℕ):ℝ) := by exact_mod_cast (late j).1
    positivity
  obtain ⟨v,hv,h⟩ := p.solve hr (fun j => (late j).2.2.2.1) Y cy hy
  refine ⟨m,v,hv,(hm m le_rfl).1,⟨H,fun j => ((hO j).2 v hv).1⟩,fun j => ?_⟩
  rw [h j]
  exact trial_read _ _ _ _ (Nat.succ_pos (m+j)) _

end Kdv.Proof.NormalForm.Regime
