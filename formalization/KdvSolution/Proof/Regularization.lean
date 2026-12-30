module

public import KdvSolution.Proof.WindowBounds
public import KdvSolution.Proof.Commutation

/-!
# Resolvent smoothing of arbitrary data and two strong L² estimates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Approx

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] (hL : 0 < L)
  {f : ℝ → H L 𝕜} {x : H L 𝕜}

local notation "U" => maximal hL 𝕜

def state (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) :=
  (U).J n ((U).mild x f t)

def active (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) :=
  (U).B n ((U).mild x f t)

def coords (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) :=
  liftJet hL 𝕜 (state hL x f n t - active hL x f n t)

def dx (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) := (coords hL x f n t).1
def obs (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) := (coords hL x f n t).2


theorem jet (x : H L 𝕜) (f : ℝ → H L 𝕜) (n : ℕ) (t : ℝ) :
    KJet (state hL x f n t) (active hL x f n t) (dx hL x f n t) (obs hL x f n t) := by
  obtain ⟨v,τ,h⟩ := forward_jet hL.le ((U).J_graph n ((U).mild x f t))
  have he : coords hL x f n t = (v,τ) := (jet_recovers hL h).2.2
  rw [dx,obs,he]
  exact h

theorem path (x : H L 𝕜) (hf : Integrable f (interval T)) (n : ℕ) :
    DomainPath T (state hL x f n) (active hL x f n)
      (fun s => (U).J n (f s)) (dx hL x f n) (obs hL x f n) := by
  have h := (U).regular n x hf
  have ha : ContinuousOn (active hL x f n) (Icc 0 T) :=
    ((U).B n).continuous.comp_continuousOn ((U).mild_cont x hf)
  have hc : ContinuousOn (coords hL x f n) (Icc 0 T) :=
    (liftJet hL 𝕜).continuous.comp_continuousOn (h.cont.sub ha)
  exact ⟨ha,hc.fst,hc.snd,((U).J n).integrable_comp hf,h,fun t _ => jet hL x f n t⟩

def D (x : H L 𝕜) (hf : Integrable f (interval T)) (n : ℕ) :=
  (mem2_closed (path hL x hf n).deriv).toLp _

def G (x : H L 𝕜) (hf : Integrable f (interval T)) (n : ℕ) :=
  (mem2_closed (path hL x hf n).trace).toLp _

theorem bound (ht : T ∈ Icc 0 B) (x : H L 𝕜) (hf : Integrable f (interval T)) (n : ℕ) :
    ‖D hL x hf n‖ ≤ √(4*L+B) * MD.cost x f T ∧ ‖G hL x hf n‖ ≤ √3 * MD.cost x f T := by
  apply (path hL x hf n).estimate hL.le ht
  · intro t ht'
    exact ((U).J_norm _ _).trans ((U).mild_bound x hf ht'.2)
  · refine (integral_mono (((U).J n).integrable_comp hf).norm hf.norm
      (fun t => (U).J_norm n (f t))).trans ?_
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem diff (ht : T ∈ Icc 0 B) (x : H L 𝕜) (hf : Integrable f (interval T)) (m n : ℕ) :
    let cost := MD.cost ((U).J m x - (U).J n x) (fun s => (U).J m (f s) - (U).J n (f s)) T
    dist (D hL x hf m) (D hL x hf n) ≤ √(4*L+B) * cost ∧
    dist (G hL x hf m) (G hL x hf n) ≤ √3 * cost := by
  dsimp only
  rw [dist_eq_norm,dist_eq_norm,D,D,G,G,← MemLp.toLp_sub,← MemLp.toLp_sub]
  apply ((path hL x hf m).sub (path hL x hf n)).estimate hL.le ht
  · exact fun t ht' => (U).reg_diff_bound m n x hf ht'
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem both_cauchy (hT : 0 ≤ T) (x : H L 𝕜) (hf : Integrable f (interval T)) :
    CauchySeq (D hL x hf) ∧ CauchySeq (G hL x hf) := by
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  have hd := ((U).cost_lim x hf).const_mul (√(4*L+T))
  have hg := ((U).cost_lim x hf).const_mul (√3)
  rw [mul_zero] at hd hg
  rw [cauchySeq_iff_tendsto_dist_atTop_0,cauchySeq_iff_tendsto_dist_atTop_0]
  exact ⟨squeeze_zero (fun _ => dist_nonneg) (fun p => (diff hL ht x hf p.1 p.2).1) hd,
    squeeze_zero (fun _ => dist_nonneg) (fun p => (diff hL ht x hf p.1 p.2).2) hg⟩

end Kdv.Proof.Approx
