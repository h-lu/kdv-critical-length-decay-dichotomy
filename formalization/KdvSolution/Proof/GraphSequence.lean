module

public import KdvSolution.Proof.SequenceInverse
public import KdvSolution.Proof.SequenceMaps
public import KdvSolution.Proof.ObservedEnergy

/-!
# Weighted states and forces. The linear recurrence has norm at most one half
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.FastGraph


variable {N : ℕ} {T : ℝ} (h : Critical N) (hg : GoodPeriod N T)

abbrev Stage (N : ℕ) (T : ℝ) :=
  SeqB (Z N) × SeqB (Stable N) × SeqB (Force (len N) T)

def readout (N : ℕ) (T : ℝ) : Stage N T →L[ℝ] SeqB (Data (len N) T) := by
  refine seqPack (fun p n => ((p.1 n:State N) + (p.2.1 n:State N),p.2.2 n))
    2 (by norm_num) ?_ ?_ ?_
  · intro x y n
    apply Prod.ext
    · change ((x.1 n + y.1 n:Z N):State N) + ((x.2.1 n + y.2.1 n:Stable N):State N) =
        (x.1 n:State N) + (x.2.1 n:State N) + ((y.1 n:State N) + (y.2.1 n:State N))
      rw [Submodule.coe_add,Submodule.coe_add]
      abel
    · rfl
  · intro r x n
    apply Prod.ext
    · change ((r • x.1 n:Z N):State N) + ((r • x.2.1 n:Stable N):State N) =
        r • ((x.1 n:State N)+(x.2.1 n:State N))
      rw [smul_add]
      rfl
    · rfl
  intro p n
  rw [Prod.norm_def]
  apply max_le
  · apply (norm_add_le _ _).trans
    change ‖p.1 n‖ + ‖p.2.1 n‖ ≤ _
    rw [two_mul]
    exact add_le_add ((seqBound _ _).trans (norm_fst_le p))
      ((seqBound _ _).trans ((norm_fst_le p.2).trans (norm_snd_le p)))
  have hh := (seqBound p.2.2 n).trans ((norm_snd_le p.2).trans (norm_snd_le p))
  exact hh.trans (by linarith [norm_nonneg p])

def feedback : Stage N T →L[ℝ] Stage N T :=
  let X : Stage N T →L[ℝ] SeqB (Z N) := ContinuousLinearMap.fst ℝ _ _
  let Y : Stage N T →L[ℝ] SeqB (Stable N) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let B := diagonal (stableMap h T)
  ((1/2:ℝ) • ((advance _).comp X)).prod (((2:ℝ) • ((delay _).comp (B.comp Y))).prod 0)

theorem fb_center (p : Stage N T) (n : ℕ) :
    (feedback h p).1 n = (1/2:ℝ) • p.1 (n+1) := rfl
theorem fb_start (p : Stage N T) : (feedback h p).2.1 0 = 0 := by
  change (2:ℝ) • (0 : Stable N) = 0
  exact smul_zero _
theorem fb_next (p : Stage N T) (n : ℕ) :
    (feedback h p).2.1 (n+1) = (2:ℝ) • stableMap h T (p.2.1 n) := rfl
theorem fb_force (p : Stage N T) : (feedback h p).2.2 = 0 := rfl

include hg in
theorem feedback_small : ‖feedback h (T:=T)‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/2) ?_)
    (by norm_num)
  intro p
  rw [Prod.norm_def (feedback h p),Prod.norm_def (feedback h p).2]
  have hn : 0 ≤ (1/2:ℝ)*‖p‖ := by positivity
  refine max_le ((BoundedContinuousFunction.norm_le hn).mpr ?_)
    (max_le ((BoundedContinuousFunction.norm_le hn).mpr ?_) (by rw [fb_force,norm_zero]; exact hn))
  · intro n
    rw [fb_center,norm_smul,Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((seqBound _ _).trans (norm_fst_le p)) (by norm_num)
  rintro (_|n)
  · rw [fb_start,norm_zero]; exact hn
  rw [fb_next,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith [stable_bound h hg (p.2.1 n),seqBound p.2.1 n,norm_fst_le p.2,norm_snd_le p]

def inject (N : ℕ) (T : ℝ) : Stable N →L[ℝ] Stage N T :=
  (0 : Stable N →L[ℝ] SeqB (Z N)).prod ((startSeq _).prod 0)

def center (N : ℕ) (T : ℝ) : Stage N T →L[ℝ] Z N :=
  (seqEval _ 0).comp (ContinuousLinearMap.fst ℝ _ _)

theorem center_linear (v : Stable N) (p : Stage N T)
    (he : p - feedback h p = inject N T v) : center N T p = 0 := by
  have hh (n : ℕ) : p.1 n = (1/2:ℝ) • p.1 (n+1) :=
    sub_eq_zero.mp (congrArg (fun y : Stage N T => y.1 n) he)
  have hn : ‖p.1‖ ≤ 1/2*‖p.1‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro n
    rw [hh,norm_smul,Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (seqBound _ _) (by norm_num)
  have hp : p.1 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg p.1])
  change p.1 0 = 0
  rw [hp]
  rfl

end Kdv.Proof.FastGraph
