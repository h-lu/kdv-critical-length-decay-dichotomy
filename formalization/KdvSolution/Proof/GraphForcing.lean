module

public import KdvSolution.Proof.GraphSequence

/-!
# The exact recurrence of weighted window data and its analytic germ
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.FastGraph


variable {N : ℕ} {T : ℝ} (h : Critical N) (hg : GoodPeriod N T)

def endpoint : Data (len N) T →L[ℝ] State N :=
  (viewAt (len N) (T:=T) ⟨T,(good_pos h hg).le,le_rfl⟩).comp
    (run (len_pos h) (good_pos h hg))

def drive : Force (len N) T →L[ℝ] State N :=
  (endpoint h hg).comp (ContinuousLinearMap.inr ℝ _ _)

theorem endpoint_eq (z : Z N) (w : Stable N) (f : Force (len N) T) :
    endpoint h hg ((z:State N)+(w:State N),f) =
      (z:State N) + (stableMap h T w:State N) + drive h hg f := by
  have he (x : State N) : endpoint h hg (x,0) = semi h T x :=
    run_zero_force (len_pos h) (good_pos h hg) x ⟨T,(good_pos h hg).le,le_rfl⟩
  rw [show ((z:State N)+(w:State N),f) = ((z:State N)+(w:State N),(0:Force (len N) T)) +
    (0,f) by simp,map_add,he,map_add,← stableMap_apply h (good_pos h hg).le,
    S_mode h (good_pos h hg).le,good_return h hg]
  rfl

def coupling : SeqB (Force (len N) T) →L[ℝ] Stage N T :=
  let A := drive h hg
  (-(diagonal ((P N).comp A))).prod
    (((2:ℝ) • ((delay _).comp (diagonal ((Q N).comp A)))).prod (ContinuousLinearMap.id ℝ _))

def interaction : Stage N T →L[ℝ] Stage N T →L[ℝ] SeqB (Force (len N) T) :=
  (seqQuad (nonlinear (len_pos h) (good_pos h hg))).bilinearComp (readout N T) (readout N T)

def Recurs (v : Stable N) (p : Stage N T) :=
  p - feedback h p = inject N T v + coupling h hg (interaction h hg p p)

theorem germ :
    ∃ (p : Stable N → Stage N T) (l : Stable N →L[ℝ] Stage N T),
    p 0 = 0 ∧ AnalyticAt ℝ p 0 ∧ HasFDerivAt p l 0 ∧
      (∀ v, center N T (l v) = 0) ∧ ∀ᶠ v in 𝓝 0, Recurs h hg v (p v) := by
  obtain ⟨p,l,h0,ha,hd,hl,he⟩ := recurrence_solution (feedback h) (feedback_small h hg)
    (inject N T) (coupling h hg) (interaction h hg)
  exact ⟨p,l,h0,ha,hd,fun v => center_linear h v _ (hl v),he⟩

variable {h hg} {p : Stage N T} {v : Stable N}

theorem Recurs.force (hp : Recurs h hg v p) :
    p.2.2 = interaction h hg p p := by
  have he := congrArg (fun y : Stage N T => y.2.2) hp
  change p.2.2 - 0 = 0 + interaction h hg p p at he
  exact (sub_zero p.2.2).symm.trans (he.trans (zero_add _))

theorem Recurs.initial (hp : Recurs h hg v p) : p.2.1 0 = v := by
  have he := congrArg (fun y : Stage N T => y.2.1 0) hp
  change p.2.1 0 - (feedback h p).2.1 0 = v + (2:ℝ) • (0:Stable N) at he
  rwa [fb_start,smul_zero,add_zero,sub_zero] at he

theorem Recurs.projection (hp : Recurs h hg v p) (n : ℕ) :
    p.1 (n+1) = (2:ℝ) • (p.1 n + P N (drive h hg (p.2.2 n))) := by
  have he := congrArg (fun y : Stage N T => y.1 n) hp
  change p.1 n - (1/2:ℝ) • p.1 (n+1) = 0 + - P N (drive h hg (interaction h hg p p n)) at he
  rw [← hp.force,zero_add] at he
  rw [show p.1 n + P N (drive h hg (p.2.2 n)) = (1/2:ℝ) • p.1 (n+1) by
    rw [eq_neg_iff_add_eq_zero] at he
    exact sub_eq_zero.mp (by rw [add_sub_right_comm,he]),smul_smul]
  norm_num

theorem Recurs.stable (hp : Recurs h hg v p) (n : ℕ) :
    p.2.1 (n+1) = (2:ℝ) • (stableMap h T (p.2.1 n) + Q N (drive h hg (p.2.2 n))) := by
  have he := congrArg (fun y : Stage N T => y.2.1 (n+1)) hp
  change p.2.1 (n+1) - (2:ℝ) • stableMap h T (p.2.1 n) =
    0 + (2:ℝ) • Q N (drive h hg (interaction h hg p p n)) at he
  rw [← hp.force,zero_add] at he
  rw [smul_add]
  exact sub_eq_iff_eq_add'.mp he

end Kdv.Proof.FastGraph
