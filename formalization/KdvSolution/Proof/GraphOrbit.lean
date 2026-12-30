module

public import KdvSolution.Proof.GraphForcing

/-!
# Every weighted fixed point is an actual KdV orbit on all periods
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.FastGraph


variable {N : ℕ} {T : ℝ} (h : Critical N) (hg : GoodPeriod N T)

def sample (p : Stage N T) (n : ℕ) : State N :=
  (p.1 n:State N) + (p.2.1 n:State N)

def chunk (p : Stage N T) (n : ℕ) := η n • readout N T p n

theorem chunk_fst (p : Stage N T) (n : ℕ) : (chunk p n).1 = η n • sample p n := rfl

theorem endpoint_input (u : State N) :
    endpoint h hg (input (len_pos h) (good_pos h hg) u) = flow (len_pos h) u T :=
  (records (len_pos h) (good_pos h hg) u).1 ⟨T,(good_pos h hg).le,le_rfl⟩

variable {h hg} {p : Stage N T} {v : Stable N}

theorem rescale {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] E →L[ℝ] F)
    (x : E) (r : ℝ) {y : F} (hy : y = r • A x x) :
    r • y = A (r • x) (r • x) := by
  rw [hy,map_smul A,smul_apply,map_smul]

theorem Recurs.chunk_fixed (hp : Recurs h hg v p) (n : ℕ) :
    chunk p n = input (len_pos h) (good_pos h hg) (η n • sample p n) := by
  apply input_of_fixed (z:=chunk p n)
  change η n • p.2.2 n = _
  have he : p.2.2 n = η n • nonlinear (len_pos h) (good_pos h hg)
      (readout N T p n) (readout N T p n) :=
    congrArg (fun y : SeqB (Force (len N) T) => y n) hp.force
  exact rescale (nonlinear (len_pos h) (good_pos h hg)) (readout N T p n) (η n) he

theorem Recurs.step (hp : Recurs h hg v p) (n : ℕ) :
    sample p (n+1) = (2:ℝ) • endpoint h hg (readout N T p n) := by
  change _ = (2:ℝ) • endpoint h hg ((p.1 n:State N) + (p.2.1 n:State N),p.2.2 n)
  rw [sample,hp.projection,hp.stable,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    Submodule.coe_add,Submodule.coe_add,← smul_add,endpoint_eq]
  congr 1
  rw [add_add_add_comm,PQ]

theorem Recurs.orbit (hp : Recurs h hg v p) (n : ℕ) :
    flow (len_pos h) (sample p 0) (n*T) = η n • sample p n := by
  induction n with
  | zero => simp [flow_zero,eta_zero]
  | succ n ih =>
    have ht := (good_pos h hg).le
    rw [Nat.cast_succ,add_mul,one_mul,flow_add _ _ (by positivity) ht,ih,
      ← endpoint_input h hg,← hp.chunk_fixed,chunk,map_smul,eta_succ,hp.step,smul_smul]
    congr 1
    ring

theorem sample_bound (p : Stage N T) (n : ℕ) : ‖sample p n‖ ≤ 2 * ‖p‖ := by
  apply (norm_add_le _ _).trans
  change ‖p.1 n‖ + ‖p.2.1 n‖ ≤ _
  rw [two_mul]
  exact add_le_add ((seqBound _ _).trans (norm_fst_le p))
    ((seqBound _ _).trans ((norm_fst_le p.2).trans (norm_snd_le p)))

end Kdv.Proof.FastGraph
