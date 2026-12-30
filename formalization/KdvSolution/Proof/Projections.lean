module

public import KdvSolution.Proof.ModeGenerator

/-!
# Orthogonal projections and the actual semigroup on each summand
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

theorem P_stable (w : Stable N) : P N (w:State N) = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr w.2

theorem Q_mode (z : Z N) : Q N (z:State N) = 0 :=
  Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero z.2

theorem Q_self (w : Stable N) : Q N (w:State N) = w :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem PQ (x : State N) : (P N x : State N) + (Q N x : State N) = x :=
  Submodule.starProjection_add_starProjection_orthogonal _

theorem P_norm (x : State N) : ‖P N x‖ ≤ ‖x‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le _ _

theorem Q_norm (x : State N) : ‖Q N x‖ ≤ ‖x‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le _ _

theorem pyth (x : Z N) (w : Stable N) :
    ‖(x:State N) + (w:State N)‖^2 = ‖x‖^2 + ‖w‖^2 := by
  have hz : inner ℝ (x : State N) (w : State N) = 0 :=
    ((M N).mem_orthogonal _).mp w.2 x x.2
  rw [norm_add_sq_real,hz,mul_zero,add_zero]
  rfl

theorem PQ_sq (x : State N) : ‖x‖^2 = ‖P N x‖^2 + ‖Q N x‖^2 := by
  simpa only [PQ] using pyth (P N x) (Q N x)

def stableMap (h : Critical N) (t : ℝ) : Stable N →L[ℝ] Stable N :=
  (Q N).comp ((semi h t).comp (M N)ᗮ.subtypeL)

theorem stableMap_apply (h : Critical N) (ht : 0 ≤ t) (w : Stable N) :
    (stableMap h t w : State N) = semi h t (w:State N) :=
  Submodule.starProjection_eq_self_iff.mpr (S_stable h ht w)

theorem decompose_S (h : Critical N) (ht : 0 ≤ t) (x : State N) :
    semi h t x = (R t (P N x) : State N) + (stableMap h t (Q N x) : State N) := by
  rw [stableMap_apply h ht,← S_mode h ht,← map_add,PQ]

theorem P_S (h : Critical N) (ht : 0 ≤ t) (x : State N) :
    P N (semi h t x) = R t (P N x) := by
  rw [decompose_S h ht,map_add,P_self,P_stable,add_zero]

theorem Q_S (h : Critical N) (ht : 0 ≤ t) (x : State N) :
    Q N (semi h t x) = stableMap h t (Q N x) := by
  rw [decompose_S h ht,map_add,Q_mode,Q_self,zero_add]

theorem period_return (h : Critical N) (x : Z N) : R (period N) x = x := by
  simpa only [zero_add,rotate_zero h] using rotate_period h 0 x

theorem period_multiple (h : Critical N) (n : ℕ) (x : Z N) :
    R (n * period N) x = x := by
  induction n with
  | zero => simp [rotate_zero h]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,rotate_period h,ih]

theorem good_pos (h : Critical N) (hg : GoodPeriod N T) : 0 < T := by
  obtain ⟨n,hn,rfl⟩ := hg.1
  exact mul_pos (by positivity) (period_pos h)

theorem good_return (h : Critical N) (hg : GoodPeriod N T) (x : Z N) : R T x = x := by
  obtain ⟨n,_,rfl⟩ := hg.1
  exact period_multiple h n x

theorem good_contraction (h : Critical N) (hg : GoodPeriod N T) :
    ‖stableMap h T‖ < 1 / 4 := by
  obtain ⟨U,hU,r,hr,hu⟩ := hg.2
  have ht := (good_pos h hg).le
  have he : U T = semi h T := generated_unique (len_pos h) hU ht
  rw [he] at hu
  have hr' : r < 1 / 4 := by simpa using hr.2
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hr.1 ?_) hr'
  intro w
  change ‖(stableMap h T w:State N)‖ ≤ _
  rw [stableMap_apply h ht]
  exact hu w

end Kdv.Proof
