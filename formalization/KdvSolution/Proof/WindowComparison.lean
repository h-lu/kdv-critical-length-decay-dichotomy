module

public import KdvSolution.Proof.TraceSignal

/-!
# Simultaneous bounds for the state and the trace with their distinct error scales
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)
variable {T r C A : ℝ} {z : Z N} {w : Stable N} {y : ℝ → Z N}

def traceError (z : Z N) (w : Stable N) := ‖z‖^3 + (‖z‖ + ‖w‖)*‖w‖

def record (hT : 0 < T) (u : State N) := (windows q.length hT u).2.2

def timeError (hT : 0 < T) (z : Z N) (w : Stable N) :=
  q.record hT (q.reassemble z w) - freeTrace q.length hT (w:State N) - q.signal T z

structure WindowControl (hT : 0 < T) (C : ℝ) (z : Z N) (w : Stable N) (y : ℝ → Z N) :
    Prop where
  path : q.CenterPath T C z y
  state : StateEstimate q.m (semi q.crit) T C z w (q.actual z w) y
  uniform : ∀ t ∈ Icc (0:ℝ) T, ‖q.diffState z w y t‖ ≤ C * stepError z w
  trace : ‖q.timeError hT z w‖ ≤ C * traceError z w

theorem timeError_bound (hT : 0 < T) (h : q.CenterPath T A z y) (w : Stable N) :
    ‖q.timeError hT z w‖ ≤ ‖run q.length hT‖ * ‖h.err hT w‖ +
      ‖(run q.length hT h.data).2.2 - q.signal T z‖ := by
  let R := run q.length hT
  have he : q.timeError hT z w = (R (h.err hT w)).2.2 + ((R h.data).2.2 - q.signal T z) := by
    simp only [R,timeError,record,windows,freeTrace,CenterPath.err,map_sub,Prod.snd_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_snd_le _).trans ((norm_snd_le _).trans (R.le_opNorm _))) le_rfl)

theorem window_control (hT : 0 < T) :
    ∃ r > 0, ∃ C > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖+‖w‖ ≤ r →
      ∃ y, q.WindowControl hT C z w y := by
  obtain ⟨a,ha,A,hA,hm⟩ := q.center_exists hT
  obtain ⟨b,hb,B,hB,he⟩ := q.input_error hT
  obtain ⟨D,hD,ht⟩ := q.trace_compare hT hA
  let L := linearConstant (len N) T
  have hL : 0 < L := by unfold L linearConstant; positivity
  let R := ‖run q.length hT‖
  have hR : 0 ≤ R := norm_nonneg (run q.length hT)
  let C := A + 2*L*B + 2*B + (R*B+D)
  have hp : 0 ≤ R*B := by positivity
  have hi : 0 ≤ 2*L*B := by positivity
  refine ⟨min (min a b) 1,by positivity,C,by unfold C; positivity,fun z w hw => ?_⟩
  obtain ⟨hs,h1⟩ := le_min_iff.mp hw
  obtain ⟨hz,hb'⟩ := le_min_iff.mp hs
  obtain ⟨y,h⟩ := hm z (by linarith [norm_nonneg w])
  have hi' : ‖h.err hT w‖ ≤ B * stepError z w := he h w hb'
  have hs' : 0 ≤ stepError z w := by unfold stepError; positivity
  obtain ⟨hx,hx',hu⟩ := x_output q.length hT _ (h.window hT w)
  refine ⟨y,⟨⟨h.solves,h.bounded,fun s hss => (h.near s hss).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _))⟩,
    ⟨_,hx,?_⟩,?_,?_⟩⟩
  · apply hx'.trans
    calc
      _ ≤ 2*L*(B * stepError z w) := mul_le_mul_of_nonneg_left hi' (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hs'
  · intro t hst
    refine (hu t hst).trans ((mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hs'
  · have hz1 : ‖z‖ ≤ 1 := by linarith [norm_nonneg w]
    have h4 : stepError z w ≤ traceError z w :=
      add_le_add (pow_le_pow_of_le_one (norm_nonneg _) hz1 (by decide)) le_rfl
    have h3 : ‖z‖^3 ≤ traceError z w := le_add_of_nonneg_right (by positivity)
    apply (q.timeError_bound hT h w).trans
    calc
      _ ≤ R * (B * traceError z w) + D * traceError z w :=
        add_le_add (mul_le_mul_of_nonneg_left
          (hi'.trans (mul_le_mul_of_nonneg_left h4 hB.le)) hR)
          ((ht h).trans (mul_le_mul_of_nonneg_left h3 hD.le))
      _ ≤ _ := by
        rw [← mul_assoc,← add_mul]
        exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (hs'.trans h4)

end Kdv.Proof.NormalForm
