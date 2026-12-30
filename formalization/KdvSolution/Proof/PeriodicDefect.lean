module

public import KdvSolution.Proof.ModelUnique
public import KdvSolution.Proof.Signal

/-!
# Rigidity of a forced periodic difference on the center subspace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ}

/-- A secular term cannot occur in a periodic solution. After its removal, the
remaining periodic free solution has zero trace by the stable contraction. -/
theorem periodic_defect (h : Critical N) (u : ℝ → State N) (d : Z N) (g : ℝ → ℝ)
    (hu : Function.Periodic u (period N))
    (hd : ∀ s, ∃ v : State N, HasDerivAt u v s ∧
      Graph (u s) (v - (R s d:State N)) (g s)) : d = 0 ∧ g 0 = 0 := by
  choose v hv hG using hd
  have hL := len_pos h
  let r := fun s : ℝ => u s - s • (R s d:State N)
  let w := fun s : ℝ => v s - ((R s d:State N) + s • (AM (R s d):State N))
  have hr (s : ℝ) : HasDerivAt r (w s) s := by
    have he : HasDerivAt (fun t => (R t d:State N)) (AM (R s d):State N) s :=
      (M N).subtypeL.hasFDerivAt.comp_hasDerivAt _ (R_deriv h d s)
    have hs : HasDerivAt (fun t : ℝ => t • (R t d:State N))
        ((R s d:State N) + s • (AM (R s d):State N)) s := by
      rw [add_comm,← one_smul ℝ (R s d:State N)]
      exact (hasDerivAt_id' s).smul he
    exact (hv s).fun_sub hs
  have ha (s : ℝ) : Forward (r s) (w s) := by
    refine ⟨g s,?_⟩
    simpa only [r,w,smul_zero,sub_zero,sub_add_eq_sub_sub] using
      (hG s).sub hL.le ((mode_graph h (R s d)).smul hL.le s)
  obtain ⟨T,hT⟩ := good h
  have ht := good_pos h hT
  have huT : u T = u 0 := by
    obtain ⟨n,_,rfl⟩ := hT.1
    simpa only [nsmul_eq_mul,zero_add] using (hu.nsmul n) 0
  have h0 : r 0 = u 0 := by simp [r]
  have hi : Forward (u 0) (w 0) := h0 ▸ ha 0
  have he : r T = semi h T (u 0) :=
    (maximal hL ℝ).unique_solution (f:=r) (g:=w) hi h0 ht.le
      (continuous_iff_continuousAt.mpr fun s => (hr s).continuousAt).continuousOn
      (fun t _ => (hr t).hasDerivWithinAt) (fun t _ => ha t)
  dsimp only [r] at he
  rw [huT,good_return h hT] at he
  have hp := congrArg (P N) he
  rw [map_sub,map_smul,P_self,P_S h ht.le,good_return h hT] at hp
  have hd0 : d = 0 := (smul_eq_zero.mp (sub_eq_self.mp hp)).resolve_left ht.ne'
  rw [hd0,Submodule.coe_zero,smul_zero,sub_zero] at he
  have hm := mode_graph h (P N (u 0))
  rw [fixed_center h hT he.symm] at hm
  exact ⟨hd0,graph_trace hL (hG 0) hm⟩

end Kdv.Proof
