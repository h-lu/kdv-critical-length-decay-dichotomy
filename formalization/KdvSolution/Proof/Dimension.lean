module

public import KdvSolution.Proof.Diagonal

/-!
# A real orthogonal basis indexed by the ordered positive representations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

theorem diagonal_unique (ha : a ∈ pairs N) (hb : b ∈ pairs N)
    (ea : a.1=a.2) (eb : b.1=b.2) : a=b := by
  apply freq_inj N ha hb
  simp [freq,numerator,ea,eb]

def axis (N : ℕ) (a : Pair) : State N :=
  if a.2 < a.1 then cosMode N a else if a.1 < a.2 then sinMode N a.swap else φ N

theorem axis_cos (ha : a ∈ positive N) : axis N a = cosMode N a :=
  ite_eq_left (Finset.mem_filter.mp ha).2

theorem axis_sin (ha : a ∈ positive N) : axis N a.swap = sinMode N a := by
  have lt := (Finset.mem_filter.mp ha).2
  simp [axis,lt,lt.asymm]

theorem axis_diag (eq : a.1=a.2) : axis N a = φ N := by simp [axis,eq]

theorem axis_cases (ha : a ∈ pairs N) :
    (a ∈ positive N ∧ axis N a = cosMode N a) ∨
    (a.swap ∈ positive N ∧ axis N a = sinMode N a.swap) ∨
    (a.1=a.2 ∧ Stationary N ∧ axis N a = φ N) := by
  rcases lt_trichotomy a.2 a.1 with lt | eq | gt
  · exact Or.inl ⟨Finset.mem_filter.mpr ⟨ha,lt⟩,ite_eq_left lt⟩
  · exact Or.inr (.inr ⟨eq.symm,⟨a,ha,eq.symm⟩,axis_diag eq.symm⟩)
  · have hm : a.swap ∈ positive N := Finset.mem_filter.mpr ⟨swap_mem ha,gt⟩
    exact Or.inr (.inl ⟨hm,by simpa only [Prod.swap_swap] using axis_sin hm⟩)

theorem axis_pos (ha : a ∈ pairs N) : 0 < ⟪axis N a, axis N a⟫_ℝ := by
  have hl := len_pos (N:=N) ⟨a,ha⟩
  rcases axis_cases ha with ⟨h,e⟩|⟨h,e⟩|⟨-,h,e⟩
  · rw [e,cos_inner_cos h h,ite_eq_left rfl]; positivity
  · rw [e,sin_inner_sin h h,ite_eq_left rfl]; positivity
  · rw [e,phi_self h]; positivity

theorem axis_orth (ha : a ∈ pairs N) (hb : b ∈ pairs N) (he : a ≠ b) :
    ⟪axis N a, axis N b⟫_ℝ = 0 := by
  rcases axis_cases ha with ⟨p,h⟩|⟨p,h⟩|⟨ea,p,h⟩ <;>
    rcases axis_cases hb with ⟨q,k⟩|⟨q,k⟩|⟨eb,q,k⟩ <;> rw [h,k]
  · rw [cos_inner_cos p q,ite_eq_right he]
  · exact cos_inner_sin p q
  · exact (real_inner_comm _ _).trans (phi_cos q p)
  · exact sin_inner_cos p q
  · rw [sin_inner_sin p q,ite_eq_right (Prod.swap_injective.ne he)]
  · exact (real_inner_comm _ _).trans (phi_sin q p)
  · exact phi_cos p q
  · exact phi_sin p q
  · exact (he (diagonal_unique ha hb ea eb)).elim

def axes (N : ℕ) (a : ↥(pairs N)) : State N := axis N a.val

theorem axes_linearIndependent (N : ℕ) : LinearIndependent ℝ (axes N) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have ht := congrArg (fun v => ⟪v,axes N i⟫_ℝ) hg
  rw [sum_inner,inner_zero_left,Finset.sum_eq_single i] at ht
  · rw [real_inner_smul_left] at ht
    exact (mul_eq_zero.mp ht).resolve_right (axis_pos i.property).ne'
  · intro j _ hne
    rw [real_inner_smul_left]
    exact mul_eq_zero_of_right _ (axis_orth j.property i.property (fun e => hne (Subtype.ext e)))
  · simp

theorem range_axes (N : ℕ) : range (axes N) = (generators N : Set (State N)) := by
  ext v
  simp only [generators,Finset.mem_coe,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    rcases axis_cases ha with ⟨p,h⟩|⟨p,h⟩|⟨-,p,h⟩
    · exact Or.inl (.inl ⟨a,p,h.symm⟩)
    · exact Or.inl (.inr ⟨a.swap,p,h.symm⟩)
    · right; rw [ite_eq_left p, Finset.mem_singleton]; exact h
  · rintro ((⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | h)
    · exact ⟨⟨a,pos_pair ha⟩,axis_cos ha⟩
    · exact ⟨⟨a.swap,swap_mem (pos_pair ha)⟩,axis_sin ha⟩
    split at h
    · rename_i hs
      obtain ⟨a,ha,e⟩ := hs
      exact ⟨⟨a,ha⟩,(axis_diag e).trans (Finset.mem_singleton.mp h).symm⟩
    · simp at h

theorem dim_eq (N : ℕ) : dim N = (pairs N).card := by
  unfold dim Z M
  rw [← range_axes,finrank_span_eq_card (axes_linearIndependent N),Fintype.card_coe]

end Kdv.Proof
