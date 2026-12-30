module

public import KdvSolution.Proof.Counts

/-!
# Real coordinates, reconstruction, and the orthogonal projection
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

theorem axis_mem (ha : a ∈ pairs N) : axis N a ∈ M N := by
  rw [M,← range_axes]
  exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

theorem cos_mem (ha : a ∈ positive N) : cosMode N a ∈ M N := axis_cos ha ▸ axis_mem (pos_pair ha)
theorem sin_mem (ha : a ∈ positive N) : sinMode N a ∈ M N :=
  axis_sin ha ▸ axis_mem (swap_mem (pos_pair ha))
theorem phi_mem (hs : Stationary N) : φ N ∈ M N := by
  obtain ⟨i,hi,he⟩ := hs
  rw [← axis_diag (N:=N) he]
  exact axis_mem hi

theorem plane_mem (ha : a ∈ positive N) (u : ℂ) : planeVector N a u ∈ M N :=
  (M N).sub_mem ((M N).smul_mem _ (cos_mem ha)) ((M N).smul_mem _ (sin_mem ha))

theorem c_zero_of (hs : ¬Stationary N) (z : Z N) : c z = 0 := ite_eq_right hs

theorem synth_mem (t : ℝ) (z : Z N) : synthesize t z ∈ M N := by
  apply (M N).add_mem
  · by_cases hs : Stationary N
    · exact (M N).smul_mem _ (phi_mem hs)
    rw [c_zero_of hs,zero_smul]
    exact (M N).zero_mem
  exact (M N).sum_mem fun a ha => plane_mem ha _

theorem P_self (z : Z N) : P N (z : State N) = z :=
  (M N).orthogonalProjectionOnto_mem_subspace_eq_self _

theorem coe_R (t : ℝ) (z : Z N) : (R t z : State N) = synthesize t z :=
  congrArg Subtype.val (P_self (N:=N) ⟨_,synth_mem t z⟩)

theorem amplitude_parts (z : Z N) (a : Pair) :
    (amplitude z a).re = ⟪(z:State N),cosMode N a⟫_ℝ / (6*len N) ∧
    (amplitude z a).im = -⟪(z:State N),sinMode N a⟫_ℝ / (6*len N) := by
  unfold amplitude
  rw [show 6*(len N:ℂ) = ((6*len N:ℝ):ℂ) by push_cast; rfl,div_eq_mul_inv,
    ← Complex.ofReal_inv]
  have hi : len N * ((len N)⁻¹ * (len N)⁻¹) = (len N)⁻¹ := by
    by_cases h : len N = 0
    · simp [h]
    rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
  simp [Complex.mul_re,Complex.mul_im,div_eq_mul_inv,hi]

theorem amp_cos (h : Critical N) (z : Z N) (a : Pair) :
    ⟪(z:State N),cosMode N a⟫_ℝ = 6*len N*(amplitude z a).re := by
  rw [(amplitude_parts _ _).1,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (len_pos h).ne')]

theorem amp_sin (h : Critical N) (z : Z N) (a : Pair) :
    ⟪(z:State N),sinMode N a⟫_ℝ = -(6*len N*(amplitude z a).im) := by
  rw [(amplitude_parts _ _).2,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (len_pos h).ne'),
    neg_neg]

theorem c_phi (hs : Stationary N) (z : Z N) :
    ⟪(z:State N),φ N⟫_ℝ = 3*len N/2*c z := by
  have h : Critical N := hs.elim fun _ h => ⟨_,h.1⟩
  have := (len_pos h).ne'
  rw [c,ite_eq_left hs]
  field_simp

theorem coord_ext (h : Critical N) {z w : Z N} (h0 : c z = c w)
    (hp : ∀ a ∈ positive N, amplitude z a = amplitude w a) : z = w := by
  let d : State N := z.val-w.val
  have hd : d ∈ M N := (M N).sub_mem z.property w.property
  have ho (i : ↥(pairs N)) : ⟪d,axes N i⟫_ℝ = 0 := by
    rw [show d = (z:State N) - w by rfl, inner_sub_left, axes]
    rcases axis_cases i.property with ⟨ha,he⟩ | ⟨ha,he⟩ | ⟨-,hs,he⟩
    · rw [he,amp_cos h,amp_cos h,hp _ ha,sub_self]
    · rw [he,amp_sin h,amp_sin h,hp _ ha,sub_self]
    · rw [he,c_phi hs,c_phi hs,h0,sub_self]
  rw [M,← range_axes,Submodule.mem_span_range_iff_exists_fun] at hd
  obtain ⟨f,hf⟩ := hd
  have hz : ⟪d,d⟫_ℝ = 0 := by
    calc
      _ = ⟪d,∑ i, f i • axes N i⟫_ℝ := by rw [hf]
      _ = 0 := by simp [inner_sum,real_inner_smul_right,ho]
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz))

end Kdv.Proof
