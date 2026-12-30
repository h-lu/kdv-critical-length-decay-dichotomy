module

public import KdvSolution.Proof.HarmonicOrder
public import KdvSolution.Proof.TimeParseval

/-!
# Finite Fourier support of a cubic along one real modal plane
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {p q x y z : ℝ} {k m : ℤ} {a i : Pair} {u : Z N}

open HarmonicOrder

theorem plane_lines (ha : a ∈ positive N) (hu : OnPlane a u) :
    ∃ (v : Fin 3 → Z N) (α : Fin 3 → ℂ) (p : Fin 3 → ℝ),
      (∀ i, HarmonicOrder N (freq N a) 1 (p i)) ∧
      ∀ t, R t u = ∑ i, lineWave (α i) (p i) t • v i := by
  let w := amplitude u a
  let f := freq N a
  refine ⟨![P N (c u • φ N),P N ((2:ℝ) • cosMode N a),P N ((2:ℝ) • sinMode N a)],
    ![1,w,Complex.I*w],![0,f,f],?_,?_⟩
  · intro i
    have hp := HarmonicOrder.one (freq_harmonic (Finset.mem_filter.mp ha).1)
    fin_cases i
    · exact .zero _ _
    · exact hp
    · exact hp
  intro t
  rw [R,synthesize,Finset.sum_eq_single_of_mem _ ha,Fin.sum_univ_three]
  · have h0 : lineWave 1 0 t = 1 := by rw [lineWave,osc_zero,mul_one,Complex.one_re]
    have h1 : lineWave w f t = (osc f t * w).re := by rw [lineWave,mul_comm]
    have h2 : lineWave (Complex.I*w) f t = -(osc f t * w).im := by
      rw [lineWave,mul_assoc,mul_comm w]
      simp
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.isValue,h0,h1,h2,one_mul,planeVector,map_add,map_neg,map_smul,
      smul_smul,neg_mul,neg_smul,sub_eq_add_neg,add_assoc]
    simp only [f,w,osc,mul_comm _ (2:ℝ),neg_mul]
  intro i hi hn
  simp [hu _ hi hn,planeVector]

theorem product_cubic (hc : Critical N) (hp : 0 < p) (hq : 0 < q)
    (hf : HarmonicAt N q) (he : Outside p q)
    (v : Fin 3 → Z N) (α : Fin 3 → ℂ) (x : Fin 3 → ℝ)
    (hx : ∀ i, HarmonicOrder N p 1 (x i))
    {F : Z N → ℝ} (hF : Homogeneous 3 F) (d : ℂ) :
    (∫ t, F (∑ i, lineWave (α i) (x i) t • v i) * lineWave d q t ∂interval (period N)) = 0 := by
  obtain ⟨B,hB⟩ := hF
  let L (j : Fin 3) (t : ℝ) := lineWave (α j) (x j) t
  have hh (t : ℝ) : F (∑ i, lineWave (α i) (x i) t • v i) * lineWave d q t =
      ∑ r : Fin 3 → Fin 3, B (v ∘ r) *
        (L (r 0) t * L (r 1) t * L (r 2) t * lineWave d q t) := by
    rw [hB,B.map_sum (α:=fun _ => Fin 3) (fun _ i => L i t • v i),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [B.map_smul_univ (fun i => L (r i) t) (fun i => v (r i)),Fin.prod_univ_three,smul_eq_mul,Function.comp_def]
    ring
  simp_rw [hh]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro r _
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (three hc hp hq hf he (hx _) (hx _) (hx _) _ _ _ _)
  intro r _
  exact (cont_int ((((line_cont _ _).mul (line_cont _ _)).mul (line_cont _ _)).mul
    (line_cont _ _)) _).const_mul _

theorem plane_preserved (ha : a ∈ positive N) (hu : OnPlane a u)
    (hi : i ∈ positive N) (he : Outside (freq N a) (freq N i))
    {F : Z N → Z N} (hF : Homogeneous 3 F) (hR : ∀ t, F (R t u) = R t (F u)) :
    amplitude (F u) i = 0 := by
  have h : Critical N := ⟨_,(Finset.mem_filter.mp ha).1⟩
  obtain ⟨v,d,x,hx,hv⟩ := plane_lines ha hu
  let w := amplitude (F u) i
  have hp := frequency_pos hi
  have hf := freq_harmonic (Finset.mem_filter.mp hi).1
  have hh := product_cubic h (frequency_pos ha) hp hf he v d x hx
    (hF.post (Complex.reCLM.comp (oscillating N i))) w
  have h1 (t : ℝ) : (Complex.reCLM.comp (oscillating N i))
      (F (∑ j, lineWave (d j) (x j) t • v j)) = lineWave w (freq N i) t := by
    rw [← hv,hR]
    exact congrArg Complex.re (amp_R (pos_signed hi) (F u) t)
  simp_rw [h1] at hh
  rw [line_pair h hf hf hp hp,ite_eq_left rfl,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re] at hh
  by_contra hn
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hn
  have ht := period_pos h
  exact (show 0 < period N * ‖w‖^2 / 2 by positivity).ne hh.symm

end Kdv.Proof
