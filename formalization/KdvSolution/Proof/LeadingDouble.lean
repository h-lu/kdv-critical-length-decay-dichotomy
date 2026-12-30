module

public import KdvSolution.Proof.TimeParseval

/-!
# Isolation of the top active double and its exact coefficient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {z : Z N} {a i j : Pair} {σ : ℝ}

def TopActive (z : Z N) (a : Pair) :=
  ∀ i ∈ signed N, amplitude z i ≠ 0 → freq N i ≤ freq N a

theorem active_top (ha : a ∈ positive N)
    (hm : ∀ i ∈ positive N, amplitude z i ≠ 0 → freq N i ≤ freq N a) : TopActive z a := by
  intro i hi he
  rcases signed_cases hi with h|h
  · exact hm i h he
  have hs := frequency_pos h
  rw [freq_swap] at hs
  exact le_trans (neg_pos.mp hs).le (frequency_pos ha).le

theorem active_double (ha : a ∈ positive N) (hm : TopActive z a) :
    signal z (2*freq N a) = β N a * amplitude z a ^ 2 := by
  have hs := pos_signed ha
  have hi : (a,a) ∈ (interactions N).filter (fun ij => sumFreq N ij = 2*freq N a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,hs⟩,(two_mul _).symm⟩
  rw [signal,Finset.sum_eq_single_of_mem _ hi]
  · rw [β]
    push_cast
    ring
  rintro ⟨i,j⟩ hij hn
  obtain ⟨hh,he⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hh
  change freq N i + freq N j = 2 * freq N a at he
  by_cases hx : amplitude z i = 0
  · simp [hx]
  by_cases hy : amplitude z j = 0
  · simp [hy]
  have h1 := hm i hi hx
  have h2 := hm j hj hy
  have ei : i = a := freq_inj N (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp ha).1
    (by linarith)
  have ej : j = a := freq_inj N (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp ha).1
    (by linarith)
  exact (hn (Prod.ext ei ej)).elim

theorem beta_ne (h : Critical N) (test : DoubleTest N) (ha : a ∈ positive N) :
    β N a ≠ 0 :=
  div_ne_zero (mul_ne_zero (test_gamma h test ha)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (d_ne (pos_signed ha))))) (by norm_num)

theorem delta_pos (h : Critical N) (test : DoubleTest N) (ha : a ∈ positive N) :
    0 < δ N a := by
  have h1 := norm_pos_iff.mpr (beta_ne h test ha)
  have h2 := len_pos h
  unfold δ
  positivity

theorem b_range (ha : a ∈ positive N) : b N a ∈ Ioo (0:ℝ) (1/9) := by
  have hd := disc_pos (Finset.mem_filter.mp ha).1
  have hp := frequency_pos ha
  unfold b
  exact ⟨by positivity,by nlinarith⟩

theorem double_weight (h : Critical N) (z : Z N) (a : Pair) :
    2 * ‖β N a * amplitude z a ^ 2‖ ^ 2 = δ N a * Y z a ^ 2 := by
  rw [δ,Y,norm_mul,norm_pow]
  have hl := (len_pos h).ne'
  field_simp
  ring

end Kdv.Proof
