module

public import KdvSolution.Proof.TimeOrthogonal

/-!
# Integration and finite Parseval identity allowing inactive overlaps
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {ι κ : Type} {S : Finset ι} {p : ι → ℝ} {U : Finset κ} {q : κ → ℝ}

def band (S : Finset ι) (p : ι → ℝ) (a : ι → ℂ) (t : ℝ) :=
  ∑ i ∈ S, lineWave (a i) (p i) t

theorem band_cont (S : Finset ι) (p : ι → ℝ) (a : ι → ℂ) : Continuous (band S p a) :=
  continuous_finsetSum _ (fun _ _ => line_cont _ _)

structure BandData (N : ℕ) (S : Finset ι) (p : ι → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < p i
  harm : ∀ i ∈ S, HarmonicAt N (p i)
  inj : InjOn p (S : Set ι)

namespace BandData
theorem mean (b : BandData N S p) (h : Critical N) (a : ι → ℂ) :
    (∫ t, band S p a t ∂interval (period N)) = 0 := by
  unfold band
  rw [integral_finsetSum _ (fun i _ => cont_int (line_cont _ _) _)]
  apply Finset.sum_eq_zero
  intro i hi
  rw [line_int h (b.harm i hi),ite_eq_right (b.pos i hi).ne']

theorem pair (b : BandData N S p) (d : BandData N U q) (h : Critical N)
    (a : ι → ℂ) (c : κ → ℂ) :
    (∫ t, band S p a t * band U q c t ∂interval (period N)) =
    ∑ i ∈ S, ∑ j ∈ U, if p i = q j then period N * (a i * conj (c j)).re / 2 else 0 := by
  unfold band
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => cont_int (continuous_finsetSum _ fun j _ =>
    (line_cont _ _).fun_mul (line_cont _ _)) _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => cont_int ((line_cont _ _).fun_mul (line_cont _ _)) _)]
  apply Finset.sum_congr rfl
  intro j hj
  exact line_pair h (b.harm i hi) (d.harm j hj) (b.pos i hi) (d.pos j hj) _ _

theorem square (b : BandData N S p) (h : Critical N) (a : ι → ℂ) :
    (∫ t, band S p a t ^ 2 ∂interval (period N)) =
    period N / 2 * ∑ i ∈ S, ‖a i‖^2 := by
  simp_rw [sq]
  rw [b.pair b h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem _ hi,ite_eq_left rfl,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  · ring
  intro j hj hn
  exact ite_eq_right (fun he => hn (b.inj hi hj he).symm)

theorem orthogonal (b : BandData N S p) (d : BandData N U q) (h : Critical N)
    (a : ι → ℂ) (c : κ → ℂ) (ho : ∀ i ∈ S, ∀ j ∈ U, p i = q j → c j = 0) :
    (∫ t, band S p a t * band U q c t ∂interval (period N)) = 0 := by
  rw [b.pair d h]
  exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
    split
    · rename_i he
      simp [ho _ hi _ hj he]
    · rfl

end BandData

end Kdv.Proof
