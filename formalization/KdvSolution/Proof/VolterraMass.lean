module

public import KdvSolution.Proof.Volterra

/-!
# The iterated integral estimate with an integrable coefficient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

theorem primitive_constant (a : ℝ) : PrimitiveOn L (fun _ => a) (fun _ => 0) :=
  ⟨integrable_const _,fun _ _ => by simp⟩

theorem PrimitiveOn.mul (h : PrimitiveOn L f g) (k : PrimitiveOn L r w) :
    PrimitiveOn L (fun t => f t * r t) (fun t => g t * r t + f t * w t) :=
  h.bilin k (ContinuousLinearMap.mul ℝ ℝ)

theorem PrimitiveOn.const_mul (h : PrimitiveOn L f g) (a : ℝ) :
    PrimitiveOn L (fun t => a * f t) (fun t => a * g t) := by
  simpa only [zero_mul,zero_add] using (primitive_constant a).mul h

theorem PrimitiveOn.fun_pow (h : PrimitiveOn L f g) (n : ℕ) :
    PrimitiveOn L (fun t => f t ^ n) (fun t => n * g t * f t ^ (n-1)) := by
  induction n with
  | zero => simpa using (primitive_constant (L:=L) 1)
  | succ n ih =>
    simp only [pow_succ (f _) n]
    apply (ih.mul h).congr
    refine .of_forall fun x => ?_
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring

namespace SturmTheory

def mass (f : ℝ → ℝ) (t : ℝ) := ∫ s, f s ∂interval t

theorem mass_nonneg (h : ∀ x, 0 ≤ f x) (t : ℝ) : 0 ≤ mass f t :=
  integral_nonneg h

theorem mass_mono (hi : Integrable f (interval L)) (h : ∀ x, 0 ≤ f x)
    (ht : t ∈ Icc 0 L) : mass f t ≤ mass f L := by
  unfold mass
  rw [← interval_split hi ht]
  exact le_add_of_nonneg_right (integral_nonneg h)

theorem mass_power (hi : Integrable f (interval L)) (n : ℕ) (ht : t ∈ Icc 0 L) :
    (∫ s, f s * mass f s ^ n ∂interval t) = (mass f t)^(n+1)/(n+1) := by
  have hh := ((primitive_integral hi).fun_pow (n+1)).integral ht
  change (∫ s, ((n+1:ℕ):ℝ) * f s * mass f s ^ (n+1-1) ∂interval t) =
    mass f t ^ (n+1) - mass f 0 ^ (n+1) at hh
  simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_assoc,integral_const_mul,
    show mass f 0 = 0 from integral_0 _,zero_pow (Nat.succ_ne_zero _),sub_zero] at hh
  rw [eq_div_iff (by positivity),mul_comm]
  exact hh

theorem mass_integrable (hi : Integrable f (interval L)) (n : ℕ) :
    Integrable (fun s => f s * mass f s ^ n) (interval L) :=
  product_int (ContinuousLinearMap.mul ℝ ℝ) hi ((primitive_integral hi).cont.pow n)

theorem op_unit {E : Type} [NormedRing E] [CompleteSpace E] (A : E)
    {R : ℝ} (h : ∀ n : ℕ, ‖A^n‖ ≤ R^n/(n.factorial:ℝ)) : IsUnit (1-A) := by
  obtain ⟨n,hn⟩ := ((Real.summable_pow_div_factorial R).tendsto_atTop_zero.eventually
    (eventually_lt_nhds zero_lt_one)).exists
  have hh : IsUnit (1-A^n) := ⟨Units.oneSub _ ((h n).trans_lt hn),rfl⟩
  obtain ⟨x,hx,hx'⟩ := isUnit_iff_exists.mp hh
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨(∑ i ∈ Finset.range n, A^i)*x,?_⟩,
    ⟨x*(∑ i ∈ Finset.range n, A^i),?_⟩⟩
  · rwa [← mul_assoc,mul_neg_geom_sum]
  · rwa [mul_assoc,geom_sum_mul_neg]

end SturmTheory

end Kdv.Proof
