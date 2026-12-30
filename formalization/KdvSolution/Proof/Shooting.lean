module

public import KdvSolution.Proof.Variation
public import KdvSolution.Proof.WeakKdv

/-!
# Shooting for third-order boundary problems
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Shooting


open ContinuousLinearMap Variation

abbrev Trip (𝕜 : Type) := 𝕜 × 𝕜 × 𝕜
variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]

def X : Trip 𝕜 →L[ℝ] 𝕜 := fst ℝ _ _
def V : Trip 𝕜 →L[ℝ] 𝕜 := (fst ℝ _ _).comp (snd ℝ _ _)
def Y : Trip 𝕜 →L[ℝ] 𝕜 := (snd ℝ _ _).comp (snd ℝ _ _)

def BC (L : ℝ) (y : ℝ → Trip 𝕜) : Prop := (y 0).1 = 0 ∧ (y L).1 = 0 ∧ (y L).2.1 = 0

theorem solve (A : Trip 𝕜 →L[ℝ] Trip 𝕜)
    (uniq : ∀ y : ℝ → Trip 𝕜, BC L y →
      PrimitiveOn L y (fun t => A (y t)) → (y 0).2 = 0)
    {b : ℝ → Trip 𝕜} (hb : Integrable b (interval L)) :
    ∃ y, BC L y ∧ PrimitiveOn L y (fun t => A (y t) + b t) := by
  let D : (𝕜 × 𝕜) →ₗ[ℝ] 𝕜 × 𝕜 :=
    ((X.prod V).comp ((expOp A L).comp (inr ℝ 𝕜 (𝕜 × 𝕜)))).toLinearMap
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h0 : expOp A 0 (0,z) = (0,z) := by rw [exp_zero]; rfl
    have h := uniq (fun t => expOp A t (0,z))
      ⟨congrArg Prod.fst h0,congrArg Prod.fst hz,congrArg Prod.snd hz⟩
      (hom A _ L)
    rwa [h0] at h
  obtain ⟨p,hp0,hp⟩ := particular A hb
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hinj (-(p L).1,-(p L).2.1)
  have he : expOp A 0 (0,z) = (0,z) := by rw [exp_zero]; rfl
  have h1 : (expOp A L (0,z)).1 = -(p L).1 := congrArg Prod.fst hz
  have h2 : (expOp A L (0,z)).2.1 = -(p L).2.1 := congrArg Prod.snd hz
  refine ⟨fun t => expOp A t (0,z) + p t,⟨?_,?_,?_⟩,?_⟩
  · simp only [he,hp0,add_zero]
  · simp only [Prod.fst_add,h1,neg_add_cancel]
  · simp only [Prod.fst_add,Prod.snd_add,h2,neg_add_cancel]
  · apply ((hom A (0,z) L).add hp).congr
    exact .of_forall fun t => by simp only [map_add,add_assoc]

def ode (h : ℝ) : Trip 𝕜 →L[ℝ] Trip 𝕜 := V.prod (Y.prod (-(h⁻¹ • X) - V))

def load (h : ℝ) : 𝕜 →L[ℝ] Trip 𝕜 :=
  (0 : 𝕜 →L[ℝ] 𝕜).prod ((0 : 𝕜 →L[ℝ] 𝕜).prod (h⁻¹ • ContinuousLinearMap.id ℝ _))

theorem weak_steps {h : ℝ} {y : ℝ → Trip 𝕜} (f : H L 𝕜) (hy : BC L y)
    (sol : PrimitiveOn L y (fun t => ode h (y t) + load h (f t))) :
    ∃ u v w : H L 𝕜, Edge u v 0 0 ∧ Edge v w (y 0).2.1 0 ∧
      Edge w (-(h⁻¹ • (u-f))-v) (y 0).2.2 (y L).2.2 := by
  have hx := sol.map X
  have hv := sol.map V
  have hw := sol.map Y
  let u := (mem2_closed hx.cont).toLp _
  let v := (mem2_closed hv.cont).toLp _
  let w := (mem2_closed hw.cont).toLp _
  have eu := (mem2_closed hx.cont).coeFn_toLp
  have ev := (mem2_closed hv.cont).coeFn_toLp
  have ew := (mem2_closed hw.cont).coeFn_toLp
  refine ⟨u,v,w,⟨_,hx.congr ?_,eu,hy.1,hy.2.1⟩,⟨_,hv.congr ?_,ev,rfl,hy.2.2⟩,
    ⟨_,hw.congr ?_,ew,rfl,rfl⟩⟩
  · apply EventuallyEq.trans _ ev.symm
    exact .of_forall fun t => add_zero ((y t).2.1)
  · apply EventuallyEq.trans _ ew.symm
    exact .of_forall fun t => add_zero ((y t).2.2)
  · filter_upwards [Lp.coeFn_sub (-(h⁻¹ • (u-f))) v,Lp.coeFn_neg (h⁻¹ • (u-f)),
      Lp.coeFn_smul h⁻¹ (u-f),Lp.coeFn_sub u f,eu,ev] with t h1 h2 h3 h4 h5 h6
    change u t = (y t).1 at h5
    change v t = (y t).2.1 at h6
    change -(h⁻¹ • (y t).1) - (y t).2.1 + h⁻¹ • f t = _
    rw [h1,Pi.sub_apply,h2,Pi.neg_apply,h3,Pi.smul_apply,h4,Pi.sub_apply,h5,h6,smul_sub]
    abel

end Kdv.Proof.Shooting
