module

public import KdvSolution.Proof.EndpointDerivative
public import KdvSolution.Proof.SpatialProduct

/-!
# The spatial Lax identity on the full generator domain
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable {U V₁ W : ℝ → ℝ} {τ : ℝ}

def candidate (τ : ℝ) (U V₁ f g : ℝ → ℝ) (x : ℝ) :=
  (1/6:ℝ)*((V₁ x + τ)*f x - 2*U x*g x)

def velocity (τ : ℝ) (U V₁ W f g : ℝ → ℝ) (x : ℝ) :=
  (1/6:ℝ)*(W x*f x + (τ - V₁ x)*g x + 2*U x*(1/4 + 1/6*U x)*f x)

theorem candidate_first (hf : PrimitiveOn L f g)
    (hg : PrimitiveOn L g (fun t => -(1/4 + U t/6)*f t))
    (hu : PrimitiveOn L U V₁) (hv : PrimitiveOn L V₁ W) :
    PrimitiveOn L (candidate τ U V₁ f g) (velocity τ U V₁ W f g) := by
  have hh := ((((hv.add (primitive_constant τ)).mul hf).sub
    ((hu.const_mul 2).mul hg)).const_mul (1/6))
  apply hh.congr
  exact .of_forall fun x => by unfold velocity; ring

theorem candidate_second (hf : PrimitiveOn L f g)
    (hg : PrimitiveOn L g (fun t => -(1/4 + U t/6)*f t))
    (hu : PrimitiveOn L U V₁) (hv : PrimitiveOn L V₁ W)
    (hw : PrimitiveOn L W (fun t => -p t - V₁ t)) :
    PrimitiveOn L (velocity τ U V₁ W f g)
      (fun t => -((p t - U t*V₁ t)/6)*f t -
        (1/4+U t/6)*candidate τ U V₁ f g t) := by
  have hq := (primitive_constant (L:=L) (1/4)).add (hu.const_mul (1/6))
  have hh := ((((hw.mul hf).add (((primitive_constant τ).sub hv).mul hg)).add
    (((hu.const_mul 2).mul hq).mul hf)).const_mul (1/6))
  apply hh.congr
  exact .of_forall fun x => by unfold candidate; ring

theorem lax (hL : 0 < L) (n : ℕ) (h : KJet u p v τ) :
    fderiv ℝ (ell hL n) u (p+flux hL v v) = τ/6 * ell hL n u := by
  have hz := (zero_iff_edge hL.le).mpr h.1
  obtain ⟨⟨U,hu,he,hu0,huL⟩,w,a,b,⟨V₁,hv,h₁,hv0,hvL⟩,W,hw,h₂,_,_⟩ := h
  have hw' : PrimitiveOn L W (fun t => -p t - V₁ t) := by
    apply hw.congr
    filter_upwards [Lp.coeFn_sub (-p) v,Lp.coeFn_neg p,h₁] with t ht ht' htv
    rw [ht,Pi.sub_apply,ht',Pi.neg_apply,htv]
  have ha := hu.congr h₁
  have hb := hv.congr h₂
  have hs := left_driven hL u
  let f := leftSol hL u
  let g := slopeSol hL u
  have hg : PrimitiveOn L g (fun t => -(1/4+U t/6)*f t) := by
    apply hs.second.congr
    filter_upwards [he] with t ht
    rw [potential,ht]; unfold f; ring
  have hd : Driven u 0 (perturb hL u (p+flux hL v v))
      (candidate τ U V₁ f g) (velocity τ U V₁ W f g) := by
    refine ⟨perturb_int _ _ _,?_,?_,candidate_first hs.first hg ha hb,?_⟩
    · simp [candidate,f,hs.left,hu0]
    · simp [velocity,f,hs.left,hu0,hv0]
    apply (candidate_second hs.first hg ha hb hw').congr
    filter_upwards [he,h₁,flux_ae hL hz v,Lp.coeFn_add p (flux hL v v)]
      with t htu htv ht hta
    rw [perturb,potential,hta,Pi.add_apply,ht,htu,htv,sub_eq_add_neg (p t)]
  rw [ell_variation hL n hd,ell_eq,candidate,huL,hvL]
  unfold f
  ring

end Kdv.Proof.SturmTheory
