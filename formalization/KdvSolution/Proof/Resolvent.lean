module

public import KdvSpec

/-!
# Resolvents of a maximal dissipative graph on a real or complex Hilbert space
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


/-- A graph description avoids extending an unbounded map off its domain.
The last field is solvability on the whole Hilbert space. -/
structure MD (𝕜 : Type) {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] (A : E → E → Prop) : Prop where
  add : ∀ {x y u v}, A x y → A u v → A (x+u) (y+v)
  smul : ∀ a : 𝕜, ∀ {x y}, A x y → A (a • x) (a • y)
  single : ∀ {y}, A 0 y → y=0
  diss : ∀ {x y}, A x y → RCLike.re ⟪x,y⟫_𝕜 ≤ 0
  onto : ∀ h : ℝ, 0 < h → ∀ u : E, ∃ x y, A x y ∧ x - h • y = u

namespace MD

variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  {A : E → E → Prop} (H : MD 𝕜 A)

def dt (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
theorem dt_pos (n : ℕ) : 0 < dt n := by unfold dt; positivity
theorem dt_limit : Tendsto dt atTop (𝓝 0) :=
  by unfold dt; simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)

omit [IsScalarTower ℝ 𝕜 E] in
include H in
theorem sub {x y u v : E} (h : A x y) (g : A u v) : A (x-u) (y-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using H.add h (H.smul (-1) g)

omit [IsScalarTower ℝ 𝕜 E] in
include H in
theorem functional {x y v : E} (h : A x y) (g : A x v) : y = v := by
  have he := H.sub h g
  rw [sub_self] at he
  exact sub_eq_zero.mp (H.single he)

include H in
theorem resolvent_bound {x y : E} (h : A x y) {t : ℝ} (ht : 0 ≤ t) :
    ‖x‖^2 ≤ RCLike.re ⟪x, x - t • y⟫_𝕜 := by
  rw [inner_sub_right,map_sub,inner_self_eq_norm_sq,
    RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_real_right,RCLike.smul_re]
  linarith [mul_nonpos_of_nonneg_of_nonpos ht (H.diss h)]

include H in
theorem norm_resolvent {x y : E} (h : A x y) {t : ℝ} (ht : 0 ≤ t) :
    ‖x‖ ≤ ‖x - t • y‖ := by
  have hh := (H.resolvent_bound h ht).trans
    ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  nlinarith [norm_nonneg x, norm_nonneg (x-t • y)]

include H in
theorem unique {x y u v : E} (h : A x y) (g : A u v) {t : ℝ} (ht : 0 ≤ t)
    (he : x-t • y = u-t • v) : x = u := by
  have hn := H.norm_resolvent (H.sub h g) ht
  rw [smul_sub,sub_sub_sub_comm,he,sub_self,norm_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

def pick (n : ℕ) (x : E) : E := (H.onto _ (dt_pos n) x).choose

omit [IsScalarTower ℝ 𝕜 E] in
theorem pick_spec (n : ℕ) (x : E) : ∃ y, A (H.pick n x) y ∧ H.pick n x - dt n • y = x :=
  (H.onto _ (dt_pos n) x).choose_spec

theorem pick_of (n : ℕ) {x y : E} (h : A x y) : H.pick n (x - dt n • y) = x := by
  obtain ⟨v,hv,he⟩ := H.pick_spec n (x - dt n • y)
  exact H.unique hv h (dt_pos n).le he

theorem pick_norm (n : ℕ) (x : E) : ‖H.pick n x‖ ≤ ‖x‖ := by
  obtain ⟨v,hv,he⟩ := H.pick_spec n x
  exact (H.norm_resolvent hv (dt_pos n).le).trans_eq (congrArg norm he)

def J (n : ℕ) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := H.pick n
      map_add' := by
        intro x y
        obtain ⟨u,hu,eu⟩ := H.pick_spec n x
        obtain ⟨v,hv,ev⟩ := H.pick_spec n y
        have he := H.pick_of n (H.add hu hv)
        rw [smul_add,add_sub_add_comm,eu,ev] at he
        exact he
      map_smul' := by
        intro a x
        obtain ⟨u,hu,eu⟩ := H.pick_spec n x
        have he := H.pick_of n (H.smul a hu)
        rw [smul_comm (dt n) a,← smul_sub,eu] at he
        exact he }
    1 (fun x => by rw [one_mul]; exact H.pick_norm _ _)

theorem J_norm (n : ℕ) (x : E) : ‖H.J n x‖ ≤ ‖x‖ := H.pick_norm n x

theorem J_bound (n : ℕ) : ‖H.J n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using H.J_norm n x

theorem J_of (n : ℕ) {x y : E} (h : A x y) : H.J n (x - dt n • y) = x := H.pick_of n h

def B (n : ℕ) : E →L[𝕜] E := (dt n)⁻¹ • (H.J n - 1)

theorem B_apply (n : ℕ) (x : E) : H.B n x = (dt n)⁻¹ • (H.J n x - x) := rfl

theorem J_eq (n : ℕ) (x : E) : H.J n x - dt n • H.B n x = x := by
  rw [B_apply,smul_inv_smul₀ (dt_pos n).ne',sub_sub_cancel]

theorem J_graph (n : ℕ) (x : E) : A (H.J n x) (H.B n x) := by
  obtain ⟨y,hy,he⟩ := H.pick_spec n x
  change H.J n x - dt n • y = x at he
  have eq := sub_right_inj.mp ((H.J_eq n x).trans he.symm)
  rw [smul_right_injective E (dt_pos n).ne' eq]
  exact hy

theorem B_of (n : ℕ) {x y : E} (h : A x y) : H.B n x = H.J n y := by
  have e := H.J_of n h
  rw [map_sub,ContinuousLinearMap.map_smul_of_tower] at e
  exact smul_right_injective E (dt_pos n).ne' (sub_right_inj.mp ((H.J_eq n x).trans e.symm))

theorem J_maps (n : ℕ) {x y : E} (h : A x y) : A (H.J n x) (H.J n y) := by
  rw [← H.B_of n h]; exact H.J_graph _ _

theorem J_comm (m n : ℕ) : Commute (H.J m) (H.J n) := by
  ext x
  have e := H.J_of m (H.J_maps n (H.J_graph m x))
  rw [← ContinuousLinearMap.map_smul_of_tower,← map_sub,H.J_eq] at e
  exact e

end MD
end Kdv.Proof
