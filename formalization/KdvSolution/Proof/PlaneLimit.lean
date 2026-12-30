module

public import KdvSolution.Proof.EulerEnergy
public import KdvSolution.Proof.AttainPlanes

/-!
# Limit of the total and oscillatory energies in the one-plane case
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

open ScalarAsymptotic
variable {N : ℕ} {a : Pair} {v : ℕ → Z N} {q : NormalForm N} {C B H x y : ℝ}

def planeDrift (b δ x u : ℝ) := (u-x) * (1-b*x-δ*(u-x))

theorem two_roots {δ : ℝ} (b x : ℝ) (hd : 0 < δ) :
    {u | planeDrift b δ x u = 0}.Finite := by
  refine ((Set.finite_singleton (x+(1-b*x)/δ)).insert x).subset ?_
  intro u hu
  rcases mul_eq_zero.mp hu with hz|hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · right
    rw [mem_singleton_iff,add_comm,← sub_eq_iff_eq_add,eq_div_iff hd.ne']
    linarith

theorem plane_follows (ha : Kdv.positive N = {a}) (hx : x = 0 ∨ x = 9)
    (p : LogMesh.EulerData v (F q.m) C B H) (hX : Tendsto (fun n => X (v n)) atTop (𝓝 x)) :
    Follows (fun n => ‖v n‖^2) (planeDrift (b N a) (δ N a) x) := by
  intro l hl t ht
  have hc := hX.mono_left hl
  have hy : Tendsto (fun n => Y (v n) a) l (𝓝 (t-x)) := by
    apply (ht.sub hc).congr
    intro n
    rw [plane_energy (only_mode ha) (only_support ha _),add_sub_cancel_left]
  apply transfer_limit (p.drift_error.mono_left hl)
  have he := (ht.sub (((hc.pow 2).div_const 9).add
    (((hc.const_mul (b N a)).mul hy)))).add
    (((hy.pow 2).const_mul (δ N a)).neg)
  have h1 : t - (x^2/9+b N a*x*(t-x)) + -(δ N a*(t-x)^2) =
      planeDrift (b N a) (δ N a) x t := by
    rcases hx with rfl | rfl <;> unfold planeDrift <;> ring
  rw [← h1]
  apply he.congr
  intro n
  rw [q.F_radial,q.D_plane (only_mode ha) (only_support ha _)]
  ring

theorem plane_limit (ha : Kdv.positive N = {a}) (hd : 0 < δ N a)
    (hx : x = 0 ∨ x = 9) (p : LogMesh.EulerData v (F q.m) C B H)
    (hX : Tendsto (fun n => X (v n)) atTop (𝓝 x)) :
    ∃ y ≥ 0, Tendsto (fun n => Y (v n) a) atTop (𝓝 y) ∧
      y * (1-b N a*x-δ N a*y) = 0 := by
  obtain ⟨t,ht,he⟩ := limit_root (fun n => sq_nonneg ‖v n‖)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (p.nodes n) 2)
    (plane_follows ha hx p hX) p.energy_jump (two_roots _ _ hd)
  have hy : Tendsto (fun n => Y (v n) a) atTop (𝓝 (t-x)) := by
    apply (ht.sub hX).congr
    intro n
    rw [plane_energy (only_mode ha) (only_support ha _),add_sub_cancel_left]
  refine ⟨t-x,ge_of_tendsto hy (.of_forall fun n => ?_),hy,he⟩
  have := q.length
  unfold Y
  positivity

end Kdv.Proof
