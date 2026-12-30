module

public import KdvSolution.Proof.ModalShadow

/-!
# Modal limits and the norm limit from a single-plane asymptotic
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {u : ℝ → State N} {v : ℝ → Z N} {a : Pair} {x y : ℝ}

theorem transfer_limit {ι : Type} {l : Filter ι} {f g : ι → ℝ}
    (h : Tendsto (fun i => f i - g i) l (𝓝 0)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto f l (𝓝 x) := by
  simpa only [sub_add_cancel,zero_add] using h.add hg

theorem transfer_back {ι : Type} {l : Filter ι} {f g : ι → ℝ}
    (h : Tendsto (fun i => f i - g i) l (𝓝 0)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto g l (𝓝 x) := by
  simpa only [sub_sub_cancel,sub_zero] using hf.sub h

theorem Shadow.limits (h : Shadow u v) (ha : a ∈ positive N) (hp : ∀ t, OnPlane a (v t))
    (hx : Tendsto (fun t => X (v t)) atTop (𝓝 x))
    (hy : Tendsto (fun t => Y (v t) a) atTop (𝓝 y)) : ModalLimit u a x y := by
  refine ⟨transfer_limit h.stationary hx,transfer_limit (h.plane ha) hy,
    fun i hi hn => transfer_limit (h.plane hi) ?_,transfer_limit h.norm ?_⟩
  · apply tendsto_const_nhds.congr
    intro t
    simp [Y,hp t i hi hn]
  apply (hx.add hy).sqrt.congr
  intro t
  rw [← plane_energy ha (hp t),Real.sqrt_sq (norm_nonneg _)]

theorem Shadow.constant (h : Critical N) {z : Z N} {s : ℝ}
    (hr : Rotating (spinGen h s) z u) : Shadow u (fun _ => z) := by
  obtain ⟨θ,hθ⟩ := hr.1
  refine ⟨h,⟨‖z‖, fun _ => le_rfl⟩,⟨fun t => θ t + s * Real.log t,?_⟩⟩
  apply hθ.congr
  intro t
  change Real.sqrt t • u t - (R (θ t) (Variation.expOp (spinGen h s) (Real.log t) z) : State N) = _
  rw [exp_spin,rotate_add h]

theorem Shadow.level {T : ℝ} {q : NormalForm N} (g : q.Regime T) {u : State N}
    (hu : ‖u‖ ≤ g.ε) : Shadow (q.U u) (fun t => g.vn u ⌊t/T⌋₊) :=
  ⟨q.crit,⟨4*g.upperK,fun _ => g.vn_bounded hu _⟩,⟨g.continuousPhase u,g.terminal_error hu⟩⟩

end Kdv.Proof
