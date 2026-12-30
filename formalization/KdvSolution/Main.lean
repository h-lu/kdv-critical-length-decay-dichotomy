module

public import KdvSpec
public import KdvSolution.Proof.FastDichotomy
public import KdvSolution.Phases

/-!
# Exact small-data dichotomy and analytic fast graph
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Theorem 1.1 at a specified critical length under precisely the double test. -/
theorem fixed_length (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    Dichotomy N := by
  obtain ⟨q⟩ := Proof.normal_exists hN
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime test hT
  obtain ⟨d⟩ := g.tracking
  exact ⟨Proof.dim_eq N,q.U,Proof.evolves q.length,_,_,_,_,_,d.bounds⟩

/-- Theorem 1.1 for all critical lengths. The complex Schanuel premise is external. -/
theorem all_critical (schanuel : ComplexSchanuel) :
    ∀ N : ℕ, Critical N → Dichotomy N := by
  exact fun N hN => fixed_length N hN (all_doubles schanuel N hN).1

end Kdv
