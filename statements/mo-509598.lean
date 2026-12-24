import Mathlib

open Filter Set Topology ContinuousLinearMap
open scoped RealInnerProductSpace

namespace OMA.S_mo_509598

namespace FormProduct

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The associated operator has graph (j u, f) iff B u = j* f,
i.e. E(u,w) = ⟪f,j w⟫ for every test vector w. -/
def Graph (j : V →L[ℝ] H) (B : V →L[ℝ] V) (x f : H) : Prop :=
  ∃ u : V, j u = x ∧ B u = adjoint j f

/-- Strongly continuous semigroup on nonnegative times.
Its infinitesimal generator, defined by the strong right derivative at
zero, is exactly minus the densely defined associated operator. -/
structure Generates (j : V →L[ℝ] H) (B : V →L[ℝ] V) (T : ℝ → H →L[ℝ] H) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, T (s+t) x = T s (T t x)
  cont : ∀ x, ContinuousOn (fun s => T s x) (Ici 0)
  dense : Dense {x | ∃ f, Graph j B x f}
  generator : ∀ x f, Graph j B x f ↔
    HasDerivWithinAt (fun r => T r x) (-f) (Ici 0) 0

end FormProduct

open FormProduct

/-- V is the form domain with its complete form norm, j its inclusion.
The real bilinear form E(u,v) = ⟪B u,v⟫ has transpose represented by B*. -/
theorem main : ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (j : V →L[ℝ] H) (B : V →L[ℝ] V),
    Function.Injective j → DenseRange j →
    (∀ u, 0 ≤ ⟪B u, u⟫) →
    (∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ⟪B u, u⟫) →
    (∃ K : ℝ, 0 < K ∧ ∀ u v, ⟪B u, v⟫ ≤ K * Real.sqrt ⟪B u, u⟫ * Real.sqrt ⟪B v, v⟫) →
    ∀ T S U : ℝ → H →L[ℝ] H, Generates j B T → Generates j (adjoint B) S →
    Generates j (B + adjoint B) U →
    ∀ t : ℝ, 0 ≤ t → ∀ x : H,
    Tendsto (fun n : ℕ => ((T (t / n) * S (t / n)) ^ n) x) atTop (𝓝 (U t x)) := by sorry

end OMA.S_mo_509598
