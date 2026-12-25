import Mathlib

/-!
Source: https://mathoverflow.net/questions/193575
Credit: @Kay0k1

Rigidity for periodic perturbations of homeomorphisms on a topological additive group, including the three-torus. A continuous real-vector-valued displacement projected by a continuous homomorphism gives an explicit homotopy. No classification of manifolds or general lifting theorem.
-/

namespace OMA.S_mo_193575

theorem main :
  ∀ (X V : Type) [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (π : V →+ X) (u : X → V) (e : X ≃ₜ X),
    Continuous π → Continuous u → ∃ H : ℝ × X → X, Continuous H ∧
    (∀ x, H (0,x) = e x + π (u x)) ∧ ∀ x, H (1,x) = e x := by
  sorry

end OMA.S_mo_193575
