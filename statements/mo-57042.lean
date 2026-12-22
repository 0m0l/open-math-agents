import Mathlib

/-! Does Branching in the Weight Diagram affect an embedding?
https://mathoverflow.net/questions/57042
We use only the covering property of Spin(15) over SO(15) and connectedness of G₂.
The common orthogonal restriction (adjoint plus a trivial line in the question)
is expressed by an orthogonal change of basis between the two vector actions. -/
namespace OMA.S_mo_57042
abbrev SO := ↥(Matrix.specialOrthogonalGroup (Fin 15) ℝ)
abbrev M := Matrix (Fin 15) (Fin 15) ℝ

theorem main : ∀ (G S : Type) [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    (p : S →* SO), IsCoveringMap p → Function.Surjective p →
    ∀ (a b : G →* S), Function.Injective a → Function.Injective b →
    Continuous a → Continuous b →
    (∃ Q : M, Q ∈ Matrix.orthogonalGroup (Fin 15) ℝ ∧
      ∀ g, Q * (p (a g) : M) = (p (b g) : M) * Q) →
    ∃ s : S, ∀ g, s * a g * s⁻¹ = b g := by sorry
end OMA.S_mo_57042
