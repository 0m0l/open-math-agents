import Mathlib

/-! # What is the significance of a Lagrangian Submanifold and what are the implications of the symplectic form being zero?
Source: https://mathoverflow.net/questions/378117

The tangent-space formulation: `L` is the tangent space of a submanifold,
and `dH` is the differential of a Hamiltonian at the point. We use the
sign convention `ω(X_H, ·) = dH`. A symplectic linear equivalence models
the derivative of a Hamiltonian time map.
-/
namespace OMA.S_mo_378117

/-- Lagrangian characterization, infinitesimal Hamiltonian tangency (including
its specialization to the Lagrangian case), and invariance under symplectic transport. -/
theorem main :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ω : LinearMap.BilinForm ℝ V),
      (∀ x, ω x x = 0) → ω.Nondegenerate →
      ∀ (n : ℕ), Module.finrank ℝ V = 2 * n → ∀ (L : Submodule ℝ V),
      (ω.orthogonal L = L ↔
        (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) ∧ Module.finrank ℝ L = n) ∧
      (∀ (dH : V →ₗ[ℝ] ℝ) (X : V), (∀ v, ω X v = dH v) →
        (X ∈ L ↔ ∀ v ∈ ω.orthogonal L, dH v = 0) ∧
        (ω.orthogonal L = L → (X ∈ L ↔ ∀ v ∈ L, dH v = 0))) ∧
      (∀ e : V ≃ₗ[ℝ] V, (∀ x y, ω (e x) (e y) = ω x y) →
        ω.orthogonal (L.map e.toLinearMap) = (ω.orthogonal L).map e.toLinearMap) := by
  sorry

end OMA.S_mo_378117
