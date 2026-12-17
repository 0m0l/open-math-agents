import Mathlib
/-! # Are nearby crossed homomorphisms from compact Lie groups crossed-conjugate?
https://mathoverflow.net/questions/403295

Section formulation, deduced from the ordinary local conjugacy theorem for the total group.
The kernel of the projection of a semidirect product consists of the vertical conjugators.
-/
namespace OMA.S_mo_403295
open Filter Topology

theorem main : ∀ {G E : Type*} [Group G] [Group E] [TopologicalSpace G]
    [TopologicalSpace E] [CompactSpace G] [IsTopologicalGroup G] [IsTopologicalGroup E]
    (p : E →ₜ* G),
    (∀ f : G →ₜ* E, ∀ᶠ h in 𝓝 f, ∃ a : E, ∀ x, h x = a⁻¹ * f x * a) →
    ∀ f : G →ₜ* E, (∀ x, p (f x) = x) → ∀ᶠ h in 𝓝 f,
      (∀ x, p (h x) = x) → ∃ b : E, p b = 1 ∧ ∀ x, h x = b⁻¹ * f x * b := by sorry
end OMA.S_mo_403295
