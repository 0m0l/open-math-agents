import Mathlib
/-! # Coordinates on quotient manifold SO(3)/Γ
https://mathoverflow.net/questions/415321 -/
namespace OMA.S_mo_415321
/-- Transport of any given local coordinates along the discrete-subgroup quotient, applicable to the rotation group. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
    (c : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin 3))) (a : G), a ∈ c.source →
    ∃ d : OpenPartialHomeomorph (G ⧸ Γ) (EuclideanSpace ℝ (Fin 3)),
      ∃ U : Set G, IsOpen U ∧ a ∈ U ∧ U ⊆ c.source ∧
        d.source = (QuotientGroup.mk : G → G ⧸ Γ) '' U ∧ d.target = c '' U ∧
        ∀ x ∈ U, d (QuotientGroup.mk x) = c x := by sorry
end OMA.S_mo_415321
