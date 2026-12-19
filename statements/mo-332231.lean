import Mathlib

/-!
# Topological manifolds determined by their open-cover site and sheaf topos

Source: https://mathoverflow.net/questions/332231

Let `M₁` and `M₂` be two closed connected topological manifolds. For any topological space `X`,
the small site of open coverings of `X` has underlying category `TopologicalSpace.Opens X` and
Grothendieck topology `Opens.grothendieckTopology X`, and its topos of sheaves of sets is
`CategoryTheory.Sheaf (Opens.grothendieckTopology X) Type`.

An equivalence of sites or an equivalence of the resulting sheaf topoi between two Hausdorff
(and hence T₁) topological manifolds determines each space up to homeomorphism `M₁ ≃ₜ M₂`
(and conversely, every homeomorphism induces both a site equivalence and a topos equivalence).
-/

namespace OMA.S_mo_332231

/-- An equivalence of the small open-covering sites of two topological spaces `X` and `Y` is an
equivalence of categories between their lattices of open subsets whose functor and quasi-inverse
are continuous with respect to `Opens.grothendieckTopology`. -/
structure SiteEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  equiv : TopologicalSpace.Opens X ≌ TopologicalSpace.Opens Y
  functor_continuous : equiv.functor.IsContinuous
    (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y)
  inverse_continuous : equiv.inverse.IsContinuous
    (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)

/-- The Grothendieck topos of sheaves of types on the small open-covering site of `X`. -/
abbrev Topos (X : Type) [TopologicalSpace X] :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) Type

/-- For two closed connected topological manifolds `M₁` and `M₂`, equivalence of their open-cover
sites and equivalence of their sheaf topoi are each equivalent to existence of a homeomorphism
`M₁ ≃ₜ M₂`. -/
theorem main :
    ∀ (M₁ M₂ : Type) (d₁ d₂ : ℕ)
      [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
      [SecondCountableTopology M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
      [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ConnectedSpace M₂]
      [SecondCountableTopology M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂],
      (Nonempty (SiteEquiv M₁ M₂) ↔ Nonempty (M₁ ≃ₜ M₂)) ∧
      (Nonempty (Topos M₁ ≌ Topos M₂) ↔ Nonempty (M₁ ≃ₜ M₂)) := by
  sorry

end OMA.S_mo_332231
