import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Homeomorph.Defs

/-!
# Morphisms of principal G-bundles are isomorphisms

Source: https://mathoverflow.net/questions/17179

We formalize the fundamental rigidity fact for principal `G`-bundles cited in
the discussion: any continuous `G`-equivariant map `f : P₁ → P₂` over `B`
between two locally trivial principal `G`-bundles `p₁ : P₁ → B` and
`p₂ : P₂ → B` (for a topological group `G`) is a homeomorphism.
-/

open Set

namespace OMA.S_mo_17179

/-- A locally trivial principal `G`-bundle `p : P → B` for a topological group `G`. -/
def IsPrincipalBundle (G : Type*) [Group G] [TopologicalSpace G]
    {P B : Type*} [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    (p : P → B) : Prop :=
  Continuous p ∧
  (∀ (g : G) (x : P), p (g • x) = p x) ∧
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ φ : (p ⁻¹' U) ≃ₜ U × G,
      (∀ x : p ⁻¹' U, (φ x).1.1 = p x.1) ∧
      (∀ (g : G) (x : p ⁻¹' U) (hx : g • x.1 ∈ p ⁻¹' U),
        φ ⟨g • x.1, hx⟩ = ((φ x).1, g * (φ x).2))

theorem main :
    ∀ (G P₁ P₂ B : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace P₁] [TopologicalSpace P₂] [TopologicalSpace B]
      [MulAction G P₁] [MulAction G P₂]
      (p₁ : P₁ → B) (p₂ : P₂ → B)
      (_ : IsPrincipalBundle G p₁) (_ : IsPrincipalBundle G p₂)
      (f : P₁ → P₂) (_ : Continuous f)
      (_ : ∀ x : P₁, p₂ (f x) = p₁ x)
      (_ : ∀ (g : G) (x : P₁), f (g • x) = g • f x),
      ∃ e : P₁ ≃ₜ P₂, ∀ x : P₁, e x = f x := by
  sorry

end OMA.S_mo_17179
