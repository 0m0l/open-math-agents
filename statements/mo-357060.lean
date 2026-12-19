import Mathlib

/-!
# A surjective morphism not dominated by any flat cover (mo-357060)
Source: https://mathoverflow.net/questions/357060

Cornell-Silverman (Arithmetic Geometry, p. 39) say that a surjection `G → Q` is "dominated by a
covering in the fpqc topology: we may suppose it is of the form `X → G → Q` with `X → Q` fpqc".
The asker doubts this holds for an arbitrary surjective morphism of schemes.

Claim proved here: for every field `k`, the closed immersion `Spec k → Spec k[ε]` (`ε² = 0`) is a
surjective morphism of schemes, but there is no family of schemes `X i` with morphisms
`g i : X i ⟶ Spec k` such that all composites `X i ⟶ Spec k ⟶ Spec k[ε]` are flat and jointly
surjective. In particular no fpqc covering of `Spec k[ε]` factors through `Spec k`, so the
quoted sentence cannot hold for arbitrary surjections (it needs flatness of `G → Q`).
-/

namespace OMA.S_mo_357060

open AlgebraicGeometry CategoryTheory

theorem main : ∀ (k : Type) [Field k],
    ∃ f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (DualNumber k)),
      Surjective f ∧
      ∀ (ι : Type) (X : ι → Scheme.{0}) (g : ∀ i, X i ⟶ Spec (CommRingCat.of k)),
        (∀ i, Flat (g i ≫ f)) →
        ¬ (∀ z : Spec (CommRingCat.of (DualNumber k)), ∃ i, ∃ x : X i, (g i ≫ f).base x = z) := by
  sorry

end OMA.S_mo_357060
