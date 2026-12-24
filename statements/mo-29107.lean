import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Colimit of an étale diagram of schemes

Source: https://mathoverflow.net/questions/29107

Let `Scheme` be the category of schemes. The question asks whether every small diagram of schemes
in which every morphism is étale has a colimit in `Scheme`, and more generally whether, for every
scheme `X`, the category `X.Etale` of étale schemes over `X` is cocomplete.
-/

namespace OMA.S_mo_29107

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main :
    (∀ (J : Type u) [SmallCategory J] (F : J ⥤ Scheme.{u}),
      (∀ {i j : J} (f : i ⟶ j), Etale (F.map f)) → HasColimit F) ∨
    (∀ X : Scheme.{u}, HasColimits X.Etale) := by
  sorry

end OMA.S_mo_29107
