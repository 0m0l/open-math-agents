import Mathlib

/-!
# Pushout of schemes along submersions

Source: https://mathoverflow.net/questions/377400
Credit: @bufoproover

Let `X` be a scheme of finite type over a field `k`, and let `f : X ⟶ B` and
`g : X ⟶ C` be smooth surjective morphisms with connected fibres. Does the span
`B ← X → C` have a pushout?

Finite type means that the structure morphism `X ⟶ Spec k` is locally of finite
type and quasi-compact. Surjectivity is on underlying points. For every point of
each target, the underlying space of the scheme-theoretic fibre over its residue
field is required to be connected; geometric connectedness is not required.

Only `X` is given a structure morphism to `Spec k`. The pushout is taken in the
category of schemes, not in a category over `k`. It is a scheme `P` with maps
from `B` and `C` that agree after composition with `f` and `g`, such that every
compatible pair of maps from `B` and `C` to any scheme factors uniquely through `P`.
-/

namespace OMA.S_mo_377400

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (k : Type*) [Field k] (X B C : Scheme)
      (p : X ⟶ Spec (CommRingCat.of k)) (f : X ⟶ B) (g : X ⟶ C),
      LocallyOfFiniteType p → QuasiCompact p →
      Smooth f → Smooth g →
      AlgebraicGeometry.Surjective f → AlgebraicGeometry.Surjective g →
      (∀ b : B, ConnectedSpace ↥(f.fiber b)) →
      (∀ c : C, ConnectedSpace ↥(g.fiber c)) →
      HasPushout f g := by
  sorry

end OMA.S_mo_377400
