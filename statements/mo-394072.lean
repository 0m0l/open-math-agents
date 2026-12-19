import Mathlib

/-!
# Does a field extension define an effective descent morphism for locally ringed spaces?

Source: https://mathoverflow.net/questions/394072
Credit: @bufoproover

Let K'/K be an arbitrary field extension, represented by a K-algebra structure
on the field K'. The fields and locally ringed spaces are taken in a common
arbitrary universe. Set X = Spec K and X' = Spec K', and let f : X' ⟶ X be the
map induced by the field extension. All fibre products are taken in the
category of locally ringed spaces.

A descent datum on q : Y' ⟶ X' is an isomorphism
θ : Y' ×_X X' ≅ X' ×_X Y' over X' ×_X X'. The maps to X' ×_X X' apply q
to the Y' factor and leave the other factor unchanged. On the triple fibre
product X' ×_X X' ×_X X', let θ₁₂, θ₂₃, and θ₁₃ be the pullbacks along
the projections to the indicated ordered pairs of factors, numbered from
left to right starting at 1. The cocycle condition is θ₂₃ ∘ θ₁₂ = θ₁₃,
using the canonical identifications. Morphisms of descent data are
morphisms over X' that intertwine the descent isomorphisms.

The conjecture is that base change along f, equipped with its canonical
descent datum, is an equivalence from the category of locally ringed spaces
over X to the category of locally ringed spaces over X' with descent datum.

The formal statement includes the existence of pullbacks along f and
encodes descent data as algebras for the monad of the adjunction between
postcomposition with f and pullback along f. In generalized-point notation,
an algebra action a : Y' ×_X X' ⟶ Y' over the second factor corresponds to
θ(y, b) = (q(y), a(y, b)). The unit law gives the identity on the diagonal,
and the multiplication law gives the cocycle. The diagonal identity follows
from the cocycle for an isomorphism; conversely, the algebra laws make
transport in opposite directions mutually inverse. Algebra morphisms are
exactly the morphisms that commute with transport. The comparison functor
equips each base change with its canonical datum.
-/

namespace OMA.S_mo_394072

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

abbrev FieldExtensionEffectiveDescent.{u} : Prop :=
  ∀ (K K' : Type u) [Field K] [Field K'] [Algebra K K'],
    let f := Spec.toLocallyRingedSpace.map (CommRingCat.ofHom (algebraMap K K')).op
    ∃ h : HasPullbacksAlong f,
      letI : HasPullbacksAlong f := h
      (CategoryTheory.Monad.comparison (Over.mapPullbackAdj f)).IsEquivalence

theorem main : FieldExtensionEffectiveDescent := by
  sorry

end OMA.S_mo_394072
