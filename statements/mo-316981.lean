import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
Sufficient hypothesis for MO 316981: take X → S universally open (for
example flat and locally of finite presentation). Let U be the dense open
of S' away from the exceptional divisor. The strict transform is a closed
subscheme i of X ×[S] S' containing the part over U. No choice of scheme
structure on such a closed subscheme affects the result.

The conclusion works for every Y → X ×[S] S'. For the question, take
Y = Z ×[S] Spec Ω, using a geometric point Spec Ω → S' and the map
Z → X. The pullback of i along this Y is the geometric fibre of the
inverse image of Z in the strict transform, by the fibre-product
description. Preconnectedness includes the empty case.
-/

namespace OMA.S_mo_316981

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem main :
    ∀ (S S' X X' : Scheme.{0}) (f : X ⟶ S) (g : S' ⟶ S)
      [UniversallyOpen f] (U : Set S') (i : X' ⟶ pullback f g)
      [IsClosedImmersion i],
      Dense U →
      (pullback.snd f g) ⁻¹' U ⊆ Set.range i →
      ∀ (Y : Scheme.{0}) (j : Y ⟶ pullback f g),
        IsHomeomorph (pullback.fst j i) ∧
          (PreconnectedSpace ↥(pullback j i : Scheme.{0}) ↔ PreconnectedSpace Y) := by
  sorry

end OMA.S_mo_316981
