import Mathlib

/-!
# Is the fiber product of two connected complex varieties over a connected base connected?

Source: https://mathoverflow.net/questions/365938

If `X, Y, Z` are connected varieties over `ℂ`, with morphisms `X → Z`, `Y → Z`, is it true that
the fiber product `X ×_Z Y` is connected?

`main` states that the answer is no: it is not the case that for all connected complex
varieties `X, Y, Z` and all morphisms of complex varieties `f : X → Z`, `g : Y → Z`, the fiber
product `X ×_Z Y` is connected. A disproof of `main` would show that the answer is yes.

Formalization notes:
* A complex variety is a scheme `X` with a structure morphism `sX : X ⟶ Spec ℂ` that is of finite
  type (`LocallyOfFiniteType` and `QuasiCompact`) and separated, with `X` integral. Integrality is
  the strictest common convention (Hartshorne); a counterexample among integral varieties is
  also a counterexample under the weaker convention of reduced varieties, so `main` holds under
  either reading.
* Connectedness of a scheme is `ConnectedSpace` of its underlying (Zariski) topological space;
  for complex varieties this agrees with connectedness in the analytic topology. Note that
  `ConnectedSpace` requires nonemptiness.
* Morphisms of varieties are morphisms of schemes compatible with the structure morphisms to
  `Spec ℂ`; the fiber product is the categorical pullback in schemes.
-/

namespace OMA.S_mo_365938

open AlgebraicGeometry CategoryTheory Limits

theorem main : ¬ ∀ (X Y Z : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sY : Y ⟶ Spec (CommRingCat.of ℂ)) (sZ : Z ⟶ Spec (CommRingCat.of ℂ)),
    LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX → IsIntegral X →
    ConnectedSpace X →
    LocallyOfFiniteType sY → QuasiCompact sY → IsSeparated sY → IsIntegral Y →
    ConnectedSpace Y →
    LocallyOfFiniteType sZ → QuasiCompact sZ → IsSeparated sZ → IsIntegral Z →
    ConnectedSpace Z →
    ∀ (f : X ⟶ Z) (g : Y ⟶ Z), f ≫ sZ = sX → g ≫ sZ = sY → ConnectedSpace (pullback (C := Scheme) f g) := by
  sorry

end OMA.S_mo_365938
