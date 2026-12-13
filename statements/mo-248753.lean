import Mathlib

/-!
# Verdier Quotient as a Quotient Category

Source: https://mathoverflow.net/questions/248753
Credit: @kent234535

Let $C$ be a triangulated subcategory of a triangulated category $D$, and let
$Q : D \to D/C$ be the Verdier quotient. Is the Verdier quotient category $D/C$
actually a quotient category of $D$ (in the sense of a quotient by a congruence
relation on morphisms)?

Formalization notes:
* A triangulated subcategory of a small triangulated category `D` is modeled by an
  `ObjectProperty D` satisfying `P.IsTriangulated`, and its Verdier quotient $D/C$
  is the localization `P.trW.Localization` with respect to the multiplicative system
  `P.trW` of morphisms whose cone belongs to `P`.
* A quotient category of `D` in the sense of a congruence relation on morphisms is
  `CategoryTheory.Quotient r` for a `HomRel D`.
* We state the positive claim universally: for every small triangulated category `D`
  and every triangulated subcategory `P : ObjectProperty D`, there exists a congruence
  `r : HomRel D` such that `CategoryTheory.Quotient r` is equivalent to
  `P.trW.Localization`. (We disprove this in the proof file.)
-/

namespace OMA.S_mo_248753

open CategoryTheory

theorem main :
    ∀ (D : Type) [SmallCategory D] [Preadditive D] [Limits.HasZeroObject D]
      [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
      [IsTriangulated D] (P : ObjectProperty D) [P.IsTriangulated],
      ∃ (r : HomRel D), Nonempty (CategoryTheory.Quotient r ≌ P.trW.Localization) := by
  sorry

end OMA.S_mo_248753
