import Mathlib

/-!
# Inclusion of local rings in integral, separated schemes (Hartshorne III.6.8)
Source: https://mathoverflow.net/questions/309673
Let `X` be a noetherian, integral, separated, locally factorial scheme with function field `K`, and
`x y` two points. The local rings `O_x, O_y` are subrings of `K` (via the canonical maps to the
stalk at the generic point). If `y` is not in the closure of `{x}`, then `O_y` is not contained
in `O_x`. (Local factoriality and noetherianity are kept as hypotheses, as in the question.)
-/

namespace OMA.S_mo_309673

open AlgebraicGeometry

theorem main : ∀ (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated] [IsNoetherian X],
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    ∀ x y : X, y ∉ closure ({x} : Set X) →
      ¬ (RingHom.range (algebraMap (X.presheaf.stalk y) X.functionField) ≤
        RingHom.range (algebraMap (X.presheaf.stalk x) X.functionField)) := by
  sorry

end OMA.S_mo_309673
