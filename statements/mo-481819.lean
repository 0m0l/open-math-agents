import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The Galois group of `x⁴ − a` is not always `D₄`

Source: https://mathoverflow.net/questions/481819, the asker's comment on the question:
"The Galois group of `x^4-a` is `D_4`", made for an integer `a` while discussing a quartic
analogue of the question's cubic-reciprocity construction.

Conventions: `a` ranges over the integers, the polynomial is `X ^ 4 − C a` over `ℚ`, its Galois
group is Mathlib's `Polynomial.Gal`, and `D₄` (order 8) is `DihedralGroup 4`.

Stated here: the comment's claim taken literally: for every integer `a`, the Galois group of
`x⁴ − a` over `ℚ` is isomorphic to `D₄`. It is false: for `a = 1` the polynomial `x⁴ − 1` has
Galois group `(ℤ/4)ˣ` of order 2.

Credit: @yhay81

Not stated here: the generic case (for instance `a` not a square and not of the form `−4b⁴`,
where the group is indeed `D₄`), which the comment presumably intends, and the question's main
ask (modularity of the counts `a_p` for higher-degree analogues).
-/

namespace OMA.S_mo_481819

theorem main : ∀ a : ℤ,
    Nonempty ((Polynomial.X ^ 4 - Polynomial.C (a : ℚ)).Gal ≃* DihedralGroup 4) := by
  sorry

end OMA.S_mo_481819
