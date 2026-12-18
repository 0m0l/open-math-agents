import Mathlib

/-!
# The expansion of Schubert's bitangent count as printed in the question

Source: https://mathoverflow.net/questions/284929, question body. The question quotes Schubert's
bound on the number of bitangents of a plane algebraic curve of degree `d` as
`(1/2) d (d-2) (d-3) (d+2) = (1/2) d⁴ - d³ - (9/2) d² + 9 d`
and adds that this number of real bitangents is attained by a quartic (Trott's quartic, with
28 bitangents). The displayed equality of the product with the expanded polynomial is the claim
stated here, for every natural number `d ≥ 2`, with all quantities computed in `ℚ` (so the
factors `d - 2` and `d - 3` are not truncated).

Credit: @yhay81

Not stated here: the bitangent bound itself, its attainment by Trott's quartic, and the
question (a better bound for connected, embedded, cusp-free open curves). The expanded
polynomial equals `(1/2) d (d-2) (d-3) (d+3)`, the classical count, which gives 28 for `d = 4`.
-/

namespace OMA.S_mo_284929

/-- The equality displayed in the question holds for every degree `d ≥ 2`. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      (1 / 2 : ℚ) * d * (d - 2) * (d - 3) * (d + 2) =
        (1 / 2 : ℚ) * d ^ 4 - d ^ 3 - (9 / 2 : ℚ) * d ^ 2 + 9 * d := by
  sorry

end OMA.S_mo_284929
