import Mathlib

/-!
# Does a binary self-dual [72,36,16] code exist?

Source: https://arxiv.org/abs/2612.10610
Credit: @isturiz

Problem (Sloane 1973, as stated on the problem page). Is there a linear code `C ⊆ F₂⁷²` of
dimension `36` that equals its own dual (every two codewords have even dot product and
`dim = 36`) and whose nonzero codewords all have Hamming weight at least `16`? Such a code would
be doubly even and extremal.

`main` asserts that such a code exists; a proof of its negation (no such code) answers the
question as well.

Conventions.
* `F₂⁷²` is `Fin 72 → ZMod 2`, a linear code is a `Submodule (ZMod 2) (Fin 72 → ZMod 2)`, and its
  dimension is `Module.finrank`.
* The dot product is Mathlib's `dotProduct` (`∑ i, x i * y i` in `ZMod 2`), so "even dot product"
  means `dotProduct x y = 0`. Self-duality is stated as on the problem page: `C` is
  self-orthogonal and has dimension `36 = 72 / 2`; since the dot product is nondegenerate this is
  the same as `C` being equal to its dual code.
* The Hamming weight of `x` is Mathlib's `hammingNorm x`, the number of nonzero coordinates.
-/

namespace OMA.S_type_ii_code_72

/-- There is a self-dual binary linear code of length `72` (dimension `36`, any two codewords
orthogonal) all of whose nonzero codewords have Hamming weight at least `16`. -/
theorem main :
    ∃ C : Submodule (ZMod 2) (Fin 72 → ZMod 2),
      Module.finrank (ZMod 2) C = 36 ∧
        (∀ x ∈ C, ∀ y ∈ C, dotProduct x y = 0) ∧
          ∀ x ∈ C, x ≠ 0 → 16 ≤ hammingNorm x := by
  sorry

end OMA.S_type_ii_code_72
