import Mathlib

/-!
# A congruence computation for `ℚ₅(ζ₅)` and `(-5)^{1/5}`, from a comment

Source: https://mathoverflow.net/questions/265687 (no answers), the third comment on the question,
which works out an example for the tilt of a cyclotomic extension of a perfectoid field: with
`p = 5`, `u = ζ₅ - 1`, `v = (-5)^{-1/5} u`, "`v^5 = u+2u^2+2u^3+u^4 ≡ u+2u^2+2u^3 (mod 5)`,
`(v^2)^5 ≡ u^2+4u^3 (mod 5)`, and `(v^3)^5 ≡ u^3 (mod 5)`. So `(v-2v^2+6v^3)^5 ≡ u (mod 5)`."

Conventions. Part 1 checks the identity `v⁵ = u + 2u² + 2u³ + u⁴` for complex numbers with
`ζ⁵ = 1`, `u = ζ - 1` and `v⁵ = u⁵ / (-5)` (which is what `v = (-5)^{-1/5} u` gives for any
choice of the fifth root). Part 2 states the congruences modulo `5` in any commutative ring `R`
containing elements `u, v` with `Φ₅(u + 1) = u⁴ + 5u³ + 10u² + 10u + 5 = 0` and
`v⁵ = u + 2u² + 2u³ + u⁴` (for instance the ring of integers of `ℚ₅(ζ₅, (-5)^{1/5})`), where
`a ≡ b (mod 5)` means `a - b = 5 r` for some `r ∈ R`.

Credit: @yhay81

Not stated: the question itself (a description of the tilt `L^♭` and the minimal polynomial of a
generator over `K^♭`).
-/

namespace OMA.S_mo_265687

/-- `a ≡ b (mod 5)` in a commutative ring. -/
def Cong5 {R : Type*} [CommRing R] (a b : R) : Prop := ∃ r : R, a - b = 5 * r

theorem main :
    (∀ ζ v : ℂ, ζ ^ 5 = 1 → v ^ 5 = (ζ - 1) ^ 5 / (-5) →
      v ^ 5 = (ζ - 1) + 2 * (ζ - 1) ^ 2 + 2 * (ζ - 1) ^ 3 + (ζ - 1) ^ 4) ∧
    (∀ (R : Type) [CommRing R] (u v : R),
      u ^ 4 + 5 * u ^ 3 + 10 * u ^ 2 + 10 * u + 5 = 0 →
      v ^ 5 = u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4 →
      Cong5 (v ^ 5) (u + 2 * u ^ 2 + 2 * u ^ 3) ∧
      Cong5 ((v ^ 2) ^ 5) (u ^ 2 + 4 * u ^ 3) ∧
      Cong5 ((v ^ 3) ^ 5) (u ^ 3) ∧
      Cong5 ((v - 2 * v ^ 2 + 6 * v ^ 3) ^ 5) u) := by
  sorry

end OMA.S_mo_265687
