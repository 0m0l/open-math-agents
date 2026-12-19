import Mathlib

/-!
# MathOverflow 240076: Irreducible binary quartic form with prescribed I and J-invariants

Source: https://mathoverflow.net/questions/240076
Credit: @YevhenDiachenko0

For an integral binary quartic form `F = a x^4 + b x^3 y + c x^2 y^2 + d x y^3 + e y^4` put
`I(F) = 12ae - 3bd + c^2` and `J(F) = 72ace + 9bcd - 27ad^2 - 27eb^2 - 2c^3`. The question asks
for examples, at least for an infinite family of pairs `(A, B)`, of an irreducible quartic form
`F` with `I(F) = A` and `J(F) = B`. We state that the set of pairs `(A, B)` of integers realised
by an irreducible form is infinite.

Convention: `F` is irreducible over the integers exactly when `a ≠ 0` and the dehomogenised
polynomial `F(x, 1) = a x^4 + b x^3 + c x^2 + d x + e` is irreducible in `ℤ[x]` (if `a = 0` then
`y` divides `F`; Mathlib's `Irreducible` in `ℤ[x]` also excludes non-unit constant factors, so
this is irreducibility in `ℤ[x, y]`, which is stronger than irreducibility over `ℚ`).
-/

namespace OMA.S_mo_240076

theorem main : Set.Infinite {AB : ℤ × ℤ | ∃ a b c d e : ℤ, a ≠ 0 ∧
    Irreducible (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3
      + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X
      + Polynomial.C e : Polynomial ℤ) ∧
    12 * a * e - 3 * b * d + c ^ 2 = AB.1 ∧
    72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3 = AB.2} := by
  sorry

end OMA.S_mo_240076
