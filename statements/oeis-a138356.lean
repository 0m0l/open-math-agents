import Mathlib

/-!
# A138356: the binomial formula reproduces the listed moments

Source: https://oeis.org/A138356
Credit: @yhay81

`a(n)` is the `n`-th moment of the `t²` coefficient of `det(tI - A)` for a random matrix `A`
in `USp(4)`. The entry lists the formula
`a(n) = ∑_{i=0}^{n} C(n, i) 2^(n-i) (c(i) c(i+2) - c(i+1)²)`,
where `c = A126120` is the aerated Catalan sequence: `c(2m) = Catalan(m)` and `c(2m+1) = 0`
(the entry's example: `a(3) = 8 - 12 + 12 - 4 = 4`). Its data begin
`1, 1, 2, 4, 10, 27, 82, 268, 940, 3476, 13448, 53968, 223412, 949535, 4128594`.

Stated here: for `n = 0, …, 14` the formula, evaluated in `ℤ`, gives the listed term.

Not stated here: the random-matrix definition of `a(n)`, the integral formula, the
hypergeometric formulas and the generating function, i.e. that the formula agrees with the
moments.
-/

namespace OMA.S_oeis_a138356

/-- `A126120`: the aerated Catalan numbers, `c(2m) = Catalan(m)`, `c(2m+1) = 0`. -/
def c (i : ℕ) : ℤ := if i % 2 = 0 then (catalan (i / 2) : ℤ) else 0

/-- The listed terms `a(0), …, a(14)`. -/
def aData : Fin 15 → ℤ :=
  ![1, 1, 2, 4, 10, 27, 82, 268, 940, 3476, 13448, 53968, 223412, 949535, 4128594]

theorem main :
    ∀ n : Fin 15, ∑ i ∈ Finset.range (n.val + 1),
        ((n.val.choose i : ℕ) : ℤ) * 2 ^ (n.val - i) * (c i * c (i + 2) - c (i + 1) ^ 2) =
      aData n := by
  sorry

end OMA.S_oeis_a138356
