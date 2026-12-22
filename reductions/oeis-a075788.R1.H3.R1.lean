import OMAReductions.R_oeis_a075788_R1

-- Reduction oeis-a075788.R1.H3.R1 of step oeis-a075788.R1.H3
-- Credit: @zepedroc

/-!
# A075788, H3: ten Mordell equations, split into nine solved ones and `k = 82`

The step asks that `y^3 + k` is never the square of a natural number for
`k ∈ {14, 34, 42, 50, 58, 70, 78, 82, 86, 90}` (Gebel, Pethő and Zimmer list all integral points
of `Y^2 = X^3 + k` for `|k| ≤ 10^4`; for these `k` none has `X ≥ 0`).

* `H1`: the nine values other than `82`. Each has an elementary proof, held as the step
  `oeis-a075788.R1.H3.R1.H1`: `x` and `y` are odd and `y` is fixed modulo `8`; for
  `14, 58, 70` a Jacobi-symbol obstruction on a prime divisor of `y + 2` or `y + 4`; for
  `34, 42, 78, 86, 90` the same obstruction on the quadratic factor of `y^3 + b^3` (with
  `x^2 + a^2 = y^3 + b^3`, resp. `(2y)^3 - 1` and `y^3 - 64`, and for `90` one of three factors by
  the residue of `y` modulo `7`); for `50` a cube descent in `ℤ[√2]` (`x^2 - 50 = y^3`), where the
  only cube solution is `y = -1` and the unit cases die modulo `5`.
* `H2`: the last value, `k = 82`. Over the integers it has the point `(X, Y) = (-1, ±9)`, so no
  congruence argument alone can exclude it; `x^2 - 82 = y^3` lives in `ℤ[√82]`, whose class number
  is `4`.
-/

namespace OMA.R_oeis_a075788_R1_H3_R1

open OMA.S_oeis_a075788

/-- The nine Mordell equations other than `k = 82` have no solution in natural numbers. -/
def H1 : Prop :=
  ∀ k ∈ ({14, 34, 42, 50, 58, 70, 78, 86, 90} : Finset ℕ), ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + k

/-- `y^3 + 82` is never the square of a natural number. -/
def H2 : Prop :=
  ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 82

theorem main : H1 → H2 → OMA.R_oeis_a075788_R1.H3 := by
  intro h1 h2 n hn h6 h62 h66 x y
  simp only [zeroIndices, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h6 rfl).elim
  · exact h1 14 (by decide) x y
  · exact h1 34 (by decide) x y
  · exact h1 42 (by decide) x y
  · exact h1 50 (by decide) x y
  · exact h1 58 (by decide) x y
  · exact (h62 rfl).elim
  · exact (h66 rfl).elim
  · exact h1 70 (by decide) x y
  · exact h1 78 (by decide) x y
  · exact h2 x y
  · exact h1 86 (by decide) x y
  · exact h1 90 (by decide) x y

end OMA.R_oeis_a075788_R1_H3_R1
