import OMAStatements.S_oeis_a381365
import Mathlib

/-!
OEIS A381365: a(n) ≡ 6 (mod 9) for n ≥ 1.

With `E = (1 + 2x)(1 + 2A)` and `S` the bilateral sum, the equation `E = 3 + 3 E S` gives
`E = 3 + 9 (S + E S^2)`. Comparing coefficients of `x^(n+1)`: `2 a(n+1) + 2 [n = 0] + 4 a(n) ≡ 0
(mod 9)`, and induction from `a(0) = 1` gives `a(n) ≡ 6` for all `n ≥ 1`.
-/

open PowerSeries OMA.S_oeis_a381365

theorem OMA.solution : type_of% @OMA.S_oeis_a381365.main := by
  intro A ⟨h0, h⟩ n hn
  generalize bilateralSum A = S at h
  induction' n with n ih
  · omega
  have := congrArg (coeff (n + 1)) (show 2 • A + 2 • X + 4 • (X * A) =
    2 • 1 + 9 • (S + (1 + 2 * X) * (1 + 2 * A) * S ^ 2) by linear_combination (1 + 3 * S) * h)
  simp only [map_add, map_nsmul] at this
  cases n <;> simp_all [coeff_X, Int.ModEq] <;> omega
