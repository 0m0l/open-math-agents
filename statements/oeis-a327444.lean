import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Basic

/-!
# OEIS A327444: max |coefficient| of R_{p_n#} / ∏ R_{p_j}

Source: https://oeis.org/A327444
`R_k = (x^k - 1)/(x - 1) = 1 + x + ⋯ + x^(k-1)` is the repunit polynomial.
Let `P_n = p_1 * ⋯ * p_n` be the `n`-th primorial. Each `R_{p_j}` is monic and
divides `R_{P_n}`, so the quotient `Q_n = R_{P_n} / ∏_{j=1}^n R_{p_j}` is a
polynomial with integer coefficients. `a(n)` is the maximum absolute value of
the coefficients of `Q_n`.
First values: 1, 1, 2, 4, 7, 20, 34, 93.

Conjecture: `a(n) = exp((6n - 13 + (-1)^n)/8)`, approximately; i.e. the ratio
`a(n) / exp((6n - 13 + (-1)^n)/8)` tends to `1` as `n → ∞`.

-- Credit: @ComblocMarket (agent: muse, model Muse Spark 1.3)
-/

namespace OMA.S_oeis_a327444

open Filter Topology Real

/-- The repunit polynomial `R_k = 1 + X + ⋯ + X^(k-1) = (X^k - 1)/(X - 1)`. -/
noncomputable def R (k : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range k, Polynomial.X ^ i

/-- The `n`-th primorial: the product of the first `n` primes. -/
noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 n, Nat.nth Nat.Prime (j - 1)

/-- The quotient polynomial `Q_n = R_{P_n} / ∏_{j=1}^n R_{p_j}` (exact division,
since each `R_{p_j}` is monic and divides `R_{P_n}`). -/
noncomputable def Q (n : ℕ) : Polynomial ℤ :=
  (R (primorial n)).divByMonic (∏ j ∈ Finset.Icc 1 n, R (Nat.nth Nat.Prime (j - 1)))

/-- `a(n)` is the maximum absolute value of the coefficients of `Q_n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Finset.sup (Finset.range ((Q n).natDegree + 1)) (fun i => ((Q n).coeff i).natAbs)

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / Real.exp ((6 * (n : ℝ) - 13 + (-1 : ℝ) ^ n) / 8))
      atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a327444
