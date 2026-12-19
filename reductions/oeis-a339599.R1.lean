import OMAStatements.S_oeis_a339599
import Mathlib

/-!
# Reduction of A339599 (odd quadratically perfect numbers)

A quadratically perfect `k` has `(σ(k) - 2k)^2 = σ(k)`. Put `t = |σ(k) - 2k|`, so `σ(k) = t^2` and
`2k = t^2 ± t`: `k` is a triangular number `t(t ± 1)/2` and `σ(k)/k = 2t/(t ± 1)`. Hence any
quadratically perfect `k` with abundancy `σ(k)/k < 3/2` has `t ≤ 2`, so `k ∈ {1, 3}`.

`H1` is this case: every odd `k` with `2σ(k) < 3k` (in particular every odd prime power, since
`σ(p^a) < p^a · p/(p - 1) ≤ 3p^a/2` for `p ≥ 3`, and `k = 1`). `H2` is the remaining case of
Lescot's conjecture: odd `k` with `3k ≤ 2σ(k)`. It is open (Lescot checked there is no odd term
between `5` and `10^6`).
-/

namespace OMA.R_oeis_a339599_R1

open OMA.S_oeis_a339599

/-- Odd quadratically perfect numbers of abundancy below `3/2` are `1` and `3`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 2 * ArithmeticFunction.sigma 1 k < 3 * k → IsQuadraticallyPerfect k →
    k = 1 ∨ k = 3

/-- Lescot's conjecture for odd `k` of abundancy at least `3/2`. Open. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 3 * k ≤ 2 * ArithmeticFunction.sigma 1 k → IsQuadraticallyPerfect k →
    k = 1 ∨ k = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339599.main := by
  intro h1 h2 k hk hq
  by_cases h : 2 * ArithmeticFunction.sigma 1 k < 3 * k
  · exact h1 k hk h hq
  · exact h2 k hk (by omega) hq

end OMA.R_oeis_a339599_R1
