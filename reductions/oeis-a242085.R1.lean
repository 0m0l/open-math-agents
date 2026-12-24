import OMAStatements.S_oeis_a242085
import Mathlib

/-!
# Reduction `oeis-a242085.R1`

A242085 asks for the smallest `k >= 1` with `3` not dividing `k` such that
`(2*k*3^n - 1) * (2*k*3^n) - 1` is prime, and conjectures that:
* `a n < 10 * n` for every `n >= 1`, and
* the averages `(1/N) * sum_{n=1..N} a n / n` tend to `1`.

The prime-producing part is the open content.  We isolate the finitely many
values `n <= 4`, which are certified by explicit prime witnesses, and keep the
general case and the asymptotic statement as the remaining hypothesis.
-/

open OMA.S_oeis_a242085

namespace OMA.R_oeis_a242085_R1

/-- Bounded cases: the inequality `a n < 10 * n` for `n <= 4`.
Each of these four values is certified by an explicit prime witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → a n < 10 * n

/-- General remaining case: the inequality for `n > 4`, together with the
conjectured limit of the averages.  This contains the open content. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → a n < 10 * n) ∧
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / n) / N)
      Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242085.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n ≤ 4
    · exact h1 n hn h
    · exact h2.1 n (by omega)
  · exact h2.2

end OMA.R_oeis_a242085_R1
