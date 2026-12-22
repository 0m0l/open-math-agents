import OMAStatements.S_oeis_a134466

/-!
# Reduction of OEIS A134466

The target characterises the flat steps of the sequence:

  `∀ n, 2 ≤ n → (a n = a (n - 1) ↔ ∃ k, 1 ≤ k ∧ n = 2 ^ k + k)`

Left of the `↔` is "the value does not change at `n`"; right of it is an explicit number-theoretic condition
(`n` is `2^k + k` for some `k ≥ 1`). **Both directions are substantive:**

* `→`: a flat step forces the special form `n = 2^k + k` — an arithmetic classification.
* `←`: every number of that form really is a flat step — a construction/verification argument.

So the `↔` splits into two independent, separately meaningful claims, and `main` reassembles it with `Iff.intro`.
-/

namespace OMA.R_oeis_a134466_R1

open OMA.S_oeis_a134466

/-- A flat step forces `n = 2^k + k`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (a n = a (n - 1) → ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k)

/-- Every `n = 2^k + k` is a flat step. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k) → a n = a (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134466.main := by
  intro h1 h2 n hn
  exact Iff.intro (h1 n hn) (h2 n hn)

end OMA.R_oeis_a134466_R1
