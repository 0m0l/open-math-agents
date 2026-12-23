import OMAStatements.S_oeis_a379505

/-!
# Reduction of OEIS A379505

The target characterises the powers of two:

  `∀ n, 1 ≤ n → (a n = 1 ↔ ∃ k, n = 2 ^ k)`

**Both directions carry content:**

* `→`: if the count is exactly one, then `n` is a power of two — an arithmetic classification (any other `n` must
  admit a second partition).
* `←`: every power of two gives exactly one partition — a construction/verification direction.

So the `↔` splits into two independent claims, and `main` reassembles it with `Iff.intro`.
-/

namespace OMA.R_oeis_a379505_R1

open OMA.S_oeis_a379505

/-- A count of one forces `n` to be a power of two. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (a n = 1 → ∃ k : ℕ, n = 2 ^ k)

/-- Every power of two has count exactly one. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, n = 2 ^ k) → a n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379505.main := by
  intro h1 h2 n hn
  exact Iff.intro (h1 n hn) (h2 n hn)

end OMA.R_oeis_a379505_R1
