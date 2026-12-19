import OMAStatements.S_oeis_a248381

/-!
# Reduction of OEIS A248381

The target characterises exactly which indices give a multiple of three:

  `∀ n, 13 < n → (3 ∣ a n ↔ ∃ k, n = 29 * 2 ^ k - 1)`

**Both directions are substantive:**

* `→`: divisibility by three forces the index to have the special form `29 * 2^k - 1` — an arithmetic
  classification of the index.
* `←`: every index of that form really yields a multiple of three — a verification/construction direction.

So the `↔` splits into two independent claims, each carrying real content, and `main` reassembles it with
`Iff.intro`.
-/

namespace OMA.R_oeis_a248381_R1

open OMA.S_oeis_a248381

/-- Divisibility by three forces `n = 29 * 2^k - 1`. -/
def H1 : Prop := ∀ n : ℕ, 13 < n → (3 ∣ a n → ∃ k : ℕ, n = 29 * 2 ^ k - 1)

/-- Every `n = 29 * 2^k - 1` gives a multiple of three. -/
def H2 : Prop := ∀ n : ℕ, 13 < n → (∃ k : ℕ, n = 29 * 2 ^ k - 1) → 3 ∣ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248381.main := by
  intro h1 h2 n hn
  exact Iff.intro (h1 n hn) (h2 n hn)

end OMA.R_oeis_a248381_R1
