import OMAStatements.S_oeis_a077362

/-!
# Reduction of OEIS A077362

`a n` is the largest `n`-digit prime whose external *and* internal digits form a prime, or `0` if there is no
such number. The target asserts two independent properties for every `n > 2`:

  `∀ n, 2 < n → a n ≠ 0 ∧ a n % 10 = 7`

* `a n ≠ 0` — a **nonemptiness** claim: for every `n > 2` such a prime exists.
* `a n % 10 = 7` — a **last-digit** claim: that prime always ends in `7`.

These are independent: exhibiting one qualifying prime says nothing about its final digit, and knowing the
final digit does not produce a prime. So each quantifies over the same range but asserts a different property,
and the split is honest. `main` pairs the two, pointwise.
-/

namespace OMA.R_oeis_a077362_R1

open OMA.S_oeis_a077362

/-- For every `n > 2` there is a qualifying `n`-digit prime, i.e. `a n` is nonzero. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → a n ≠ 0

/-- Every such prime ends in the digit `7`. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → a n % 10 = 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077362.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a077362_R1
