import OMAStatements.S_oeis_a195325

/-!
# Reduction of OEIS A195325

`a n` is the least prime `p` such that no prime lies between `n * p` and `n * q`, where `q` is the next
prime after `p` (the "least `n`-gap prime"). The target asserts two independent primeness properties:

  `∀ n, 2 ≤ n → (a n).Prime ∧ (a n + 2).Prime`

* `(a n).Prime` — the constructed value is itself prime.
* `(a n + 2).Prime` — the value two above it is prime as well.

These are separate arithmetic facts about two different integers: primality of `a n` neither implies nor is
implied by primality of `a n + 2` (the pair is conjecturally a twin prime, but each half is an individual
claim). So the two conjuncts quantify over the same range and split cleanly; `main` pairs them pointwise.
-/

namespace OMA.R_oeis_a195325_R1

open OMA.S_oeis_a195325

/-- For every `n ≥ 2`, `a n` is prime. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (a n).Prime

/-- For every `n ≥ 2`, `a n + 2` is prime. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (a n + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195325.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a195325_R1
