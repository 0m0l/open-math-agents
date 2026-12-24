import OMAStatements.S_oeis_a186265

/-!
# Reduction of OEIS A186265

`a n` is `b_f(n)` for the 2-periodic sequence `f k = (-1)^k`. The target asserts two independent primality
properties:

  `∀ n, 7 ≤ n → (a n).Prime ∧ (a n + 2).Prime`

The two conjuncts concern two different integers, `a n` and `a n + 2`; primality of one neither implies nor is
implied by primality of the other. Both quantify over the same range `n ≥ 7`, so the split is honest and
`main` pairs them pointwise.
-/

namespace OMA.R_oeis_a186265_R1

open OMA.S_oeis_a186265

/-- For every `n ≥ 7`, `a n` is prime. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → (a n).Prime

/-- For every `n ≥ 7`, `a n + 2` is prime. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → (a n + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186265.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a186265_R1
