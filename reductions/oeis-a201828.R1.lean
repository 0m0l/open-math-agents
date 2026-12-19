import OMAStatements.S_oeis_a201828

/-!
# Reduction of OEIS A201828

The target asserts two primality properties of related but distinct integers:

  `∀ n, 13 ≤ n → (a n).Prime ∧ (a n + 4).Prime`

Primality of `a n` neither implies nor is implied by primality of `a n + 4`: they are two different numbers, and
in general knowing that one is prime says nothing about the other. Both claims quantify over the same range
`n ≥ 13`, so they split cleanly into two independent statements, and `main` pairs them pointwise.
-/

namespace OMA.R_oeis_a201828_R1

open OMA.S_oeis_a201828

/-- For every `n ≥ 13`, `a n` is prime. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → (a n).Prime

/-- For every `n ≥ 13`, `a n + 4` is prime. -/
def H2 : Prop := ∀ n : ℕ, 13 ≤ n → (a n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201828.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a201828_R1
