import OMAStatements.S_oeis_a210475

/-!
# Reduction of OEIS A210475

The target asserts two primality properties of two different integers for every `n ≥ 12`:

  `∀ n, 12 ≤ n → (a n).Prime ∧ (a n + 4).Prime`

`a n` and `a n + 4` are distinct numbers; primality of one neither implies nor is implied by primality of the
other. Both claims quantify over the same range, so they split cleanly into two independent statements, and
`main` pairs them pointwise.
-/

namespace OMA.R_oeis_a210475_R1

open OMA.S_oeis_a210475

/-- For every `n ≥ 12`, `a n` is prime. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → (a n).Prime

/-- For every `n ≥ 12`, `a n + 4` is prime. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → (a n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210475.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a210475_R1
