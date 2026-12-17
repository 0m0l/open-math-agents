import OMAStatements.S_oeis_a357600

/-!
# Reduction of OEIS A357600

`a n` is the largest `k` such that `C(-k)` is the cyclic group of order `n`, where `C(D)` is the class group of
the quadratic field of discriminant `D`. The target asserts two independent arithmetic properties:

  `∀ n, 1 ≤ n → Odd (a n) ∧ a n % 24 = 19`

* `Odd (a n)` — the value is odd.
* `a n % 24 = 19` — the value is congruent to `19` modulo `24`.

Each says something different about the same integer: being odd is implied by the congruence but not conversely
(`19` is odd, yet `a n % 24 = 19` is a strictly stronger statement about `a n`'s residue), and neither gives the
other. So the two conjuncts are separate claims over the same range and split cleanly; `main` pairs them
pointwise.
-/

namespace OMA.R_oeis_a357600_R1

open OMA.S_oeis_a357600

/-- For every `n ≥ 1`, `a n` is odd. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd (a n)

/-- For every `n ≥ 1`, `a n ≡ 19 (mod 24)`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n % 24 = 19

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357600.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a357600_R1
