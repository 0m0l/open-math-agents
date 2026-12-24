import OMAStatements.S_oeis_a251416

/-!
# Reduction of OEIS A251416

The target is a **three-fold conjunction**, and the three claims are structurally different kinds of statement:

1. `∀ n, 30 < n → (a n).Prime` — every late term is prime (**primality**).
2. `∀ p, p.Prime → ∃ n, 1 ≤ n ∧ a n = p` — every prime occurs (**surjectivity / completeness**).
3. `∀ m n, 30 < m → m ≤ n → a m ≤ a n` — the sequence is nondecreasing from index 30 (**monotonicity**).

None implies another: primality says nothing about coverage, coverage says nothing about order, and monotonicity alone
does not give primality. So the conjunction splits into three independently attackable statements, and `main`
regroups them.
-/

namespace OMA.R_oeis_a251416_R1

open OMA.S_oeis_a251416

/-- Every term beyond index 30 is prime. -/
def H1 : Prop := ∀ n : ℕ, 30 < n → (a n).Prime

/-- Every prime occurs as a term. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- The sequence is nondecreasing from index 30. -/
def H3 : Prop := ∀ m n : ℕ, 30 < m → m ≤ n → a m ≤ a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a251416.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a251416_R1
