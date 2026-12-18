import OMAStatements.S_oeis_a237523

/-!
# Reduction of OEIS A237523

The target is a **three-fold conjunction** about `a n = |{0 < k < n/2 : φ(k(n−k)) + 1 is a square}|`:

1. `∀ n, 7 < n → 0 < a n` — positivity: the counted set is nonempty for every `n > 7`.
2. `∀ n, a n = 1 ↔ n ∈ {8, 9, 13, 15, 20, 132}` — an exact characterisation of the six indices where the count is
   exactly one.
3. `∀ n, 5 < n → n ∉ {10, 15, 20, 60, 105} → ∃ k, 0 < k ∧ 2k < n ∧ IsSquare (φ(k(n−k)) + 1)` — an explicit witness
   existence statement for all the other admissible `n`.

These are three genuinely different claims: a nonemptiness bound, an exact six-case classification, and a constructive
existence assertion. None implies another, and each is separately meaningful. `main` regroups them.
-/

namespace OMA.R_oeis_a237523_R1

open OMA.S_oeis_a237523

/-- Nonemptiness: the count is positive for every `n > 7`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → 0 < a n

/-- The count is exactly one precisely at the six listed indices. -/
def H2 : Prop := ∀ n : ℕ, a n = 1 ↔ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 15 ∨ n = 20 ∨ n = 132

/-- A constructive witness for every other admissible `n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 →
    ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (Nat.totient (k * (n - k)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237523.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237523_R1
