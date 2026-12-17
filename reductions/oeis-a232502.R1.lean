import OMAStatements.S_oeis_a232502

/-!
# Reduction of OEIS A232502

The target is a **three-fold conjunction**:

1. `∀ n, 4 < n → 0 < a n` — positivity of the count for every `n > 4`.
2. `∀ n, 1 ≤ n → (a n = 1 ↔ n ∈ {5,6,7,9,11,14,17,21,34,43})` — the exact finite set of indices where the count is one.
3. `∀ n, 4 < n → ∃ k, 0 < k ∧ 2k < n ∧ (2·prime(n−k) + prime k).Prime` — an explicit primality witness for every `n > 4`.

These are three different claims — a nonemptiness bound, a finite classification, and a constructive witness existence
with a primality condition — and none implies another. `main` regroups them.
-/

namespace OMA.R_oeis_a232502_R1

open OMA.S_oeis_a232502

/-- The count is positive for every `n > 4`. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → 0 < a n

/-- The count is one exactly at the ten listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ))

/-- A primality witness exists for every `n > 4`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232502.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a232502_R1
