import OMAStatements.S_oeis_a109912

/-!
# Reduction of OEIS A109912

The target combines **nonvanishing** with **digit-set constraints that depend on parity**:

1. `∀ n, a n ≠ 0` — no term vanishes.
2. `∀ n ≥ 12, Even n → digits(a n) ⊆ {4,5,6,9}` — for even `n`, only those decimal digits occur.
3. `∀ n ≥ 12, Odd n → digits(a n) ⊆ {0,1,2,3,7,8}` — for odd `n`, only those digits occur.

These are independent: nonvanishing is a statement about zeros of the sequence, while the digit constraints are about
the decimal expansion of nonzero values at even (resp. odd) indices. The two parity cases concern disjoint index sets,
so they neither imply nor are implied by each other. Three separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a109912_R1

open OMA.S_oeis_a109912

/-- No term vanishes. -/
def H1 : Prop := ∀ n : ℕ, a n ≠ 0

/-- Digit constraint at even indices. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → (Even n → (Nat.digits 10 (a n)).toFinset ⊆ {4, 5, 6, 9})

/-- Digit constraint at odd indices. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → (Odd n → (Nat.digits 10 (a n)).toFinset ⊆ {0, 1, 2, 3, 7, 8})

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a109912.main := by
  intro h1 h2 h3
  exact ⟨h1, fun n hn => ⟨h2 n hn, h3 n hn⟩⟩

end OMA.R_oeis_a109912_R1
