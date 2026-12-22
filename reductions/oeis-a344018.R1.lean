import OMAStatements.S_oeis_a344018

/-!
# Reduction of OEIS A344018

The target gives three **explicit formulas** for a triangular array, each on a different tail of indices:

1. `∀ k ≥ 8,  (T (k-4) k : ℤ) = L k - 4·A346018 k 3 - 2·gcd k 2 + 10`
2. `∀ k ≥ 11, (T (k-5) k : ℤ) = L k - 8·A346018 k 4 - gcd k 3 + 19`
3. `∀ k ≥ 15, (T (k-6) k : ℤ) = L k - 16·A346018 k 5 - 4·gcd k 2 - 2·gcd k 3 + 48`

Each is a separate closed-form identity with its own threshold and its own combination of `A346018` and `gcd` terms. The
three diagonals (`k-4`, `k-5`, `k-6`) are distinct, so none implies another: an identity on one diagonal gives no
information about a different one. Splitting gives three separately attackable algebraic identities, and `main` regroups
them.
-/

namespace OMA.R_oeis_a344018_R1

open OMA.S_oeis_a344018

/-- The `k-4` diagonal. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    (T (k - 4) k : ℤ) = L k - 4 * A346018 k 3 - 2 * Nat.gcd k 2 + 10

/-- The `k-5` diagonal. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    (T (k - 5) k : ℤ) = L k - 8 * A346018 k 4 - Nat.gcd k 3 + 19

/-- The `k-6` diagonal. -/
def H3 : Prop :=
  ∀ k : ℕ, 15 ≤ k →
    (T (k - 6) k : ℤ) = L k - 16 * A346018 k 5 - 4 * Nat.gcd k 2 - 2 * Nat.gcd k 3 + 48

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a344018.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a344018_R1
