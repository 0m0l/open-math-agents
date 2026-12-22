import OMAStatements.S_oeis_a194693

/-!
# Reduction of OEIS A194693

The target is a **four-fold conjunction** of explicit closed forms, each on a different residue class of indices
around powers of two:

1. `∀ k ≥ 2, a (2^k) = 7·2^(k−2) − 1`
2. `∀ k ≥ 2, a (2^k + 1) = 2^k + 4`
3. `∀ k ≥ 3, a (2^k + 2) = 10`
4. `∀ k ≥ 3, a (2^k + 3) = 16`

Each conjunct evaluates the sequence at a *disjoint* set of indices (`2^k`, `2^k+1`, `2^k+2`, `2^k+3`), so no one
implies another: knowing the value at `2^k` says nothing about the value at `2^k + 3`. Four independent closed forms,
split into four separately attackable statements; `main` regroups them.
-/

namespace OMA.R_oeis_a194693_R1

open OMA.S_oeis_a194693

/-- The value at `2^k`. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → (a (2 ^ k) : ℤ) = 7 * 2 ^ (k - 2) - 1

/-- The value at `2^k + 1`. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → a (2 ^ k + 1) = 2 ^ k + 4

/-- The value at `2^k + 2`. -/
def H3 : Prop := ∀ k : ℕ, 3 ≤ k → a (2 ^ k + 2) = 10

/-- The value at `2^k + 3`. -/
def H4 : Prop := ∀ k : ℕ, 3 ≤ k → a (2 ^ k + 3) = 16

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a194693.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a194693_R1
