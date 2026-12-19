import OMAStatements.S_oeis_a401119

/-!
# Reduction of OEIS A401119

For even `n ≥ 12` the target gives a **three-case evaluation**, keyed by the residue of `n` modulo `8`:

1. `n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1`
2. `n % 8 = 4 → a n = 3`
3. `n % 8 = 0 → a n = 1`

The three hypotheses are **mutually exclusive and jointly exhaustive** on even `n`, so the three claims concern
disjoint cases. That makes the split especially clean: each conjunct is a self-contained case analysis, provable
independently and useful independently (each pins down an infinite subfamily), and no one implies another because
their hypotheses never hold together. `main` regroups them.
-/

namespace OMA.R_oeis_a401119_R1

open OMA.S_oeis_a401119

/-- Case `n ≡ 2 (mod 4)`: the totient formula. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1)

/-- Case `n ≡ 4 (mod 8)`: the value is `3`. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → (n % 8 = 4 → a n = 3)

/-- Case `n ≡ 0 (mod 8)`: the value is `1`. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → (n % 8 = 0 → a n = 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401119.main := by
  intro h1 h2 h3 n hn hev
  exact ⟨h1 n hn hev, h2 n hn hev, h3 n hn hev⟩

end OMA.R_oeis_a401119_R1
