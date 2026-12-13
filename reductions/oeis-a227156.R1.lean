import OMAStatements.S_oeis_a227156

/-!
# Reduction of OEIS A227156

The target makes three representability claims about the sequence `s`:

1. `(∀ n ≥ 1, ((∃ x k, 2 ≤ k ∧ x^2 + s k / 2 = n) ↔ n ≠ 23))` — every `n ≥ 1` **except `23`** is representable as
   `x² + s k / 2`, and conversely every representable number is `≠ 23`.
2. `(∀ n ≥ 1, ∃ t k, 2 ≤ k ∧ t·(t+1)/2 + s k / 2 = n)` — every `n ≥ 1` is a **triangular number plus** `s k / 2`.
3. `(∀ n > 4, ∃ x y, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k, x·y = s k)` — every `n > 4` splits into two positive parts whose
   **product** is some `s k`.

These are independent representation statements: (1) has an excluded value and an if-and-only-if, (2) is a triangular-sum
representation with no exception, and (3) is a multiplicative representation with an additive split. Different witnesses,
different exceptions, different proof strategies — so the conjunction splits into three separately attackable claims,
and `main` regroups them.
-/

namespace OMA.R_oeis_a227156_R1

open OMA.S_oeis_a227156

/-- `n` is `x² + s k / 2` for all `n ≥ 1` except `23`, and only those. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((∃ x k : ℕ, 2 ≤ k ∧ x ^ 2 + s k / 2 = n) ↔ n ≠ 23)

/-- Every positive `n` is a triangular number plus `s k / 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t k : ℕ, 2 ≤ k ∧ t * (t + 1) / 2 + s k / 2 = n

/-- Every `n > 4` splits into two positive parts whose product is some `s k`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a227156.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a227156_R1
