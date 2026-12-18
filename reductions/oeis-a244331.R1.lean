import OMAStatements.S_oeis_a244331

/-!
# Reduction of OEIS A244331

The target gives **three different closed descriptions of the same sequence** `a`:

1. `∀ n ≥ 1, a n = ∑ k ∈ range n, b k` — `a` is the **partial-sum** sequence of `b`.
2. `∀ n ≥ 4, (a n : ℤ) = 2^n - 2n + 1` — a **closed exponential form**.
3. `∀ n ≥ 4, (a n : ℤ) = NCD n - 2·NCD (n-1) - 3n + 4` — a **second closed form**, via the `NCD` function.

Each is an independent identification: proving the partial-sum description says nothing about the exponential formula,
and the two closed forms are separate arithmetic identities (they happen to agree, which is the content of the problem
but not something either half supplies). So the conjunction splits into three separately attackable characterisations —
and each on its own already pins the sequence down partially — with `main` regrouping them.
-/

namespace OMA.R_oeis_a244331_R1

open OMA.S_oeis_a244331

/-- `a` is the partial-sum sequence of `b`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.range n, b k

/-- The closed exponential form. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 2 ^ n - 2 * n + 1

/-- The closed form via `NCD`. -/
def H3 : Prop := ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = NCD n - 2 * NCD (n - 1) - 3 * n + 4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a244331.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a244331_R1
