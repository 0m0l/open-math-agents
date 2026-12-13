import OMAStatements.S_oeis_a392363

/-!
# Reduction of OEIS A392363

The target has an **asymptotic law** plus a **finite verification** split by case. Note that `∀ n, P n ∧ Q n` is equivalent
to `(∀ n, P n) ∧ (∀ n, Q n)`, so the single universal conjunction can be distributed without weakening anything — the four
halves below are jointly equivalent to the original.

1. `Tendsto (fun n => a n / n²) atTop (nhds (1/5))` — the **asymptotic law**: `a n ~ n²/5`.
2. `∀ n ∈ [1,14], a n ≤ (n² + 2n + 4)/5` — a **uniform upper bound** on the finite initial range.
3. `∀ n ∈ [1,14], (n ≤ 8 ∨ n = 10) → a n = (n² + 2n + 4)/5` — on those indices the bound is **attained exactly**.
4. `∀ n ∈ [1,14], (n = 9 ∨ 11 ≤ n ≤ 14) → ((n²+2n+4)/5 ≤ a n + 3 ∧ a n + 1 ≤ (n²+2n+4)/5)` — on the remaining indices `a n`
   lies in a **window of width 3** below the bound.

These are independent in kind: an infinite asymptotic statement, a finite inequality, and two case-split finite
identifications on **disjoint** index sets. Splitting gives four separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a392363_R1

open Filter Topology

open OMA.S_oeis_a392363

/-- The asymptotic law. -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (1 / 5))

/-- The uniform upper bound on the initial range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 → a n ≤ (n ^ 2 + 2 * n + 4) / 5

/-- The bound is attained on `n ≤ 8` and `n = 10`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 →
    ((n ≤ 8 ∨ n = 10) → a n = (n ^ 2 + 2 * n + 4) / 5)

/-- On the remaining indices, `a n` lies within `3` of the bound. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 →
    ((n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) →
      ((n ^ 2 + 2 * n + 4) / 5 ≤ a n + 3 ∧ a n + 1 ≤ (n ^ 2 + 2 * n + 4) / 5))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a392363.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, fun n h1n h14 => ⟨h2 n h1n h14, h3 n h1n h14, h4 n h1n h14⟩⟩

end OMA.R_oeis_a392363_R1
