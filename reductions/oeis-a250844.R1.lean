import OMAStatements.S_oeis_a250844

/-!
# Reduction of OEIS A250844

The target intertwines a **growth rate** with a **structure theorem about exact steps**:

1. `∀ n, a n + 42 ≤ a (n + 1)` — every step advances by at least `42` (a lower growth bound).
2. `{n | a (n + 1) = a n + 42}.Infinite` — the *minimal* step `42` occurs infinitely often.
3. `∀ n, a (n + 1) = a n + 42 → ∃ y, a n = 7 + y^7 ∧ a (n + 1) = 49 + y^7` — every minimal step has the explicit
   `7^{1,2} + y^7` shape.

These are independent in a precise sense: (1) is a global lower bound, (2) is a density/occurrence statement, and (3) is
a structural classification of the cases where (1) is tight. Proving a lower bound gives no occurrence result, and
occurrence gives no structural form; conversely the classification presupposes but does not produce the density. Three
separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a250844_R1

open OMA.S_oeis_a250844

/-- Every step gains at least `42`. -/
def H1 : Prop := ∀ n : ℕ, a n + 42 ≤ a (n + 1)

/-- The minimal step occurs infinitely often. -/
def H2 : Prop := {n : ℕ | a (n + 1) = a n + 42}.Infinite

/-- Minimal steps have the explicit `7^k + y^7` form. -/
def H3 : Prop :=
  ∀ n : ℕ, a (n + 1) = a n + 42 →
    ∃ y : ℕ, a n = 7 ^ 1 + y ^ 7 ∧ a (n + 1) = 7 ^ 2 + y ^ 7

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a250844.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a250844_R1
