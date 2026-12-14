import OMAStatements.S_oeis_a345257

/-!
# Reduction of OEIS A345257

The target establishes that the **Tiefenbruck strategy is the optimal strategy** for the hats game, in three parts:

1. `Measurable tiefenbruck` — the strategy is **measurable** (a well-formedness condition; without it `winProbability`
   need not be meaningful).
2. `winProbability tiefenbruck tiefenbruck = 7 / 20` — its win probability is **exactly `7/20`**.
3. `∀ alice bob, Measurable alice → Measurable bob → winProbability alice bob ≤ winProbability tiefenbruck tiefenbruck`
   — no measurable pair of strategies does better: an **optimality bound**.

These are independent obligations of different kinds: measurability, an exact value, and a universal inequality. (2) and
(3) together are precisely the statement that `7/20` is the *value of the game* (attained and maximal), but neither half
alone supplies both, and the measurability condition is logically prior to both. Splitting isolates the hard part — the
optimality bound (3) — from the routine measurability check. `main` regroups them.
-/

namespace OMA.R_oeis_a345257_R1

open MeasureTheory
open scoped ENNReal

open OMA.S_oeis_a345257

/-- The Tiefenbruck strategy is measurable. -/
def H1 : Prop := Measurable tiefenbruck

/-- Its win probability is `7/20`. -/
def H2 : Prop := winProbability tiefenbruck tiefenbruck = 7 / 20

/-- No measurable strategy pair does better. -/
def H3 : Prop :=
  ∀ alice bob : Hats → ℕ, Measurable alice → Measurable bob →
    winProbability alice bob ≤ winProbability tiefenbruck tiefenbruck

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a345257.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a345257_R1
