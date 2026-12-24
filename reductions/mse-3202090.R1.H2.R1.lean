import OMAReductions.R_mse_3202090_R1
import Mathlib

/-!
# Step `mse-3202090.R1.H2.R1`: split off the first equality of a four-way conclusion

`H2` of that reduction is the **converse** of its sibling `H1` (reduced at round 929): the four congruence conditions are hypotheses, and the conclusion is a four-fold
conjunction of **equalities with specific numerals**:

    ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
      (¬ p ^ 2 ∣ q ^ (p - 1) - 1) → (¬ q ^ 2 ∣ p ^ (q - 1) - 1) →
      (¬ p ∣ m - 1) → (¬ q ∣ n - 1) →
      p ^ n - p = q ^ m - q → p = 13 ∧ n = 3 ∧ q = 3 ∧ m = 7

Right-associated, the conclusion is `(p = 13) ∧ (n = 3 ∧ q = 3 ∧ m = 7)`. The split isolates **`p = 13`** from the three-fold remainder.

**This is a structural split, so round 869/921's false-branch check does not apply.** That check concerns splitting the *parameter space* at a value the conclusion contradicts.
Here the conclusion's conjunction is split directly, and no parameter is restricted — so there is no boundary to be false at.

> The two checks are independent: a conjunction split never needs the conclusion check, and a parameter split always does.

**Four specific numerals in the conclusion** — `13`, `3`, `3`, `7` — with `3` **appearing twice** (as the value of both `n` and `q`). That is the round-799/882 transposition
hazard in its densest form: `n = 3 ∧ q = 3` means swapping `n` and `q` in the conclusion would produce the *same* text, so a mis-ordering is invisible there but visible in
the hypotheses, where `n` and `q` play different roles (`q < p`, `1 < n`, `¬ q ∣ n - 1`).

**Ten hypotheses, the most in any target copied.** Six are the shared context (`p.Prime`, `q.Prime`, `Odd p`, `Odd q`, `q < p`, `1 < n`, `1 < m`), four are the congruence
negations, and one is the equation `p ^ n - p = q ^ m - q`. All ten are reproduced in both branches.

**Six truncated subtractions again** (`p ^ n - p`, `q ^ m - q`, `q ^ (p - 1) - 1`, `p ^ (q - 1) - 1`, `m - 1`, `n - 1`), all unreachable from the floors given the filters — the
round-929 note applies unchanged.

**Occupancy verified per path**; absent. Same parent as round 929's `H1`, different hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_3202090_R1` with an `open`; repeated below (round 621). Namespace convention verified by the check
(round 856). No `let`, no `∀ᶠ`, no `∃` in the conclusion; verbatim copy with full lines read.
-/

-- Reduction mse-3202090.R1.H2.R1 of step mse-3202090.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_3202090_R1_H2_R1

open OMA.S_mse_3202090

/-- The first equality: `p = 13`. -/
def H1 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    (¬ p ^ 2 ∣ q ^ (p - 1) - 1) → (¬ q ^ 2 ∣ p ^ (q - 1) - 1) →
    (¬ p ∣ m - 1) → (¬ q ∣ n - 1) →
    p ^ n - p = q ^ m - q → p = 13

/-- The remaining three equalities. -/
def H2 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    (¬ p ^ 2 ∣ q ^ (p - 1) - 1) → (¬ q ^ 2 ∣ p ^ (q - 1) - 1) →
    (¬ p ∣ m - 1) → (¬ q ∣ n - 1) →
    p ^ n - p = q ^ m - q → n = 3 ∧ q = 3 ∧ m = 7

theorem main : H1 → H2 → OMA.R_mse_3202090_R1.H2 := by
  intro h1 h2 p q n m hp hq hop hoq hqp hn hm h1c h2c h3c h4c heq
  exact ⟨h1 p q n m hp hq hop hoq hqp hn hm h1c h2c h3c h4c heq,
         (h2 p q n m hp hq hop hoq hqp hn hm h1c h2c h3c h4c heq).1,
         (h2 p q n m hp hq hop hoq hqp hn hm h1c h2c h3c h4c heq).2.1,
         (h2 p q n m hp hq hop hoq hqp hn hm h1c h2c h3c h4c heq).2.2⟩

end OMA.R_mse_3202090_R1_H2_R1
