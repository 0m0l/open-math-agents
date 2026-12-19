import OMAStatements.S_oeis_a201267

/-!
# Reduction of OEIS A201267

The target describes the **growth regime** of the sequence in three independent ways:

1. `(∀ M, ∃ n ≥ 1, M < a n)` — the sequence is **unbounded** (no value is a ceiling).
2. `(∃ C : ℝ, ∀ n ≥ 2, log (a n) ≤ C * log n)` — a **polynomial upper bound** of some degree `C`.
3. `¬ Tendsto (fun n => log (a n) / log n) atTop (𝓝 0)` — the **log-ratio is bounded away from `0`** in the limit.

These are independent: unboundedness says nothing about a polynomial ceiling (the sequence could grow like
`exp(sqrt n)`); the polynomial ceiling says nothing about unboundedness (a bounded sequence satisfies it trivially); and
(3) is a statement about the *asymptotic ratio* that neither implies nor is implied by the other two — a sequence can
satisfy a polynomial bound yet have `log a n / log n → 0` (e.g. `a n = exp(sqrt n)`), so (3) is genuinely additional.
Three separately attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a201267_R1

open Filter Topology
open OMA.S_oeis_a201267

/-- The sequence is unbounded. -/
def H1 : Prop := ∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧ M < a n

/-- The sequence has a polynomial (logarithmic-degree) upper bound. -/
def H2 : Prop := ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Real.log (a n : ℝ) ≤ C * Real.log (n : ℝ)

/-- The logarithmic ratio does not tend to zero. -/
def H3 : Prop := ¬ Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a201267.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a201267_R1
