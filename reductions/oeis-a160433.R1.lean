import OMAStatements.S_oeis_a160433

/-!
# Reduction of OEIS A160433

The target is a **four-fold conjunction describing lower bounds and growth** of the sequence:

1. `∀ n, 2 ≤ a n` — a **uniform lower bound** by `2`.
2. `∀ n ≥ 2, 3 ≤ a n` — a **stronger lower bound** from index `2` onwards.
3. `Tendsto a atTop atTop` — the sequence **diverges to infinity**.
4. `∀ n, log (n+1) * sqrt (n+1) / 2 < a n` — a **quantitative lower bound of order `√n · log n`**.

These are logically distinct: (1) and (2) are constant lower bounds (with (2) strictly the stronger for `n ≥ 2`), (3) is
an asymptotic statement that neither constant bound implies, and (4) is a much sharper quantitative estimate that implies
both (1) and (3) in spirit yet is proved by different means (analytic estimates rather than induction on the recurrence).
Splitting gives four separately attackable obligations — the point of the reduction is that (4) is the hard analytic core
and can now be attacked alone. `main` regroups them.
-/

namespace OMA.R_oeis_a160433_R1

open OMA.S_oeis_a160433

/-- Uniform lower bound by `2`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ a n

/-- Lower bound by `3` from index `2` onwards. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 3 ≤ a n

/-- The sequence diverges to infinity. -/
def H3 : Prop := Filter.Tendsto a Filter.atTop Filter.atTop

/-- Quantitative lower bound of order `√n · log n`. -/
def H4 : Prop :=
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a160433.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2⟩, h3, h4⟩

end OMA.R_oeis_a160433_R1
