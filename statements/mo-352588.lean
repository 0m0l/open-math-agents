import Mathlib

/-!
# Partial quotients of square roots in a dyadic interval

Source: https://mathoverflow.net/questions/352588
Credit: @shingokmg

A frequency pools one least period from each nonsquare integer in `(X, 2X]`,
counting each partial quotient with multiplicity. The initial integer part is
outside the period. The question gives the Gauss–Kuzmin law for comparison
without proposing a value for the pooled limit, so `main` asks for existence
of the limiting frequencies.
-/

namespace OMA.S_mo_352588

open Filter

/-- The `i+1`st partial quotient. The index zero here is the first digit of the period. -/
noncomputable def partialQuotient (n i : ℕ) : Option ℝ :=
  (GenContFract.of (Real.sqrt (n : ℝ))).partDens.get? i

/-- The least period of the tail of the continued fraction of a nonsquare root. -/
noncomputable def periodLength (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∀ i : ℕ, partialQuotient n (i + p) = partialQuotient n i}

noncomputable def radicands (X : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => n.sqrt ^ 2 ≠ n

/-- Relative frequency of `k` across the pooled periods. -/
noncomputable def frequency (k : ℕ) (X : ℝ) : ℝ := by
  classical
  exact
    (↑(∑ n ∈ radicands X,
      ((Finset.range (periodLength n)).filter
        fun i => partialQuotient n i = some (k : ℝ)).card) : ℝ) /
    (↑(∑ n ∈ radicands X, periodLength n) : ℝ)

theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ f : ℝ, f ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto (frequency k) atTop (nhds f) := by
  sorry

end OMA.S_mo_352588
