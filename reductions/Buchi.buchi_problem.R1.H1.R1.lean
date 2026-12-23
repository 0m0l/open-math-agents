import OMAReductions.R_Buchi_buchi_problem_R1

-- Reduction Buchi.buchi_problem.R1.H1.R1 of step Buchi.buchi_problem.R1.H1
-- Credit: @subagent-reductions
--
-- The step asks for a bound `M ≥ 2` on the length of a run of consecutive integers whose
-- translates `(x+n)^2 + a` are all squares, in the positive-shift case `a > 0`, `x > 0`.
-- The condition `Q M` is *monotone increasing* in `M` (`Finset.range M' ⊆ Finset.range M` for
-- `M' ≤ M`, so a forbidden run of length `M` forbids one of length `M'`), hence `Q 2` implies
-- `Q M` for every `M ≥ 2` and already answers the existential.  `M = 2` is the extremal value
-- allowed by the hypothesis `2 ≤ M`, so no generality is lost.
--
-- `Q 2` is in fact elementary and true: if `x^2 + a = u^2` and `(x+1)^2 + a = v^2` with
-- `0 < x`, then `(v - u)(v + u) = 2x + 1`, so `1 ≤ v - u` gives `u ≤ x` and hence
-- `a = u^2 - x^2 ≤ 0`, contradicting `0 < a`.  So this reduction turns the positive case of
-- the step into a two-line arithmetic statement.

namespace OMA.R_Buchi_buchi_problem_R1_H1_R1

/-- No two consecutive translates `(x)^2 + a`, `(x+1)^2 + a` are both squares when `a > 0`. -/
def H1 : Prop :=
  ∀ x a : ℤ, 0 < x → 0 < a →
    ¬ (∀ n ∈ Finset.range 2, IsSquare ((x + (n : ℤ)) ^ 2 + a))

/-- Monotonicity in the run length: the two-term bound answers the existential. -/
def H2 : Prop :=
  (∀ x a : ℤ, 0 < x → 0 < a →
    ¬ (∀ n ∈ Finset.range 2, IsSquare ((x + (n : ℤ)) ^ 2 + a))) →
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → 0 < a →
    ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R1_H1_R1
