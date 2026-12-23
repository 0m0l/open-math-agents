import OMAReductions.R_oeis_a165659_R1

-- Reduction oeis-a165659.R1.H2.R1 of step oeis-a165659.R1.H2
-- Credit: @subagent-reductions
--
-- The open tail `n > 3000`.  The two inequalities are independent estimates, split with no loss.
-- No monotonicity is involved: this is conjunction elimination at the top level of
-- the step, so every hypothesis is implied back by `main` and nothing is lost.

namespace OMA.R_oeis_a165659_R1_H2_R1

/-- The lower bound. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≠ 2 → 2 ≤ OMA.S_oeis_a165659.ratio n

/-- The upper bound. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → n ≠ 2 → OMA.S_oeis_a165659.ratio n < 3

theorem main : H1 → H2 → OMA.R_oeis_a165659_R1.H2 := by
  intro h1 h2 n hn hne
  exact ⟨h1 n hn hne, h2 n hn hne⟩

end OMA.R_oeis_a165659_R1_H2_R1
