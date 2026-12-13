import OMAStatements.S_mo_503445

-- Reduction mo-503445.R1 of MathOverflow 503445 (attack-defense game with infinite energy levels).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target is a conjunction, and its two parts are of very different kinds:
--   H1  the infinitely many equilibrium equations have a solution with values in [-1, 1]
--       (provable: the minimax theorem at each state and a monotone fixed point);
--   H2  under every solution the energy levels have no upper bound along play from (2, 2)
--       (the assertion of the source; the open part).

namespace OMA.R_mo_503445_R1

open OMA.S_mo_503445

/-- The equations of the game have a solution: a value function with values in `[-1, 1]` and
stationary strategies that are optimal in every one-round game. -/
def H1 : Prop := ∃ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ

/-- Under every solution, states with arbitrarily high energy of player 1, and of player 2, are
reached from `(2, 2)` with positive probability. -/
def H2 : Prop :=
  ∀ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ →
    ∀ N : ℕ, (∃ t, Reach σ τ t ∧ N ≤ t.1) ∧ (∃ t, Reach σ τ t ∧ N ≤ t.2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_503445.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_503445_R1
