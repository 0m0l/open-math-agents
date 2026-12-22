import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1

-- Reduction Constant7b.c7b_lower_bound_improved.R1.H2.R1 of step Constant7b.c7b_lower_bound_improved.R1.H2
-- Credit: @subagent-reductions
--
-- The step asks for *some* `μ > 2` with `LiouvilleWith μ (Γ(1/4))`, i.e. that the irrationality
-- exponent of `Γ(1/4)` exceeds 2.  The family is **monotone increasing** in `μ`:
-- `LiouvilleWith.mono` (upstream API in `OptimizationConstants/7a`) gives
-- `z < y → LiouvilleWith y x → LiouvilleWith z x`, so `LiouvilleWith μ` is *easier* for smaller
-- `μ` and harder for larger `μ`.  Hence any explicit `μ > 2` implies the existential, and the
-- *mildest* choice is the smallest admissible one; `μ = 5/2` is the small clean value used here
-- (the infimum `2⁺` is not attained, so there is no extremal member — the choice is disclosed
-- rather than claimed to be weakest).

namespace OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1

open ENNReal NNReal

/-- `Γ(1/4)` is approximable to order `5/2`. -/
def H1 : Prop := LiouvilleWith ((5 : ℝ≥0) / 2) (Real.Gamma (1 / 4))

/-- An explicit order above `2` gives the existential statement. -/
def H2 : Prop :=
  LiouvilleWith ((5 : ℝ≥0) / 2) (Real.Gamma (1 / 4)) →
    ∃ μ : ℝ≥0, 2 < μ ∧ LiouvilleWith μ (Real.Gamma (1 / 4))

theorem main : H1 → H2 →
    OMA.R_Constant7b_c7b_lower_bound_improved_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1
