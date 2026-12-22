import FormalConjectures.OptimizationConstants.«7b»

/-!
Reduction for `Constant7b.c7b_upper_bound_improved` (`R1`).
-/

-- Reduction Constant7b.c7b_upper_bound_improved.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Constant7b_c7b_upper_bound_improved_R1

open ENNReal NNReal

def H1 : Prop :=
  (∃ μ : ℝ≥0, (μ : ℝ≥0∞) < 10 ^ 143 ∧ ¬ LiouvilleWith μ (Real.Gamma (1 / 4))) →
  Constant7b.C7b < 10 ^ 143

def H2 : Prop :=
  ∃ μ : ℝ≥0, (μ : ℝ≥0∞) < 10 ^ 143 ∧ ¬ LiouvilleWith μ (Real.Gamma (1 / 4))

theorem main : H1 → H2 → type_of% @Constant7b.c7b_upper_bound_improved :=
  fun h1 h2 => h1 h2

end OMA.R_Constant7b_c7b_upper_bound_improved_R1
