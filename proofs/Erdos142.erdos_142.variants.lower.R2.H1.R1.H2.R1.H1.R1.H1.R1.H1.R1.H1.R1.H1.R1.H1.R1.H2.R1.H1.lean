import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @futurum-dev

/-! Expand the product of 1 + (g_j - 1) over all subsets; the empty subset gives the subtracted 1. The average is
then a sum of fewer than 2^k averages indexed by nonempty subsets, so if each had norm at most eps / 2^k the total
would have norm at most eps. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k N _ μ χ ε hε h
  contrapose! h
  open Finset in simp_rw [show ∀ f : Fin k → ℂ, ∏ j, f j - 1 = ∑ t ∈ univ.powerset.erase ∅, ∏ j ∈ t, (f j - 1) by
    simp [sum_erase_eq_sub, ← prod_one_add, -powerset_univ], mul_sum, expect_sum_comm]
  refine (norm_sum_le_of_le _ fun t _ => h t <| by grind).trans ?_
  simp [sub_mul, mul_div_cancel₀]
  positivity
