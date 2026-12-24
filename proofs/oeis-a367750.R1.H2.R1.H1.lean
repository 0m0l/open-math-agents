import OMAReductions.R_oeis_a367750_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case k = 1. The first term is
-- a 1 = (terms 0).reverse.getD 0 0 = [1, 2].getD 0 0 = 1, so n = 1 works.

theorem OMA.solution : OMA.R_oeis_a367750_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a367750_R1_H2_R1.H1
  intro k _ hk
  subst hk
  refine ⟨1, le_rfl, ?_⟩
  have h0 : OMA.S_oeis_a367750.terms 0 = [2, 1] := by
    first
      | rfl
      | simp [OMA.S_oeis_a367750.terms]
  show (OMA.S_oeis_a367750.terms (1 - 1)).reverse.getD (1 - 1) 0 = 1
  rw [Nat.sub_self, h0]
  all_goals first
    | rfl
    | decide
    | simp
