import OMAReductions.R_OeisA238585_conjecture_1_R1_H2_R1
import Mathlib

-- Step OeisA238585.conjecture_1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA238585.conjecture_1.R1.H2.R1
-- The only case is n = 4. Among p in [1, 4) only p = 3 counts: prime(3)^2 + (prime(4) - 1)^2 = 25 + 36 = 61 is prime,
-- while p = 2 gives 9 + 36 = 45. So a 4 = 1 > 0.

theorem OMA.solution : OMA.R_OeisA238585_conjecture_1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA238585_conjecture_1_R1_H2_R1.H1
  intro n _ _ h
  subst h
  have h4 : OeisA238585.a 4 = 1 := by
    first
      | exact OeisA238585.a_4
      | (simp only [OeisA238585.a, show Finset.Ico 1 4 = {1, 2, 3} by decide,
            Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
            Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
            Finset.sum_singleton, Nat.reduceSub, Nat.nth_prime_one_eq_three,
            Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
         decide)
  rw [h4]
  exact Nat.one_pos
