import OMAReductions.R_oeis_a290198_R1
import Mathlib

-- Step oeis-a290198.R1.H1: hypothesis H1 of reduction oeis-a290198.R1
-- Credit: @lennyRug
-- H1 := (∀ n : ℕ, n ≤ 3 → a n = Nat.fib (2 * n + 1))

open OMA.S_oeis_a290198 in
theorem OMA.solution : OMA.R_oeis_a290198_R1.H1 := by
  intro n hn
  interval_cases n <;> decide +kernel
