import OMAReductions.R_oeis_a362460_R1

-- Step oeis-a362460.R1.H1: hypothesis H1 of reduction oeis-a362460.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 12 → a362460 n = 0 ∨ a362460 n = 1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a362460_R1.H1 := by
  (try unfold OMA.R_oeis_a362460_R1.H1)
  first
    | (decide; done)
    | (intros; decide; done)
