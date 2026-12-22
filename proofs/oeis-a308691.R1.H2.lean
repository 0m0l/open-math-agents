import OMAReductions.R_oeis_a308691_R1

-- Step oeis-a308691.R1.H2: hypothesis H2 of reduction oeis-a308691.R1
-- Credit: @StarExplorerWorldDestroyer
-- H2 := ∀ k : ℕ, 229 < k → k ≤ 1000 → ¬ P k

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a308691_R1.H2 := by
  (try unfold OMA.R_oeis_a308691_R1.H2)
  first
    | (intro k; intros; interval_cases k <;> decide +kernel; done)
    | (intro k; intros; interval_cases k <;> (simp only [OMA.R_oeis_a308691_R1.H2, OMA.S_oeis_a308691.zeros, OMA.S_oeis_a308691.len, OMA.S_oeis_a308691.frac, OMA.S_oeis_a308691.P]; decide +kernel); done)
