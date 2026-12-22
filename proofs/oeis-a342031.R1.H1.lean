import OMAReductions.R_oeis_a342031_R1

-- Step oeis-a342031.R1.H1: hypothesis H1 of reduction oeis-a342031.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 25 → ¬ (∀ i : ℕ, i < 6 → DistinctExps (n + i))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a342031_R1.H1 := by
  (try unfold OMA.R_oeis_a342031_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a342031_R1.H1, OMA.S_oeis_a342031.DistinctExps]); decide +kernel; done)
    | (delta OMA.R_oeis_a342031_R1.H1 OMA.S_oeis_a342031.DistinctExps; decide +kernel; done)
