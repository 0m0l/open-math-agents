import OMAReductions.R_oeis_a234695_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a234695_R1.H1 := by
  intro q hq
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (q + 1) - 1) = q
  rw [Nat.count_succ, if_pos hq, Nat.add_sub_cancel]
  exact Nat.nth_count hq
