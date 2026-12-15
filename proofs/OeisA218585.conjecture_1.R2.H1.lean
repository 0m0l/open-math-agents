import OMAReductions.R_OeisA218585_conjecture_1_R2

-- For each index n, the table gives a smaller part of a qualifying partition.
private def parts : List ℕ := [
  0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 3, 2, 5, 1, 3, 1, 1, 5, 1, 3,
  3, 1, 1, 2, 7, 1, 3, 5, 1, 2, 7, 3, 3, 7, 1, 3, 7, 4, 5, 1,
  3, 3, 1, 4, 5, 4, 3, 5, 5, 4, 9, 1, 3, 2, 5, 1, 9, 4, 1, 3,
  1, 3, 5, 1, 7, 2, 5, 1, 9, 5, 1, 2, 1, 3, 11, 2, 1, 2, 1, 1,
  11, 1, 7, 6, 5, 7, 5, 4, 3, 12, 1, 1, 9, 2, 3, 2, 5, 3, 3, 4,
  1
]

private lemma sum_pos_of_partition (n : ℕ) (hx₁ : 1 ≤ parts.getD n 0)
    (hx₂ : parts.getD n 0 ≤ n / 2)
    (hp : Nat.Prime ((parts.getD n 0) ^ 2 +
      parts.getD n 0 * (n - parts.getD n 0) + (n - parts.getD n 0) ^ 2)) :
    0 < OeisA218585.a n := by
  unfold OeisA218585.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨parts.getD n 0, Finset.mem_Icc.mpr ⟨hx₁, hx₂⟩, by simp only [if_pos hp, Nat.zero_lt_succ]⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n lo hi excluded
  interval_cases n <;> first
  | contradiction
  | apply sum_pos_of_partition <;> norm_num [parts, List.getD]
