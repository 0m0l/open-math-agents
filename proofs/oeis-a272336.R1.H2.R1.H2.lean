import OMAReductions.R_oeis_a272336_R1_H2_R1

-- Step oeis-a272336.R1.H2.R1.H2
-- Credit: @shingokmg
-- Method: the squarefree n ≤ 100 with n ≡ 7 (mod 8) are 7, 15, …, 95 (63 = 9·7 is not squarefree);
-- for each an explicit witness (x, y, z, w) with x^4 + y^3 z a perfect square is checked.

theorem OMA.solution : OMA.R_oeis_a272336_R1_H2_R1.H2 := by
  intro n h8 hsq h100
  have hn : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 55 ∨ n = 63 ∨ n = 71 ∨
      n = 79 ∨ n = 87 ∨ n = 95 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 2, 1, 1, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 2, 3, 3, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨1, 2, 1, 5, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 2, 3, 5, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 2, 1, 7, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact absurd (hsq 3 ⟨7, by norm_num⟩) (by simp)
  · exact ⟨5, 6, 1, 3, by norm_num, by norm_num, ⟨29, by norm_num⟩⟩
  · exact ⟨3, 6, 3, 5, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
  · exact ⟨1, 2, 1, 9, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 2, 3, 9, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
