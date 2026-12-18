import OMAReductions.R_oeis_a283875_R1

private def goodTwins : List ℕ := [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, 71, 73, 101, 103, 107, 109, 137, 139, 149, 151, 179, 181, 191, 193, 197, 199, 227, 229, 239, 241, 269, 271, 281, 283]

private lemma goodTwins_ok : ∀ p ∈ goodTwins, OMA.S_oeis_a283875.IsTwinPrime p := by
  intro p hp
  simp only [goodTwins, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩

theorem OMA.solution : OMA.R_oeis_a283875_R1.H1 := by
  intro n h300 h7
  match n, h300, h7 with
  | 0, _, h => omega
  | 1, _, h => omega
  | 2, _, h => omega
  | 3, _, h => omega
  | 4, _, h => omega
  | 5, _, h => omega
  | 6, _, h => omega
  | 7, _, h => omega
  | 8, _, _ => exact ⟨[3, 5], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 9, _, _ => exact ⟨[3, 3, 3], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 10, _, _ => exact ⟨[3, 7], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 11, _, _ => exact ⟨[11], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 12, _, _ => exact ⟨[5, 7], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 13, _, _ => exact ⟨[13], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 14, _, _ => exact ⟨[3, 11], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 15, _, _ => exact ⟨[3, 5, 7], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 16, _, _ => exact ⟨[3, 13], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 17, _, _ => exact ⟨[17], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 18, _, _ => exact ⟨[5, 13], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 19, _, _ => exact ⟨[19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 20, _, _ => exact ⟨[3, 17], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 21, _, _ => exact ⟨[3, 5, 13], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 22, _, _ => exact ⟨[3, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 23, _, _ => exact ⟨[3, 3, 17], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 24, _, _ => exact ⟨[5, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 25, _, _ => exact ⟨[3, 3, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 26, _, _ => exact ⟨[7, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 27, _, _ => exact ⟨[3, 5, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 28, _, _ => exact ⟨[11, 17], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 29, _, _ => exact ⟨[29], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 30, _, _ => exact ⟨[11, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 31, _, _ => exact ⟨[31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 32, _, _ => exact ⟨[3, 29], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 33, _, _ => exact ⟨[3, 11, 19], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 34, _, _ => exact ⟨[3, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 35, _, _ => exact ⟨[3, 3, 29], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 36, _, _ => exact ⟨[5, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 37, _, _ => exact ⟨[3, 3, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 38, _, _ => exact ⟨[7, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 39, _, _ => exact ⟨[3, 5, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 40, _, _ => exact ⟨[11, 29], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 41, _, _ => exact ⟨[41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 42, _, _ => exact ⟨[11, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 43, _, _ => exact ⟨[43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 44, _, _ => exact ⟨[3, 41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 45, _, _ => exact ⟨[3, 11, 31], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 46, _, _ => exact ⟨[3, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 47, _, _ => exact ⟨[3, 3, 41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 48, _, _ => exact ⟨[5, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 49, _, _ => exact ⟨[3, 3, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 50, _, _ => exact ⟨[7, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 51, _, _ => exact ⟨[3, 5, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 52, _, _ => exact ⟨[11, 41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 53, _, _ => exact ⟨[3, 7, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 54, _, _ => exact ⟨[11, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 55, _, _ => exact ⟨[3, 11, 41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 56, _, _ => exact ⟨[13, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 57, _, _ => exact ⟨[3, 11, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 58, _, _ => exact ⟨[17, 41], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 59, _, _ => exact ⟨[59], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 60, _, _ => exact ⟨[17, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 61, _, _ => exact ⟨[61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 62, _, _ => exact ⟨[3, 59], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 63, _, _ => exact ⟨[3, 17, 43], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 64, _, _ => exact ⟨[3, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 65, _, _ => exact ⟨[3, 3, 59], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 66, _, _ => exact ⟨[5, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 67, _, _ => exact ⟨[3, 3, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 68, _, _ => exact ⟨[7, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 69, _, _ => exact ⟨[3, 5, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 70, _, _ => exact ⟨[11, 59], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 71, _, _ => exact ⟨[71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 72, _, _ => exact ⟨[11, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 73, _, _ => exact ⟨[73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 74, _, _ => exact ⟨[3, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 75, _, _ => exact ⟨[3, 11, 61], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 76, _, _ => exact ⟨[3, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 77, _, _ => exact ⟨[3, 3, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 78, _, _ => exact ⟨[5, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 79, _, _ => exact ⟨[3, 3, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 80, _, _ => exact ⟨[7, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 81, _, _ => exact ⟨[3, 5, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 82, _, _ => exact ⟨[11, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 83, _, _ => exact ⟨[3, 7, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 84, _, _ => exact ⟨[11, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 85, _, _ => exact ⟨[3, 11, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 86, _, _ => exact ⟨[13, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 87, _, _ => exact ⟨[3, 11, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 88, _, _ => exact ⟨[17, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 89, _, _ => exact ⟨[3, 13, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 90, _, _ => exact ⟨[17, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 91, _, _ => exact ⟨[3, 17, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 92, _, _ => exact ⟨[19, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 93, _, _ => exact ⟨[3, 17, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 94, _, _ => exact ⟨[3, 3, 17, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide), rfl⟩
  | 95, _, _ => exact ⟨[3, 19, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 96, _, _ => exact ⟨[3, 3, 17, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide), rfl⟩
  | 97, _, _ => exact ⟨[5, 19, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 98, _, _ => exact ⟨[3, 3, 19, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide), rfl⟩
  | 99, _, _ => exact ⟨[7, 19, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 100, _, _ => exact ⟨[29, 71], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 101, _, _ => exact ⟨[101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 102, _, _ => exact ⟨[29, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 103, _, _ => exact ⟨[103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 104, _, _ => exact ⟨[3, 101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 105, _, _ => exact ⟨[3, 29, 73], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 106, _, _ => exact ⟨[3, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 107, _, _ => exact ⟨[107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 108, _, _ => exact ⟨[5, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 109, _, _ => exact ⟨[109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 110, _, _ => exact ⟨[3, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 111, _, _ => exact ⟨[3, 5, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 112, _, _ => exact ⟨[3, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 113, _, _ => exact ⟨[3, 3, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 114, _, _ => exact ⟨[5, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 115, _, _ => exact ⟨[3, 3, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 116, _, _ => exact ⟨[7, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 117, _, _ => exact ⟨[3, 5, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 118, _, _ => exact ⟨[11, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 119, _, _ => exact ⟨[3, 7, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 120, _, _ => exact ⟨[11, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 121, _, _ => exact ⟨[3, 11, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 122, _, _ => exact ⟨[13, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 123, _, _ => exact ⟨[3, 11, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 124, _, _ => exact ⟨[17, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 125, _, _ => exact ⟨[3, 13, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 126, _, _ => exact ⟨[17, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 127, _, _ => exact ⟨[3, 17, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 128, _, _ => exact ⟨[19, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 129, _, _ => exact ⟨[3, 17, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 130, _, _ => exact ⟨[29, 101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 131, _, _ => exact ⟨[3, 19, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 132, _, _ => exact ⟨[29, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 133, _, _ => exact ⟨[3, 29, 101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 134, _, _ => exact ⟨[31, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 135, _, _ => exact ⟨[3, 29, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 136, _, _ => exact ⟨[29, 107], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 137, _, _ => exact ⟨[137], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 138, _, _ => exact ⟨[29, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 139, _, _ => exact ⟨[139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 140, _, _ => exact ⟨[3, 137], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 141, _, _ => exact ⟨[3, 29, 109], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 142, _, _ => exact ⟨[3, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 143, _, _ => exact ⟨[3, 3, 137], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 144, _, _ => exact ⟨[5, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 145, _, _ => exact ⟨[3, 3, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 146, _, _ => exact ⟨[7, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 147, _, _ => exact ⟨[3, 5, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 148, _, _ => exact ⟨[11, 137], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 149, _, _ => exact ⟨[149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 150, _, _ => exact ⟨[11, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 151, _, _ => exact ⟨[151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 152, _, _ => exact ⟨[3, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 153, _, _ => exact ⟨[3, 11, 139], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 154, _, _ => exact ⟨[3, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 155, _, _ => exact ⟨[3, 3, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 156, _, _ => exact ⟨[5, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 157, _, _ => exact ⟨[3, 3, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 158, _, _ => exact ⟨[7, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 159, _, _ => exact ⟨[3, 5, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 160, _, _ => exact ⟨[11, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 161, _, _ => exact ⟨[3, 7, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 162, _, _ => exact ⟨[11, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 163, _, _ => exact ⟨[3, 11, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 164, _, _ => exact ⟨[13, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 165, _, _ => exact ⟨[3, 11, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 166, _, _ => exact ⟨[17, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 167, _, _ => exact ⟨[3, 13, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 168, _, _ => exact ⟨[17, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 169, _, _ => exact ⟨[3, 17, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 170, _, _ => exact ⟨[19, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 171, _, _ => exact ⟨[3, 17, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 172, _, _ => exact ⟨[71, 101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 173, _, _ => exact ⟨[3, 19, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 174, _, _ => exact ⟨[71, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 175, _, _ => exact ⟨[3, 71, 101], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 176, _, _ => exact ⟨[73, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 177, _, _ => exact ⟨[3, 71, 103], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 178, _, _ => exact ⟨[29, 149], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 179, _, _ => exact ⟨[179], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 180, _, _ => exact ⟨[29, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 181, _, _ => exact ⟨[181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 182, _, _ => exact ⟨[3, 179], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 183, _, _ => exact ⟨[3, 29, 151], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 184, _, _ => exact ⟨[3, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 185, _, _ => exact ⟨[3, 3, 179], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 186, _, _ => exact ⟨[5, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 187, _, _ => exact ⟨[3, 3, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 188, _, _ => exact ⟨[7, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 189, _, _ => exact ⟨[3, 5, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 190, _, _ => exact ⟨[11, 179], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 191, _, _ => exact ⟨[191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 192, _, _ => exact ⟨[11, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 193, _, _ => exact ⟨[193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 194, _, _ => exact ⟨[3, 191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 195, _, _ => exact ⟨[3, 11, 181], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 196, _, _ => exact ⟨[3, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 197, _, _ => exact ⟨[197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 198, _, _ => exact ⟨[5, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 199, _, _ => exact ⟨[199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 200, _, _ => exact ⟨[3, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 201, _, _ => exact ⟨[3, 5, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 202, _, _ => exact ⟨[3, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 203, _, _ => exact ⟨[3, 3, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 204, _, _ => exact ⟨[5, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 205, _, _ => exact ⟨[3, 3, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 206, _, _ => exact ⟨[7, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 207, _, _ => exact ⟨[3, 5, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 208, _, _ => exact ⟨[11, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 209, _, _ => exact ⟨[3, 7, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 210, _, _ => exact ⟨[11, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 211, _, _ => exact ⟨[3, 11, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 212, _, _ => exact ⟨[13, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 213, _, _ => exact ⟨[3, 11, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 214, _, _ => exact ⟨[17, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 215, _, _ => exact ⟨[3, 13, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 216, _, _ => exact ⟨[17, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 217, _, _ => exact ⟨[3, 17, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 218, _, _ => exact ⟨[19, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 219, _, _ => exact ⟨[3, 17, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 220, _, _ => exact ⟨[29, 191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 221, _, _ => exact ⟨[3, 19, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 222, _, _ => exact ⟨[29, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 223, _, _ => exact ⟨[3, 29, 191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 224, _, _ => exact ⟨[31, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 225, _, _ => exact ⟨[3, 29, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 226, _, _ => exact ⟨[29, 197], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 227, _, _ => exact ⟨[227], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 228, _, _ => exact ⟨[29, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 229, _, _ => exact ⟨[229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 230, _, _ => exact ⟨[3, 227], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 231, _, _ => exact ⟨[3, 29, 199], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 232, _, _ => exact ⟨[3, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 233, _, _ => exact ⟨[3, 3, 227], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 234, _, _ => exact ⟨[5, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 235, _, _ => exact ⟨[3, 3, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 236, _, _ => exact ⟨[7, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 237, _, _ => exact ⟨[3, 5, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 238, _, _ => exact ⟨[11, 227], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 239, _, _ => exact ⟨[239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 240, _, _ => exact ⟨[11, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 241, _, _ => exact ⟨[241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 242, _, _ => exact ⟨[3, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 243, _, _ => exact ⟨[3, 11, 229], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 244, _, _ => exact ⟨[3, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 245, _, _ => exact ⟨[3, 3, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 246, _, _ => exact ⟨[5, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 247, _, _ => exact ⟨[3, 3, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 248, _, _ => exact ⟨[7, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 249, _, _ => exact ⟨[3, 5, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 250, _, _ => exact ⟨[11, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 251, _, _ => exact ⟨[3, 7, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 252, _, _ => exact ⟨[11, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 253, _, _ => exact ⟨[3, 11, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 254, _, _ => exact ⟨[13, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 255, _, _ => exact ⟨[3, 11, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 256, _, _ => exact ⟨[17, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 257, _, _ => exact ⟨[3, 13, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 258, _, _ => exact ⟨[17, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 259, _, _ => exact ⟨[3, 17, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 260, _, _ => exact ⟨[19, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 261, _, _ => exact ⟨[3, 17, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 262, _, _ => exact ⟨[71, 191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 263, _, _ => exact ⟨[3, 19, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 264, _, _ => exact ⟨[71, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 265, _, _ => exact ⟨[3, 71, 191], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 266, _, _ => exact ⟨[73, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 267, _, _ => exact ⟨[3, 71, 193], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 268, _, _ => exact ⟨[29, 239], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 269, _, _ => exact ⟨[269], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 270, _, _ => exact ⟨[29, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 271, _, _ => exact ⟨[271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 272, _, _ => exact ⟨[3, 269], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 273, _, _ => exact ⟨[3, 29, 241], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 274, _, _ => exact ⟨[3, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 275, _, _ => exact ⟨[3, 3, 269], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 276, _, _ => exact ⟨[5, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 277, _, _ => exact ⟨[3, 3, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 278, _, _ => exact ⟨[7, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 279, _, _ => exact ⟨[3, 5, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 280, _, _ => exact ⟨[11, 269], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 281, _, _ => exact ⟨[281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 282, _, _ => exact ⟨[11, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 283, _, _ => exact ⟨[283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide), rfl⟩
  | 284, _, _ => exact ⟨[3, 281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 285, _, _ => exact ⟨[3, 11, 271], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 286, _, _ => exact ⟨[3, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 287, _, _ => exact ⟨[3, 3, 281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 288, _, _ => exact ⟨[5, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 289, _, _ => exact ⟨[3, 3, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 290, _, _ => exact ⟨[7, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 291, _, _ => exact ⟨[3, 5, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 292, _, _ => exact ⟨[11, 281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 293, _, _ => exact ⟨[3, 7, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 294, _, _ => exact ⟨[11, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 295, _, _ => exact ⟨[3, 11, 281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 296, _, _ => exact ⟨[13, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 297, _, _ => exact ⟨[3, 11, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 298, _, _ => exact ⟨[17, 281], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | 299, _, _ => exact ⟨[3, 13, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide), rfl⟩
  | 300, _, _ => exact ⟨[17, 283], by decide, fun p hp => goodTwins_ok p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide), rfl⟩
  | _ + 301, h, _ => omega
