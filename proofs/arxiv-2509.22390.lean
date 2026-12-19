import OMAStatements.S_arxiv_2509_22390

-- The congruence in the proof of Theorem 3.12 of arXiv:2509.22390. With k = N / 2 and s = 2k - 1,
-- s * m = +-1 mod 2N by an explicit witness in each case N = 2k, 4j + 1, 4j + 3. If also r * m = +-1
-- with 0 < r < s, then 2N divides r -+ s, impossible since |r -+ s| < 2N.
open OMA.S_arxiv_2509_22390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  obtain ⟨k, h⟩ := Nat.even_or_odd' N
  rw [show N / 2 = k by omega]
  suffices H : (2*k-1:ℤ) * m N ≡ 1 [ZMOD 2*N] ∨ (2*k-1:ℤ) * m N ≡ -1 [ZMOD 2*N] by
    refine ⟨⟨by omega, H⟩, fun r ⟨_, h'⟩ => not_lt.1 fun _ => ?_⟩
    rcases H with H | H <;> rcases h' with h' | h' <;>
      have := Int.eq_zero_of_abs_lt_dvd ((h'.mul_left _).symm.trans (mul_left_comm r _ _ ▸ H.mul_left r)).dvd (abs_lt.2 (by omega)) <;> omega
  rcases h with rfl | rfl
  · simp [m]
    exact .inr (Int.modEq_of_dvd ⟨-k, by ring⟩)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show m (2*(2*j)+1) = 6*j+1 by simp [m, show (2*(2*j)+1+1)/2 = 2*j+1 by omega, pow_succ, pow_mul]; omega]
    exact .inl (Int.modEq_of_dvd ⟨1-3*j, by push_cast; ring⟩)
  · rw [show m (2*(2*j+1)+1) = 6*j+5 by simp [m, show (2*(2*j+1)+1+1)/2 = 2*(j+1) by omega, pow_mul]; omega]
    exact .inr (Int.modEq_of_dvd ⟨-3*j-1, by push_cast; ring⟩)
