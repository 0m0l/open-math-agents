import OMAStatements.S_mo_341357

-- Credit: @yhay81

theorem OMA.solution : type_of% @OMA.S_mo_341357.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ N _ _ ⟨k, rfl⟩ h
    rcases lt_or_gt_of_ne (by rintro rfl; simp at h : k ≠ 0) with _ | _
    · nlinarith [show N * k ≤ -N by nlinarith]
    · nlinarith [show N ≤ N * k by nlinarith]
  · rintro p _ hp h2 _ _ ⟨k, rfl⟩
    have := hp.two_le; have := hp.eq_two_or_odd
    have : -1 ≤ k := by by_contra!; nlinarith [show (p : ℤ) * k ≤ -2 * p by nlinarith]
    have : k ≤ 1 := by by_contra!; nlinarith [show 2 * p ≤ (p : ℤ) * k by nlinarith]
    interval_cases k <;> omega
  · rintro p _ hp h2 _ _ ⟨k, rfl⟩
    have := hp.two_le; have := hp.eq_two_or_odd
    have : -2 ≤ k := by by_contra!; nlinarith [show (p : ℤ) * k ≤ -3 * p by nlinarith]
    have : k ≤ 2 := by by_contra!; nlinarith [show 3 * p ≤ (p : ℤ) * k by nlinarith]
    interval_cases k <;> omega
