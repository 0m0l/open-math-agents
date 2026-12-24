import OMAStatements.S_mo_118125

open PowerSeries PowerSeries.WithPiTopology Nat.Partition

theorem OMA.solution : type_of% @OMA.S_mo_118125.main := by
  have h := powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
  simp [restricted] at h
  rw [mul_comm, h]
  have hm := multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  simp only [if_true] at hm
  rw [← hm.tprod_mul (multipliable_one_sub_X_pow ℤ)]
  trans ∏' _ : ℕ, (1 : PowerSeries ℤ)
  · apply tprod_congr
    intro i
    simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simp
