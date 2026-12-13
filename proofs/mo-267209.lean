import OMAStatements.S_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨fun p q r hp hpq hqr h => ?_, by norm_num⟩
  have il : ∀ (a : ℕ) (c : ℚ), 0 < c → c ≤ a → (1:ℚ) / a ≤ 1 / c := fun a c hc hca =>
    one_div_le_one_div_of_le hc hca
  have hq0 : (0:ℚ) < 1 / q := by
    have : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hr0 : (0:ℚ) < 1 / r := by
    have : (0:ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | hp4
  · simp only [Nat.cast_ofNat] at h ⊢
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q by omega) with rfl | rfl | rfl | rfl | hq6
    · norm_num at h
      linarith
    · rcases (show r ≤ 6 ∨ 7 ≤ r by omega) with hr6 | hr7
      · interval_cases r <;> norm_num at h
      · have := il r 7 (by norm_num) (by exact_mod_cast hr7)
        norm_num at this ⊢
        linarith
    · rcases (show r = 4 ∨ 5 ≤ r by omega) with rfl | hr5
      · norm_num at h
      · have := il r 5 (by norm_num) (by exact_mod_cast hr5)
        norm_num at this ⊢
        linarith
    · have := il r 5 (by norm_num) (by exact_mod_cast hqr)
      norm_num at this ⊢
      linarith
    · have h1 := il q 6 (by norm_num) (by exact_mod_cast hq6)
      have h2 := il r 6 (by norm_num) (by exact_mod_cast (le_trans hq6 hqr))
      linarith
  · simp only [Nat.cast_ofNat] at h ⊢
    rcases (show q = 3 ∨ 4 ≤ q by omega) with rfl | hq4
    · rcases (show r = 3 ∨ 4 ≤ r by omega) with rfl | hr4
      · norm_num at h
      · have := il r 4 (by norm_num) (by exact_mod_cast hr4)
        norm_num at this ⊢
        linarith
    · have h1 := il q 4 (by norm_num) (by exact_mod_cast hq4)
      have h2 := il r 4 (by norm_num) (by exact_mod_cast (le_trans hq4 hqr))
      linarith
  · have h1 := il p 4 (by norm_num) (by exact_mod_cast hp4)
    have h2 := il q 4 (by norm_num) (by exact_mod_cast (le_trans hp4 hpq))
    have h3 := il r 4 (by norm_num) (by exact_mod_cast (le_trans (le_trans hp4 hpq) hqr))
    linarith
