import OMAStatements.S_mo_93337

-- Problem: MO 93337 (if ab = cd and ad + bc = 0 then ad = bc)
-- Key identity: (ad - bc)² + 4(ab)² = (ad + bc)² - 4(ab)(cd) + 4(ab)², which is 0.
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have e : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 =
      (a * d + b * c) ^ 2 - 4 * (a * b) * (c * d) + 4 * (a * b) ^ 2 := by ring
  have key : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 = 0 := by
    rw [e, ← h1, h2]
    ring
  have h4 : (0 : ℝ) ≤ (a * d - b * c) ^ 2 := sq_nonneg _
  have h5 : (0 : ℝ) ≤ (a * b) ^ 2 := sq_nonneg _
  have h6 : (a * d - b * c) ^ 2 = 0 := by linarith
  have h7 : a * d - b * c = 0 :=
    (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h6
  linarith
