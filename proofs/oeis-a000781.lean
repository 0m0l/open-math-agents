import OMAStatements.S_oeis_a000781

/-! Derive the Catalan recurrence from the central binomial recurrence and
substitute it into Mathar's relation. This simplifies the argument on main. -/

open OMA.S_oeis_a000781 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000781.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j : ℤ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp only [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have c (j : ℕ) : (a (j + 1) : ℤ) = 3 * catalan (j + 1) - catalan j - 1 := by
    have := Nat.pos_of_mul_pos_left ((succ_mul_catalan_eq_centralBinom j).symm ▸ j.centralBinom_pos)
    have : (catalan j : ℤ) ≤ catalan (j + 1) := by nlinarith [r j]
    simp [a]
    omega
  simp [c, add_assoc]
  grind
