import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-- The norm equation modulo five forces the third coordinate to be prime to five. -/
private theorem five_not_dvd_third {n : ℕ} {a b c : ℤ}
    (hnorm : 135 * a ^ 2 + 5 * b ^ 2 + 27 * c ^ 2 = 120 * (n : ℤ) + 23) :
    ¬ (5 : ℕ) ∣ c.natAbs := by
  intro h
  have hz : (5 : ℤ) ∣ c := Int.natCast_dvd.mpr h
  obtain ⟨t, rfl⟩ := hz
  have hbad : (5 : ℤ) ∣ 23 := by
    refine ⟨27 * a ^ 2 + b ^ 2 + 135 * t ^ 2 - 24 * (n : ℤ), ?_⟩
    linear_combination -hnorm
  norm_num at hbad

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n a b c _ hnorm _ _ _ hcontent
  exact (five_not_dvd_third hnorm (hcontent.trans
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))).elim
