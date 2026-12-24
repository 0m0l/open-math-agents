import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2.H3 := by
  intro B n hn
  have hpos := Nat.factorial_pos B
  have hn0 : n ≠ 0 := (lt_trans hpos hn).ne'
  by_contra! h
  suffices n ∣ B.factorial from (not_le_of_gt hn) (Nat.le_of_dvd hpos this)
  apply (Nat.factorization_le_iff_dvd hn0 hpos.ne').mp
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    exact Nat.dvd_factorial (pow_pos hp.pos _)
      (h p _ hp ((hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
